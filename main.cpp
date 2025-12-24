#include <bdd.h>
#include <fstream>
#ifdef _WIN32
#include <windows.h>
#endif
#include <locale>

#pragma GCC diagnostic ignored "-Wparentheses"

// ===================== Параметры варианта =====================
#define VARIANT_A 4
#define VARIANT_B 3343
#define VARIANT_C 18
#define V1 ((VARIANT_A + VARIANT_B) % 28) + 1
#define V2 ((VARIANT_A + VARIANT_C) % 2) + 1
#define V3 (VARIANT_A % 4) + 1

// ===================== Параметры задачи =====================
#define OBJECT_COUNT 9        // Количество объектов (ячеек сетки 3x3)
#define PROPERTY_COUNT 4      // Количество свойств у каждого объекта
#define GRID_SIZE 3           // Размер стороны сетки
#define BITS_PER_PROPERTY 4   // Бит для кодирования значения свойства (log2(16))
#define MAX_PROPERTY_VALUE 16 // Максимальное значение свойства (2^BITS_PER_PROPERTY)
#define TOTAL_BOOL_VARS (OBJECT_COUNT * PROPERTY_COUNT * BITS_PER_PROPERTY)

using namespace std;

ofstream outputFile;

// propBdd[property][object][value] - BDD для условия "объект имеет значение свойства"
bdd propBdd[PROPERTY_COUNT][OBJECT_COUNT][MAX_PROPERTY_VALUE];

// Массив для хранения текущего решения при выводе
char solutionVars[TOTAL_BOOL_VARS];

// ===================== Функции поиска соседей =====================

// Возвращает индекс правого соседа или OBJECT_COUNT если соседа нет
unsigned getRightNeighbor(unsigned objectIndex)
{
    // Проверяем, находится ли объект на правом краю сетки
    if ((objectIndex + 1) % GRID_SIZE == 0)
        return OBJECT_COUNT;
    return objectIndex + 1;
}

// Возвращает индекс соседа справа-снизу или OBJECT_COUNT если соседа нет
unsigned getRightDownNeighbor(unsigned objectIndex)
{
    // Проверяем правый край и нижнюю границу сетки
    if ((objectIndex + 1) % GRID_SIZE == 0 || objectIndex + GRID_SIZE >= OBJECT_COUNT)
        return OBJECT_COUNT;
    return objectIndex + GRID_SIZE + 1;
}

// ===================== Функции вывода решений =====================

// Выводит одно решение в файл
void printSolution(void)
{
    for (unsigned obj = 0; obj < OBJECT_COUNT; obj++)
    {
        outputFile << obj << ": ";
        for (unsigned prop = 0; prop < PROPERTY_COUNT; prop++)
        {
            // Вычисляем начальный индекс переменных для данного свойства объекта
            unsigned varIndex = obj * PROPERTY_COUNT * BITS_PER_PROPERTY + prop * BITS_PER_PROPERTY;
            unsigned value = 0;
            // Собираем значение из отдельных битов
            for (unsigned bit = 0; bit < BITS_PER_PROPERTY; bit++)
            {
                value += (unsigned)(solutionVars[varIndex + bit] << bit);
            }
            outputFile << value << ' ';
        }
        outputFile << endl;
    }
    outputFile << endl;
}

// Рекурсивно строит все решения из частичного присваивания
void buildSolutions(char *varset, unsigned totalVars, unsigned currentIndex)
{
    if (currentIndex == totalVars - 1)
    {
        // Базовый случай: последняя переменная
        if (varset[currentIndex] >= 0)
        {
            solutionVars[currentIndex] = varset[currentIndex];
            printSolution();
            return;
        }
        // Переменная не определена - перебираем оба значения
        solutionVars[currentIndex] = 0;
        printSolution();
        solutionVars[currentIndex] = 1;
        printSolution();
        return;
    }

    if (varset[currentIndex] >= 0)
    {
        // Переменная определена
        solutionVars[currentIndex] = varset[currentIndex];
        buildSolutions(varset, totalVars, currentIndex + 1);
        return;
    }

    // Переменная не определена - перебираем оба значения
    solutionVars[currentIndex] = 0;
    buildSolutions(varset, totalVars, currentIndex + 1);
    solutionVars[currentIndex] = 1;
    buildSolutions(varset, totalVars, currentIndex + 1);
}

// Callback-функция для bdd_allsat
void satCallback(char *varset, int size)
{
    buildSolutions(varset, size, 0);
}

// ===================== Инициализация BDD =====================

// Создаёт BDD-формулы для всех комбинаций свойство-объект-значение
void initPropertyBdds()
{
    for (unsigned prop = 0; prop < PROPERTY_COUNT; prop++)
    {
        for (unsigned obj = 0; obj < OBJECT_COUNT; obj++)
        {
            for (unsigned val = 0; val < MAX_PROPERTY_VALUE; val++)
            {
                propBdd[prop][obj][val] = bddtrue;
                // Строим конъюнкцию битов для представления значения
                for (unsigned bit = 0; bit < BITS_PER_PROPERTY; bit++)
                {
                    unsigned varIndex = obj * PROPERTY_COUNT * BITS_PER_PROPERTY + prop * BITS_PER_PROPERTY + bit;
                    // Добавляем бит в положительной или отрицательной форме
                    propBdd[prop][obj][val] &= ((val >> bit) & 1)
                                                   ? bdd_ithvar(varIndex)
                                                   : bdd_nithvar(varIndex);
                }
            }
        }
    }
}

// ===================== Ограничения (типы 1-6) =====================

// Тип 1: Фиксированное значение - объект obj имеет значение val свойства prop
bdd constraintFixedValue(bdd formula, unsigned prop, unsigned obj, unsigned val)
{
    return formula & propBdd[prop][obj][val];
}

// Тип 2: Эквивалентность - если объект имеет prop1=val1, то он же имеет prop2=val2 (и наоборот)
bdd constraintEquivalence(bdd formula, unsigned prop1, unsigned val1, unsigned prop2, unsigned val2)
{
    for (unsigned obj = 0; obj < OBJECT_COUNT; obj++)
    {
        // (prop1=val1 AND prop2=val2) OR (prop1!=val1 AND prop2!=val2)
        formula &= (propBdd[prop1][obj][val1] & propBdd[prop2][obj][val2]) | (!propBdd[prop1][obj][val1] & !propBdd[prop2][obj][val2]);
    }
    return formula;
}

// Тип 3: Связь с соседом - если сосед имеет neighborProp=neighborVal, то объект имеет objProp=objVal
bdd constraintNeighborEquiv(bdd formula, unsigned objProp, unsigned objVal,
                            unsigned neighborProp, unsigned neighborVal, bool useRightNeighbor = true)
{
    for (unsigned obj = 0; obj < OBJECT_COUNT; obj++)
    {
        unsigned neighborIndex = useRightNeighbor ? getRightNeighbor(obj) : getRightDownNeighbor(obj);
        if (neighborIndex == OBJECT_COUNT)
        {
            // Нет соседа - свойство объекта не может быть objVal
            formula &= !propBdd[objProp][obj][objVal];
        }
        else
        {
            // Эквиваленция: (сосед.neighborProp=neighborVal) <=> (объект.objProp=objVal)
            formula &= (propBdd[neighborProp][neighborIndex][neighborVal] & propBdd[objProp][obj][objVal]) | (!propBdd[neighborProp][neighborIndex][neighborVal] & !propBdd[objProp][obj][objVal]);
        }
    }
    return formula;
}

// Тип 4: Связь с любым соседом - объект с prop1=val1 имеет соседа (справа ИЛИ снизу-справа) с prop2=val2
bdd constraintAnyNeighbor(bdd formula, unsigned prop1, unsigned val1, unsigned prop2, unsigned val2)
{
    for (unsigned obj = 0; obj < OBJECT_COUNT; obj++)
    {
        unsigned rightNeighbor = getRightNeighbor(obj);
        unsigned rightDownNeighbor = getRightDownNeighbor(obj);

        // Строим дизъюнкцию условий для всех возможных соседей
        bdd hasNeighborWithProperty = bddfalse;

        // Проверяем правого соседа
        if (rightNeighbor != OBJECT_COUNT)
        {
            hasNeighborWithProperty |= propBdd[prop2][rightNeighbor][val2];
        }

        // Проверяем соседа справа-снизу
        if (rightDownNeighbor != OBJECT_COUNT)
        {
            hasNeighborWithProperty |= propBdd[prop2][rightDownNeighbor][val2];
        }

        // Импликация: если объект имеет prop1=val1, то должен быть сосед с prop2=val2
        formula &= bdd_imp(propBdd[prop1][obj][val1], hasNeighborWithProperty);
    }
    return formula;
}

// Тип 5: Уникальность - разные объекты не могут иметь одинаковые значения одного свойства
bdd constraintUniqueness(bdd formula)
{
    for (unsigned obj1 = 0; obj1 < OBJECT_COUNT; obj1++)
    {
        for (unsigned obj2 = obj1 + 1; obj2 < OBJECT_COUNT; obj2++)
        {
            bdd pairConstraint = bddtrue;
            // Для каждого свойства и каждого значения
            for (unsigned prop = 0; prop < PROPERTY_COUNT; prop++)
            {
                for (unsigned val = 0; val < OBJECT_COUNT; val++)
                {
                    // Если obj1 имеет значение val, то obj2 не может его иметь
                    pairConstraint &= bdd_imp(propBdd[prop][obj1][val], !propBdd[prop][obj2][val]);
                }
            }
            formula &= pairConstraint;
        }
    }
    return formula;
}

// Тип 6: Ограничение значений - свойства могут иметь только значения от 0 до OBJECT_COUNT-1
bdd constraintValidRange(bdd formula)
{
    for (unsigned obj = 0; obj < OBJECT_COUNT; obj++)
    {
        for (unsigned prop = 0; prop < PROPERTY_COUNT; prop++)
        {
            bdd rangeConstraint = bddtrue;
            // Запрещаем значения >= OBJECT_COUNT
            for (unsigned val = OBJECT_COUNT; val < MAX_PROPERTY_VALUE; val++)
            {
                rangeConstraint &= !propBdd[prop][obj][val];
            }
            formula &= rangeConstraint;
        }
    }
    return formula;
}

// ===================== Главная функция =====================

int main(void)
{
#ifdef _WIN32
    // Включаем поддержку UTF-8 в консоли Windows
    SetConsoleOutputCP(CP_UTF8);
    SetConsoleCP(CP_UTF8);
    HANDLE hOut = GetStdHandle(STD_OUTPUT_HANDLE);
    DWORD mode = 0;
    if (hOut != INVALID_HANDLE_VALUE && GetConsoleMode(hOut, &mode))
        SetConsoleMode(hOut, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING);
#endif

    cout << u8"Данные варианта: v1 = " << V1 << "; v2 = " << V2 << "; v3 = " << V3 << endl;

    // Инициализация BDD библиотеки
    bdd_init(100000000, 1000000);
    bdd_setvarnum(TOTAL_BOOL_VARS);
    initPropertyBdds();

    bdd formula = bddtrue;

    // Ограничение 6: значения свойств в допустимом диапазоне
    formula = constraintValidRange(formula);
    cout << "Constraint 6: Valid range applied" << endl;

    // Ограничение 1: фиксированные значения (prop, obj, val)
    formula = constraintFixedValue(formula, 1, 1, 2);
    formula = constraintFixedValue(formula, 2, 2, 5);
    formula = constraintFixedValue(formula, 1, 5, 5);
    formula = constraintFixedValue(formula, 2, 6, 6);
    formula = constraintFixedValue(formula, 3, 7, 7);
    formula = constraintFixedValue(formula, 2, 0, 8);
    formula = constraintFixedValue(formula, 1, 0, 8);

    formula = constraintFixedValue(formula, 1, 2, 0);
    cout << "Constraint 1: Fixed values applied" << endl;

    // Ограничение 2: эквивалентность свойств (prop1, val1, prop2, val2)
    formula = constraintEquivalence(formula, 2, 2, 3, 2);
    formula = constraintEquivalence(formula, 0, 1, 1, 1);
    formula = constraintEquivalence(formula, 0, 4, 1, 4);
    formula = constraintEquivalence(formula, 3, 5, 0, 5);
    formula = constraintEquivalence(formula, 1, 7, 2, 7);
    formula = constraintEquivalence(formula, 2, 4, 3, 4);
    formula = constraintEquivalence(formula, 3, 8, 0, 8);
    formula = constraintEquivalence(formula, 0, 2, 1, 2);
    cout << "Constraint 2: Equivalences applied" << endl;

    /*
      0 1 2
      3 4 5
      6 7 8
  */

    // Ограничение 3: связь с конкретным соседом (objProp, objVal, neighborProp, neighborVal)
    formula = constraintNeighborEquiv(formula, 0, 0, 1, 2);        // Правый сосед
    formula = constraintNeighborEquiv(formula, 1, 7, 0, 7);        // Правый сосед
    formula = constraintNeighborEquiv(formula, 3, 3, 1, 4);        // Правый сосед
    formula = constraintNeighborEquiv(formula, 3, 4, 1, 3, false); // Сосед справа-снизу
    formula = constraintNeighborEquiv(formula, 3, 0, 1, 4, false); // Сосед справа-снизу
    cout << "Constraint 3: Neighbor equivalences applied" << endl;

    // Ограничение 4: связь с любым соседом (prop1, val1, prop2, val2)
    formula = constraintAnyNeighbor(formula, 2, 3, 3, 6);
    formula = constraintAnyNeighbor(formula, 0, 4, 3, 2);
    formula = constraintAnyNeighbor(formula, 0, 1, 1, 7);
    cout << "Constraint 4: Any neighbor constraints applied" << endl;

    // Ограничение 5: уникальность значений
    formula = constraintUniqueness(formula);
    cout << "Constraint 5: Uniqueness applied" << endl;

    // Вывод результатов
    outputFile.open("out.txt");
    long long solutionCount = (long long)bdd_satcount(formula);
    cout << solutionCount << " solutions found\n"
         << endl;
    outputFile << solutionCount << " solutions:\n"
               << endl;

    if (solutionCount > 0)
    {
        bdd_allsat(formula, satCallback);
    }

    outputFile.close();

    return 0;
}