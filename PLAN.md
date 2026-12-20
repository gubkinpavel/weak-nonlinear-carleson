# План формализации weak Carleson

Рабочий план, составлен 18.12.2026. Цель: доказать в Lean теорему 1.3 рукописи
`weak Carleson/weak Carleson.tex` без `sorry` и оформить подачу в Palomar.
Ссылки на номера ниже даются по рукописи.

## Состояние на 18.12.2026 (этап 4 завершён: теорема 1.3 доказана, Comparator принимает)

| Раздел рукописи | Состояние |
|---|---|
| §1, формулировка теоремы 1.3 | `Challenge.lean`, сверена с рукописью |
| §2 (лемма 2.1, лемма 2.2, (2.2)) | доказано: `Potential`, `Continuity`, `Averaging`, `Poisson`, `Packing`, `PoissonPacking`, `RepresentativeCuts`, `Transition*` |
| §3, отбор и (3.2) | доказано: `Selection`, `selectionStage_cap` |
| §3, (3.3)–(3.4) | доказано: `SelectionWitnesses`, `selectionWitnesses_lift` |
| §3, сохранённые заряды через упаковку | доказано: `RetainedPacking` (тайм-аут ядра устранён 18.12) |
| §3, оценка удалённых зарядов | доказано: `PoissonTail`, `DeletionLoss` |
| §3, предложение 3.1 | доказано: `WitnessCount.selectionStage_witnessCount`, `D = 2^31` |
| §3, лемма 3.2 (activity) | доказано: `Activity.selectionStage_activity` |
| §4, лемма 4.1: (4.1) и оценка супремума в (4.2) | доказано: `JUnitary`, `TransferDeriv`, `RadialBound.blockSupBound` |
| §5.3, мартингальная сборка (абстрактная форма) | доказано: `DyadicMartingale`, `AssemblyMart`, `AssemblySums`, `AssemblyDecomp`, `AssemblyBounds`, `AssemblyErrors`, `Assembly.AssemblyHyp.measureReal_le` |
| §5.3, грубые члены `‖E_j F‖² ≤ (2^j/K)‖F‖²` | доказано: `FourierSupport`, `CellFourier`, `CoarseFourier` |
| §5.2, ядро `K_N` | доказано: `FejerKernel`, `SmoothingKernel` |
| §4, лемма 4.1: тождество фазы, производные, интеграл `W` по клетке | доказано: `BlockPhase`, `BlockPhaseCell`, `BlockWeight` |
| §5.1, калибровка и префикс без фаз | доказано: `BlockStructure`, `PrefixAlgebra`, `Prefix`, `PrefixBounds` |
| §5.1, оценка (5.2) | доказано: `CellCalculus`, `CellOscillation`, `PrefixVariation`, `BlockVariation`, `BlockMajorants`, `PrefixOscillation`, `PrefixL2`, `PrefixEstimates` |
| §5.1, оценка (5.3) | доказано: `PhaseOscillation.StopHyp.integral_osc_maskedF_le_sq` |
| §5.2, сглаживание масок (5.4) | доказано: `MaskShift`, `MaskSmoothing`, `MaskTelescope`, `MaskEnergy` |
| §5.2, сглаживание фаз | доказано: `PoissonArc`, `PhaseSmoothing.norm_phaseSq_sub_smoothConv_le` |
| §5.2, спектр и (5.5) грубых членов | доказано: `FreqTransfer`, `CoarseTerms.integral_dyadicAverage_coarseF_le` |
| §5.2, ошибки сглаживания (`coarse_err`) | доказано: `CoarseError.StopHyp.sum_coarse_err_le` |
| §5.3, сборка для элемента `01` | доказано: `PrefixStep`, `EntryAssembly.StopHyp.measureReal_entry_le` |
| §5, остановка и лемма 5.1 | доказано: `StopCuts`, `StopMasks`, `StopEvent`, `PassageProof.passageEstimate` |
| §6.1, (6.3) | доказано (интерфейс `BlockSupBound` закрыт `blockSupBound`): `Averages.cutAverage_deviation` |
| §6.1, лемма 6.1 | доказано (интерфейс `PassageEstimate` закрыт `passageEstimate`): `FirstPassage.firstPassage_tail` |
| §6.2, (6.6) | доказано (интерфейс `BlockSupBound` закрыт `blockSupBound`): `CutComparison.cutAverage_compare` |
| §6.3, суммирование, (6.2) и теорема 1.3 | доказано: `PathTelescope`, `Discard`, `ThresholdSum`, `MainConditional.discreteMaximalEstimate_of_passageEstimate`; форма через элемент `a` (19.12): `Theorem13.entryMaximalEstimate` |
| §6, сведение к ограниченному носителю | доказано: `Reduction.discreteMaximalEstimate_of_boundedPrefix` |
| следствие 1.4 (этап 6) | доказано вне Challenge/Comparator: `EntryModuli`, `OscProduct`, `TailEstimate`, `ModulusBound`, `Corollary14` |
| теорема 1.1 (этап 6) | доказано вне Challenge/Comparator: `IntegralGronwall`, `LineEvolution`, `EvolutionGlue`, `CellMatrix`, `DiscreteCells`, `FrozenEvolution`, `CellAverages`, `FrozenConvergence`, `DyadicLimit`, `LineTransfer`, `LineEnergy`, `CircleScaling`, `LineEntry`, `Theorem11.lineMaximalEstimate` |
| следствие 1.2 (этап 6) | доказано вне Challenge/Comparator: `LineSU11`, `LineTail`, `Corollary12` |
| следствие 1.5 (этап 6) | доказано вне Challenge/Comparator: `OPUCBasic`, `OPUCRecursion`, `OPUCTransfer`, `OPUCEnergy`, `OPUCConvergence`, `OPUCExistence`, `SzegoIdentify`, `SzegoTrig`, `SzegoEntropy`, `SzegoTheorem`, `Corollary15` |
| `Solution.lean`, Comparator | `Challenge.lean` и `Solution.lean` содержат теоремы 1.3, 1.1 и следствия 1.2, 1.4, 1.5 (10 деклараций), генерируются из `scripts/Statements.lean.in`; Comparator принимает (три ядра); аксиомы стандартные |

## Принципы работы

1. **Интерфейсы через `Prop`.** Каждый крупный промежуточный результат (лемма 4.1, лемма 5.1,
   лемма 6.1, предложение 3.1) формулируется как `def … : Prop` с явной константой,
   как `boundedPrefixEstimate` в `Reduction.lean`. Тогда схему доказательства можно проверить
   сверху вниз раньше, чем доказаны нижние уровни, и `sorry` не требуется.
2. **Блупринт перед трудными разделами.** Рукопись — свежий и сжатый черновик. Для §4–§6
   сначала пишется развёрнутое неформальное доказательство с явными константами
   (`blueprint/*.md`), затем Lean. Если обнаруживается пробел или ошибка в рукописи,
   работа останавливается и пробел сообщается пользователю. Обходные гипотезы без
   согласования не вводятся. Расхождения записываются в `formalization.yaml`.
3. **Малые доказательства.** Файл не длиннее примерно 400 строк, доказательство не длиннее
   примерно 80 строк. Длинные `calc` с `let` выносятся в отдельные леммы. Так ядро
   не упирается в тайм-аут, а сборка остаётся быстрой.
4. **Проверка после каждого модуля.** `lake build` с проверкой кода возврата (не через
   `| tail`, который скрывает ошибку), затем `#print axioms` для новой ключевой теоремы
   (допустимы только `propext`, `Classical.choice`, `Quot.sound`). Обновляются `alignment`
   и `status` в `formalization.yaml` и README.
5. **Коммиты и публикация** только по явному запросу пользователя.

## Этап 0. Восстановить зелёную сборку

- Разбить `retainedRepresentativeCost_le_blockEnergy` (`RetainedPacking.lean:160`)
  на леммы: интегрируемость, оценка одного уровня (`hlevel`), перестановка суммы и интеграла
  (`htotalIntegral`), итоговая цепочка.
- Добиться чистого `scripts/check-project.sh`. Единственным предупреждением должен
  остаться `sorry` в Challenge.
- Предложить пользователю первый коммит. Сейчас в репозитории нет ни одного коммита.

## Этап 1. Закончить §3: предложение 3.1 и лемма 3.2

1. *Прямая мажоранта плотности.* При `X_h = θ ∈ Q_T` плотность `X_j` для всех `j > h`
   не больше `C N_h / (1 + N_h² |θ − φ|²)`. Используются (2.2), `TransitionDensity`,
   `dyadicPoissonPath_rectangle_forward`.
2. *Хвост вне `H_T`.* Интеграл этой мажоранты вне объединения `Q_T` и `D` соседей
   не больше `C / D`.
3. *Потеря на одного свидетеля.* Сумма удалённых зарядов, вызванных `T`, не больше
   `C λ m(Q_T) / D`. Используются `disjoint_candidate_chargeSets`,
   `witnessRepresentativeCost_le_stageCap` и (2.3).
4. *Сборка предложения 3.1.* `selectionWitnesses_lift`,
   `lintegral_witnessPathEvent_le_retained_add_deletions` и
   `selectionWitnesses_retained_le_energy` дают `c₀ λ S ≤ 20 E + C' λ S / D`.
   Выбрать явное `D`, затем `Σ m(H_T) ≤ (2D+1) S ≤ C E / λ` для каждого прохода
   `selectionStage`.
5. *Лемма 3.2.* Для `selectionStage`: монотонность первого прохода удаления по уровню,
   свидетель для сегмента удалённых уровней (`x ∈ H_T`, `h_T ≤ a`, `|p − n_T| ≤ 64 N_a`),
   активность `x ∈ S^k_{n_T, b−1}`. Перенести абстрактные `levels_removed_between`
   и `witness_active_at_previous_level` на конкретный процесс.

Результат: `witnessCount` (предложение 3.1) и `selectionActivity` (лемма 3.2) без гипотез.

## Этап 2. Каркас §6 сверху вниз (выполнен 18.12)

Цель — доказать `boundedPrefixEstimate C` из двух интерфейсов.

- `BlockSupBound C`: для блока длины `d ≤ 12N` и клетки `Q` длины `1/N` верно
  `sup_Q u ≤ C · u(r e(x_Q))`. Это первая часть (4.2), только она нужна в §6.
- `PassageEstimate C`: лемма 5.1 для детерминированных представителей `t_i ∈ R_i(n)`
  и убывающих масок `C_i ⊆ Q`, которые являются объединениями клеток уровня `i`.

Шаги:

1. Средние `M_i(n,x)`, функция `Φ(s) = max(√s, s)`, неравенство
   `d ≲ √(log cosh d) + log cosh d`. Из (4.1) и `BlockSupBound` вывести (6.3).
2. Лемма 6.1 (avtail): случай малого бюджета (`s ≤ ε`) через `PassageEstimate`
   и неравенство Маркова; случай большого бюджета (группировка шагов в куски и
   одиночные шаги); перезапуск на клетках первого пересечения дает хвост
   `C exp(−c y / Φ(s))`, то есть (6.5).
3. Неравенство (6.6) (compare): пересечение окон `R_j(p)` и `R_j(n_T)` не меньше `3/4`
   при `64 N_a ≤ N_j / 4`; случаи `b ≤ a + 8` и `b > a + 8`.
4. Суммирование по порогам: отброшенное множество меры `≲ E 4^q`, не больше одного
   сегмента на проход, геометрическая сумма `Φ(s_{q+d}) ≤ 2^{−d} Φ(s_q)`, выбор `q`.
   Получить (6.2), затем теорему 1.3 через `discreteMaximalEstimate_of_boundedPrefix`.

Этот этап идет раньше §4–§5: он дешевле, проверяет логику самой рукописи и фиксирует
точные формулировки, которые потребуются от лемм 4.1 и 5.1.

## Этап 3. §4, лемма 4.1 (пункты 1–3 выполнены 18.12, блупринт `blueprint/section4.md`)

1. Осциллирующее произведение `G_{[s,t)} = D_z^{−t} T_{[s,t)} D_z^s`. Форма
   `[[a, b], [b̄, ā]]` и `|a|² − |b|² = 1` на окружности. Норма `|a| + |b|`.
   Тождество (4.1) `u = log cosh d`. Формулы (6.7) для модулей элементов
   (пригодятся для следствия 1.4).
2. Полиномиальная структура: `a` и `z^{−1} b` — многочлены степени не выше `d − 1`.
   Сдвиг блока меняет только фазу `b`.
3. Оценка супремума: `φ' ≤ d u`, затем `r ∂_r u ≤ d u`, затем
   `u(e(x)) ≤ r^{−d} u(r e(x))`, затем сравнение ядер Пуассона. Закрывает `BlockSupBound`.
4. Оставшаяся часть (4.2) и (4.3), нужные только в §5: формулы производных
   `a' = i Σ B_k b̄_k`, тождество для фазы, `W`, лемма Шварца для `log a`,
   оценка `∫ P W ≲ N v`, вариация повернутого частного.

Риск: в Mathlib может не оказаться аналитического логарифма функции без нулей на круге
или нужной формы леммы Шварца для полуплоскости. Запасной путь — работать
с `a'/a` напрямую, без `log a`.

## Этап 4. §5, лемма 5.1 (выполнен 18.12)

Сначала пишется блупринт с константами, затем модули:

1. *Фазовое разложение.* Калибровка, `w_i`, `q_i`, `f_i`, рекурсия
   `P_{i+1} = P_i e^{u_i}(Id + A(f_i))`, оценка `|f_i| ≤ min(1, √(2 u_i))`.
2. *Осцилляции (5.2) и (5.3).* Мажоранты производных, обрезание интеграла,
   условное неравенство Йенсена.
3. *Ядро `K_N`.* (выполнено: `SmoothingKernel`) Квадрат ядра Фейера: масса 1, ширина спектра `≤ N/8`,
   `K_N ≲ N(1 + N|x|)^{−4}`. В Mathlib ядра Фейера, вероятно, нет.
4. *Сглаживание (5.4).* Ошибки сглаживания и спектральный носитель `F_i` в `k ≤ −3N_i`.
5. *Грубые члены (5.5).* (выполнено: `CoarseFourier`) `‖E_j F‖² ≲ (M/K) ‖F‖²` для `F` со спектром в `k ≤ −K`
   через равенство Парсеваля на `AddCircle`.
6. *Мартингалы.* (выполнено в абстрактной форме: `Assembly`; гипотезы H1–H5 проверяются в пунктах 1, 2, 4) Неравенство Дуба в `L²` для диадической фильтрации (вывести из
   `MeasureTheory.maximal_ineq`), тонкие и грубые приращения, итог (5.6).
7. *Остановка и доказательство (5.1).* Закрывает `PassageEstimate`.

## Этап 5. Подача

- (выполнено) `Solution.lean`: та же декларация `WeakCarleson.discreteMaximalEstimate`,
  отдельная цель Lake, независимая от `Challenge.lean`.
- (выполнено) `scripts/verify-comparator.sh`, `#print axioms`, финальный `check-project.sh`.
- Человеческая проверка формулировок `Challenge.lean` (запись в `formalization.yaml`);
  чек-лист подготовлен: `blueprint/review-checklist.md`.
- (выполнено) `formalization.yaml`: область формализации, пробелы, роль ИИ; лицензия
  Apache-2.0 (корневой `LICENSE`), мейнтейнер Pavel Gubkin. README: связь с рукописью.
  Лицензия самой рукописи не определена.
- Публичный репозиторий и отправка — только по запросу пользователя.

## Этап 6. После согласования объёма

Объём согласован: в подачу входят все результаты рукописи (теоремы 1.1, 1.3, следствия 1.2,
1.4, 1.5); гипотеза 1.3 МТТ остаётся в библиотеке. Формулировки перенесены в `Challenge.lean`
через шаблон `scripts/Statements.lean.in` и генератор `scripts/generate-statements.py`.

Следствия 1.4 (почти всюду сходимость и модули элементов), 1.5 (асимптотика Сегё),
теорема 1.1 и следствие 1.2 (§7, перенос на прямую) с сопоставлением с гипотезой 1.3
Мускалу–Тао–Тиле.

- (выполнено) Следствие 1.4: `Corollary14.corollary14_entries` и
  `Corollary14.corollary14_modulus` (блупринт `blueprint/corollary14.md`); вторая часть в форме
  сходимости `b/a` — `Reflection.corollary14_reflection`. Включено в `Challenge` и Comparator.
- (выполнено) Теорема 1.1: `Theorem11.lineMaximalEstimate` (блупринт `blueprint/theorem11.md`),
  с `lineEvolution_existsUnique` и `lineTransfer_eq_truncPot` для определения. Включено в `Challenge` и Comparator. Сопоставление с гипотезой 1.3 МТТ
  (arXiv:math/0205139v1, §1) проведено и оформлено как `LineMTT.mttConjecture13`
  (нормировка `G(−∞) = id`, финитный `F`) и `LineMTT.mttConjecture13_centered`
  (нормировка `G(0) = id`, любой `F ∈ L²`, существование `exists_isCenteredEvolution`).
  Нужна проверка сопоставления человеком.
- (выполнено) Следствие 1.2: `Corollary12.corollary12_entries` и
  `Corollary12.corollary12_modulus` (блупринт `blueprint/corollary12.md`); вторая часть в форме
  сходимости `b/a` — `Reflection.corollary12_reflection`. Включено в `Challenge` и Comparator.
- (выполнено) Следствие 1.5: `Corollary15.corollary15`, `corollary15_exists`,
  `corollary15_bddAbove` (блупринт `blueprint/corollary15.md`). Условие `∫ log w > −∞`
  записано как `0 < w` п.в. и интегрируемость `log w`. Отождествление предела идёт не через
  `H²`, а через экстремальность и лемму Фату; трудная половина теоремы Сегё доказана
  (`SzegoTheorem.szegoUpperBound`). Включено в `Challenge` и Comparator.

## Риски

- Пробелы в рукописи, вероятнее всего в §5 (зависимость констант от `M_*`, остановка)
  и в лемме 6.1 (перезапуск). Их выявляет блупринт и каркас этапа 2.
- Пробелы в Mathlib: ядро Фейера, неравенство Дуба в `L²`, аналитический логарифм на круге.
- Объём: §5 по оценке крупнее всего остального вместе взятого.
- Тайм-ауты ядра на длинных доказательствах (уже случилось в `RetainedPacking`).
