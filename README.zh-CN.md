# 触觉何时会改变机器人的重规划决策？

**Shaohua Sun** · EPFL 与 The University of Hong Kong

[英文论文](paper/Tactile_Replanning.pdf) · [核心定理的 Lean 证明](lean/Threshold.lean#L271-L298) · [运行示例](#运行示例) · [LaTeX 源码](paper/main.tex) · [English](README.md)

机器人正把插头推入插座，触觉预测误差突然变大。**应该继续执行剩余动作，还是立即让视觉语言动作模型（VLA）重新规划？**

要回答这个问题，需要知道重规划会让成功概率上升还是下降。论文固定一个决策时刻，比较两种后续执行方案。等待新计划时机器人怎样运动，也属于方案的一部分。仓库提供英文论文、有限模型的 Lean 4 证明和可运行示例。

## 最优阈值为什么仍会损失 12 个百分点？

论文第 4.1 节构造了五种等概率接触状态，并将查询成本设为零。A 和 B 的报警分数都是 1。重规划让 A 的成功概率提高 0.6，却让 B 的成功概率降低 0.4。下图使用**数学构造的概率**，用于解释两类损失。

![完整触觉下成功率为 76%，按分数查表为 68%，最优阈值为 64%。A 和 B 的报警分数相同。](examples/five-cells.svg)

图中每一列表示一种接触状态。`Keep` 表示继续执行，`Replan` 表示重新规划。`Replan − keep` 表示两种选择的成功概率之差。

1. **压缩损失为 8 个百分点。** 只看分数就无法区分 A 和 B。两者都重规划是此时的最优选择，但在 B 上会损失 0.4 × 1/5。总成功率从 76% 降至 68%。
2. **排序损失为 4 个百分点。** 规定分数越高越应该重规划，就无法选择分数 1 同时跳过分数 2。最优阈值只在分数 3 和 4 重规划，因此舍弃了分数 1 的净收益 (0.6 − 0.4) × 1/5。总成功率从 68% 降至 64%。

两种损失对应不同的实验。压缩损失大时，可以加入带方向的载荷变化历史。排序损失大时，可以保留同一分数，测试允许非单调关系的决策规则。

## 运行示例

以下命令均在仓库根目录执行。项目使用 [Lean 4.19.0](lean-toolchain) 和标准库，可以通过 [Elan](https://github.com/leanprover/elan) 选择指定版本。Python 脚本需要 Python 3.9 或更高版本，无需安装第三方包。

```sh
lake build
lake env lean --run lean/FiveCells.lean
```

[FiveCells.lean](lean/FiveCells.lean) 将五组加权收益差统一写成分母为 50 的分数，直接调用核心证明中的定义，并把一般定理应用于这个例子。

```text
Weighted margins in units of 1/50: [[6, -4], [-6], [2], [8]]
Score totals: [2, -6, 2, 8]
Always keep:    44%
Always replan:  56%
Best threshold: 64%
Score lookup:   68%
Full touch:     76%
Compression loss: 8 percentage points
Ordering loss:    4 percentage points
```

## 核心结论

固定查询成本，以始终继续执行为收益基准。$F$ 表示使用完整触觉信息时的最优收益，$A$ 表示任意分数查表规则的最优收益，$H$ 表示最优阈值的收益，$G$ 表示实际部署阈值的收益。

$$
F-G = \underbrace{(F-A)}_{\text{压缩损失}} + \underbrace{(A-H)}_{\text{排序损失}} + \underbrace{(H-G)}_{\text{阈值选择损失}}.
$$

**定理 2** 证明，阈值规则达到完整触觉最优收益，当且仅当以下两点同时成立。每个同分组内必须存在共同的最优动作。合并同分组后，也不能出现低分组严格偏好重规划、高分组严格偏好继续执行的情况。**推论 3** 进一步分离了实际阈值的选择损失。固定分数和排序时，调阈值只能减小最后一项。

### 从论文跳到 Lean 证明

下表中的声明都位于 `TactileLimits` 命名空间。点击链接可直接查看对应源码。

| 论文位置 | 研究问题 | Lean 证明入口 |
|---|---|---|
| 命题 1 | 新信息何时产生正收益？ | [`Value.exact_value` 和 `strict_value_iff`](lean/TactileLimits.lean#L186-L215) |
| 定理 2 | 合并同分组和强制单调排序会损失多少收益？ | [`Grouped.decomposition` 和 `zero_total_regret_iff`](lean/Threshold.lean#L271-L298) |
| 定理 2 | 一对排序相反的分数能给出多大的损失下界？ | [`Threshold.minimum_regret` 和 `inversion_bound`](lean/Threshold.lean#L87-L146) |
| 定理 4 | 哪些区间端点能达到损失上下界？ | [`Intervals.fixed_cut_bounds` 和 `common_minimizer`](lean/Intervals.lean#L86-L116) |
| 引理 9 | 随机化能否解决输入不可区分的问题？ | [`weighted_randomized_error`](lean/TactileLimits.lean#L19-L56) |
| 第 7.1 节 | 两次读数何时足够？残差幅度受限会怎样？ | [`Contact.two_samples` 和 `bounded_correction_iff`](lean/TactileLimits.lean#L72-L120) |
| 第 7.3 节 | 相同的示范数据能否对应相反的纠正动作？ | [`Identification.same_log` 和 `no_passive_learner`](lean/TactileLimits.lean#L291-L328) |

**形式化范围。** 三份证明文件共检查 51 条声明，包含辅助引理。Lean 覆盖整数收益、有限随机种子列表、区间端点可达性和接触反例。实数区间、稳健随机策略、价格积分、统计保证和带噪触觉公式的推导见论文正文。第 8.2 节说明怎样在机器人上检验这些假设。

## 复现验证结果

```sh
python3 lean/verify.py
python3 examples/examples.py
```

两条命令可以独立运行。只有 Python 时，可以先运行第二条。请保留 Python 默认的断言检查，避免使用 `-O` 参数。

| 检查项目 | 预期结果 | 参考输出 |
|---|---|---|
| [Lean 证明核验](lean/verify.py) | 三个文件共 51 条声明 | [证明依赖与源码哈希](results/verification.txt) |
| [精确分数枚举](examples/examples.py) | 3,905 组有序表、1,296 组区间组合、1,080 组传感与控制参数 | [数值结果](results/examples.txt) |

验证脚本将 Lean 警告视为错误，并逐条检查 `#print axioms` 输出，允许的公理依赖为 `propext`、`Classical.choice` 和 `Quot.sound`。上述数量均为数学检查的规模。示例没有使用新的机器人实验数据。

## 编译与打包

可以直接阅读[论文 PDF](paper/Tactile_Replanning.pdf)。[论文源码](paper/main.tex)已内嵌两张 TikZ 图和参考文献。安装 Make 后，可以从仓库根目录运行以下命令。

| 命令 | 功能 |
|---|---|
| `make check` | 运行 Lean 证明核验、Python 枚举和五组触觉示例。 |
| `make paper` | 用 TeX Live 中的 pdfLaTeX 编译三次，生成 `build/main.pdf`。 |
| `make arxiv` | 重新运行两份验证脚本，将论文源码、证明与日志打包为 `build/Tactile_Replanning_arXiv.zip`。 |

## 引用

```bibtex
@unpublished{sun2026tactile,
  author = {Sun, Shaohua},
  title  = {When Does Touch Change the Decision to Replan?},
  year   = {2026},
  note   = {Research manuscript}
}
```

[机器可读引用信息](CITATION.cff) · [English](README.md)
