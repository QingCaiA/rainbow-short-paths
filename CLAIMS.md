# 定理、量词与 Lean 文件对照

[论文](PAPER.md) · [声明审计](Audit.lean) · [运行日志](verification/check.txt) · [来源及许可](NOTICE.md)

除显式标记外，新声明均在 `Rainbow.Routes` 下。下表的“路径”限于长度为一或二的简单路径，允许不同路径有共同顶点。无向边在副本内比较时允许反向。所有定理均为全称参数或明示存在量词，无数据文件输入。

## 模型

| 对象 | 声明及解释 |
|---|---|
| 宿主、无向边配额 | [Rainbow.mass 与 Caps](Rainbow/Basic.lean) 计有序对，排除对角项。[Rainbow.Matches](Rainbow/Simultaneous.lean#L11) 要求对称且每色有向质量为两倍指定数 |
| 彩虹副本和最小阈值 | [Rainbow.Graph.Copy、Universal](Rainbow/Graph.lean#L15) 使用顶点单射，所有目标边色相等仅允许同一无向边。`Universal` 量化所有更大图阶、所有合法向量。[Middle](Rainbow/Orders.lean#L57) 明示存在正整数分母、最终量词、最小自然数起点及两端实数界 |
| 多重图与一重细分 | [Adj](Rainbow/Subdivide.lean#L11) 的原点为 `W`，细分点为边编号 `E`，二者取不交并。端点函数 `a b` 可让不同编号对应同一对端点。[Sub](Rainbow/Orders.lean#L13) 取 `W = A ⊕ B`，跨部端点自动相异。[Complete](Rainbow/Orders.lean#L107) 取所有有序跨部点对各一次 |
| 模板、路径组和单射分配 | [Book.Format 与 paint](Rainbow/Shield.lean) 是先前的着色规则。[Fence](Rainbow/Fence.lean#L9) 只记录点对的共同三项表。[Packets、Slots](Rainbow/PackingLaw.lean#L12) 记录路径的用边关系和压缩后的端点分配。`Packets` 中的辅助关系可恰取指定路径的边 |
| 统一起点 | [Safe、Start](Rainbow/Uniform.lean#L8) 要求选出一次染色之后，对所有目标、副本、路径组、非空端点集和其中任意有限路径子族成立。有限图可用 `Type` 中的标号表示 |

## 论文结论

| 结果 | 可直接检验的声明 | 核心假设或量词 |
|---|---|---|
| 定理 A 的共同列表 | [indexed_paint](Rainbow/Fence.lean#L26)、[universal_fence](Rainbow/Allocation.lean#L203) | 任意重合的标签。后者要求 $k\ge1,n\ge12288k^{4/3}$ 与精确向量总和 |
| 抽象路径引理 | [routing](Rainbow/PackingLaw.lean#L24)、[capacity](Rainbow/PackingLaw.lean#L71) | 不含配额条件。`routing` 也无需单独假设宿主对称。`capacity` 只需已给分配、两端不同和非空端点集 |
| 一般目标规避 | [obstruction、overload](Rainbow/PackingLaw.lean#L101) | 任意目标，有一个不能分配的路径组或至少 $2s$ 条边不交路径即可 |
| 统一保证的真实增长阶 | [safe_of_fence、safe_upper、safe_lower、uniform_order](Rainbow/Uniform.lean#L17) | `safe_lower` 以 $S(K_{3,6})$ 作见证。`uniform_order` 显式选取 `IsLeast`，最小的是统一性质的起点 |
| 定理 C | [subdivided_paths](Rainbow/Subdivide.lean#L17)、[pull_slots](Rainbow/Sharp.lean#L11)、[in_format](Rainbow/Sharp.lean#L61)、[exact_format](Rainbow/Sharp.lean#L123) | 任意有限无自环的多重图。`InFormat` 量化任意有限两侧、自然数组号与相容着色，未附加配额、相等组大小或行配对 |
| 等号与失败例 | [sharp_capacity](Rainbow/Boundary.lean#L16)、[Long.no_length_three_extension](Rainbow/Limits.lean#L54) | 前者给 $t+1$ 个端点、$2t+1$ 条路径，$t>0$。后者给任意 $t$ 的三边路径族和满足 `Fence` 的对称实现 |
| 矩方法 | [moment、heavy、rectangle](Rainbow/Moment.lean#L14) | 任意二元关系。一般阶矩，后两项为四阶，分别控制高次行数和长方形边数 |
| 引理 D 的例外控制 | [Outside](Rainbow/Outside.lean#L15)、[few_unlit](Rainbow/Outside.lean#L63)、[restricted_row](Rainbow/Outside.lean#L99)、[unlisted](Rainbow/Outside.lean#L166) | 只在例外关系之外要求表命中，单点小度含例外出度，星叶估计只约束到当前层的例外数 |
| 引理 D 的总量 | [layers](Rainbow/Layers.lean#L38)、[sparse_bound](Rainbow/SparseBound.lean#L36) | 前者使用正向四列假设。后者另用转置假设处理末层，返回有向质量上界，系数与下限在同目录明确定义 |
| 同一向量强迫丰富网格 | [off_rich、force_grid、grid_budget](Rainbow/Rich.lean#L25)、[Rainbow.scale_budget](Rainbow/FanBudget.lean#L138) | `force_grid` 是独立的有限染色命题，`grid_budget` 先选 $d,t$，再给分母和逐 $k$ 的向量，覆盖其所有实现 |
| 无冲突组装 | [Placed、realize_copy、realize_rich](Rainbow/Subdivide.lean#L28) | 已放置的每个端点对均丰富即可。点与颜色的互异分别核实，已占顶点和旧色同时计入禁表 |
| 定理 B 的下界 | [from_grid、subdivision_budget](Rainbow/Orders.lean#L19) | $\lvert A\rvert\le4,\lvert B\rvert\le t$ 且 $\lvert A\rvert+\lvert B\rvert+3\lvert E\rvert\le d$。`grid_budget` 本身不依赖目标类型，`subdivision_budget` 在固定类型中对端点函数同时量化 |
| 定理 B 的匹配结论 | [middle_of_obstruction](Rainbow/Orders.lean#L62)、[middle](Rainbow/Orders.lean#L85)、[many_edges](Rainbow/Orders.lean#L100) | 依次允许细分图中的任意不分配证书、原多重图内某个端点集超载、整图超载 |
| 具体无限族 | [three_by、four_by、bundles](Rainbow/Orders.lean#L109) | $t\ge6$ 和 $t\ge4$ 分别是两个充分范围。多重星以总重数为条件。没有断言临界值以下的阶 |
| 与旧判据的差异 | [no_square、old_bound](Rainbow/Boundary.lean#L36)、[peel_subdivision、two_neighbours](Rainbow/Limits.lean#L8) | `no_square` 给至多一个共同邻居。`old_bound` 核验三点侧的所有子集和任意单向选取的无向边集。最后两项直接给退化度二的上下证书 |

## 验收方法

`Audit.lean` 对主要定义执行 `#print`，对全部显式命名的公开定理、引理逐项执行 `#check` 和 `#print axioms`，最后按模块枚举所有库声明。`Replay.lean` 只向外部依赖环境加入本项目的内核声明。若有自设公理、不安全或部分定义、同名证明不一致、重放漏项或非标准传递公理，核验会失败。日志保留模块清单、工具链、依赖提交、完整声明和源文件哈希。重放范围限本库，不含重新证明 Lean 或重建全部外部包。
