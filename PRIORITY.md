# 文献比较与查新边界

2026 年 12 月 13 日，北京时间。检索先核对问题和构造来源，再按已证明的命题分别比对。下文日期区分报告、预印本与本账号公开提交。未发现涵盖本次全部量词或直接给出两个起始例同阶上下界的更早证明。该判断受索引、接口和并行研究限制。未确认数学结论、方法或形式化的世界首创性。

## 1　原问题与公开时间

* [Gyárfás、Pálvölgyi、Patkós、Wales，2019-03-11](https://arxiv.org/abs/1903.04380) 给出三角形情形的配额存在性与阶问题。[Feffer、Fu、Yan，2019-10-30](https://arxiv.org/abs/1910.13623) 改进界。此处只作前史。
* [Jun Yan 的报告记录](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/)列有 2023-05-19 的 Warwick Combinatorics Seminar。[报告第 31 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)已问所有退化度二图的阶，前部采用连通图表述。报告日期不证明文件的首次上线时间。
* [Wu、Yan，arXiv:2309.05606v1，2023-09-11](https://arxiv.org/abs/2309.05606) 的[第 1–2 页](https://arxiv.org/pdf/2309.05606v1#page=2)给出这里采用的原文。定义 1.3 对一般图 $H$ 和正整数 $k$ 取最小的 $N$。所有 $n\ge N$ 以及每一个和为 $\binom n2$ 的有序非负整数向量，都须存在逐色边数准确、避开彩虹 $H$ 的实现。彩虹要求整个副本的边色两两不同，允许额外边。不存在起点时取无穷。问题 1.5 问有限性和阶。引理 1.4 记录子图反单调性，定理 1.2、1.7–1.9 分别给三角形、森林、较高退化度和退化度二的一般结论。退化度二的原界为 $\Omega_H(k)$ 和 $O(k^{3/2}/\sqrt{\log k})$。

没有找到原作者单独提出本文的路径容量问题、指定一重细分族或模板逆命题的证据。两个具体图族属于上述退化度二公开问题，另外的结构命题是本文为解决子问题引入的。

## 2　相同参数下最接近的公开证明

下表链接均锁定到 GitHub 返回的公开提交，按北京时间列日。代码复用另见 [NOTICE](NOTICE.md)。

| 来源 | 已有内容与本次区别 |
|---|---|
| 12-12 [圈和伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) | 处理圈和含圈伪森林，提供非诱导无向副本及最小阈值框架。这里允许原图有许多独立的环 |
| 12-12 [风车早期界](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[一般风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) | 已有共点三角形结果、大小色预算及逐层计数。本文不主张发明分层、禁色或预算分组 |
| 12-12 [退化度二分离](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)、[划分障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7) | 已有线性阶障碍、有限结构证书、矩形分配及小图分类。本文不假定两森林划分是阶的充要条件 |
| 12-13 [书图第三页](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) | 直接上游。[Shield](https://github.com/QingCaiA/rainbow-book-quotas/blob/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1/Rainbow/Shield.lean) 已逐对给出两色加直边色的命中表，具体混合点对的证明已经使用较小组号。本文从同一着色提取跨点对可共用的位置，证明全局路径界、无配额模板逆向实现以及长度三反例。支付算法、上界常数及单本书的阶属于前作 |
| 12-13 [局部调色板及宝石图](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e) | 改变同组内边的规则，得到每个 $u$ 点集至多 $u+\lfloor u/2\rfloor-1$ 色。[old_bound](Rainbow/Boundary.lean#L45) 证明整个三点侧例族在每个子集都满足相应边数限制，旧数字界不能判定。未声称新着色同时给出旧调色板界 |
| 12-13 [多环仙人掌](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233) | 同阶上界来自两部内无彩虹环且从一侧看另一侧为单色行。新证书以短路径的联合使用为限制，无须双森林切分 |
| 12-13 [有序划分](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)、[全邻点障碍](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81) | 前者排除基本划分条件的逆向推断，后者排除有序版本的逆向推断，并约束达到 $2u-3$ 条边时的结构。本文既没有采用该逆向推断，也没有对增长阶的数目设限 |
| 12-13 [共点书图](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) | [Supply](https://github.com/QingCaiA/rainbow-book-gluing/blob/25b90c5021e0eb97e23fdc9f39512eaf35f11d05/Rainbow/Supply.lean) 已能强迫经过一个指定根的一组丰富书脊。去掉书脊就已给多重星一重细分的下界。因此 `bundles` 的下界不计新结果。这里一次强迫四个根和同一批另一侧端点间的所有丰富关系，允许一整批点对完全无表 |
| 12-13 [无书脊二步路](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501) | $K_{2,3}$ 的阶更高，$K_{2,t}$ 在 $t\ge4$ 时为 $k^{4/3}$ 阶。`capacity` 对两个端点的规避恰给已知推论。新起始例中每对端点甚至至多有一个共同邻居，见 [no_square](Rainbow/Boundary.lean#L36) |
| 12-13 [七点三角形链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) | 其匹配阶为 $(k^4/\ln k)^{1/3}$，强调同属退化度二不能预设离散三分法。此处研究一重细分中固定长度的短路径组，不涉及该链的上下界 |

## 3　逐项排查相邻理论

### 3.1　$(2,1)$ 稀疏性与方向分解

[Whiteley，1988](https://doi.org/10.1137/0401025) 是拟阵并与刚性理论的早期来源。[Streinu 与 Theran，2007-03-31，修订版第 7 页定理 3 及推论 5](https://arxiv.org/pdf/0704.0002#page=7)在下参数区间处理紧图与映射图、树的分解。[Haas、Lee、Streinu、Theran，2007-04-29](https://arxiv.org/abs/0704.3843)也以映射分解研究稀疏性。每个非空顶点集至多 $2s-1$ 条边正是经典 $(2,1)$ 稀疏计数。

本文的私人位置与每点最多为一条边提供出端相对应，整数位置由较低秩端提供。相关定向与稀疏计数有明确前史。本文的增量在于从可实现所有重数的特定着色得到**彩虹子图中边不交短路径的压缩图**上的共同位置，并由给定位置反向构造模板内的彩虹细分。原始分解问题没有指定每色重数或上述宿主着色。本文不将一个通用的稀疏图分解定理作为新结果，也未在 Lean 中证明单凭数值不等式就存在 `Slots`。

### 3.2　公共邻居矩与稀疏例外

[Kővári、Sós、Turán，1954](https://doi.org/10.4064/cm-3-1-50-57) 的禁完全二部图双计数是矩估计的经典来源。本文的一般阶矩是方便递归和取整的版本。新证明需要两次不同的控制。每一层可容许常数个外部观察点整行失效，在末层还要在例外关系的转置上对 $n$ 乘 $O(b)$ 的区域付费。旧的逐脊覆盖不能向丰富点对强加短表，前作共点书图允许的附加表又要求例外时仍受邻接列表约束。`sparse_bound` 对例外点对完全不要求命中条件，改用两向的四列公共行上限。`grid_budget` 给出一次实现后仍可选择禁色集合的共同丰富端点。未找到可直接给出此带色质量界的先例。

### 3.3　彩虹嵌入、细分、反 Ramsey 参数

* [Kim、Kühn、Kupavskii、Osthus，2018-05-22](https://arxiv.org/abs/1805.08424)研究局部有界染色。逐色的总边数控制允许很大的单色星，不能直接替代逐点约束。
* [Jiang、Letzter、Methuku、Yepremyan，2024](https://doi.org/10.1002/rsa.21186)从正常边染色和宿主密度得到彩虹团细分。[Tomon，2022-01-28](https://arxiv.org/abs/2201.12309)还处理规定细分长度及鲁棒性。两篇的彩虹结论使用正常边染色。本文允许相邻边同色，规定每条路径恰两条边，先构造一份大小色配额再量化它的所有实现。不能仅凭讨论对象同为细分图认定同一结论。
* [完全二部宿主上的反 Ramsey 数](https://doi.org/10.1016/j.akcej.2019.08.010)研究规避时的用色数。这里宿主是完全图，左部点数上限施加于被细分的目标。统一起点还要求每份有编号的重数向量可用。本文没有计算通常反 Ramsey 数。以“丰富”命名一对能绕开禁色表的点也不构成独立新方法主张。

## 4　公开代码、检索方法与限制

以 [Google DeepMind 的 Wu–Yan 形式化固定版本](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)为对照，核对 [Defs](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean) 和 [DegeneracyTwo](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean)。其一般阶界和三角形已有形式化。本库沿用本账号已有的有序对质量和无向拷贝定义，并独立核验新增命题。没有引入该外部证明树。

* 中英文关键词包括题名、作者、`2309.05606`、`colour distribution sequence`、`rainbow H-free`、`prescribed multiplicities`、`Gallai colorings`、`rainbow 1-subdivision`、`complete bipartite`、`rainbow immersion`、`edge-disjoint paths`、`anti-Ramsey`、`locally bounded`、`(2,1)-sparse`、`maps-and-trees`、`Zarankiewicz`、无彩虹子图、配额、退化度二、细分图。查过英美两种拼写、作者页面、预印本、相关期刊、论文参考线索及 GitHub。
* GitHub 代码检索的 `rainbowColorThreshold extension:lean` 和 `"2309.05606" extension:lean` 分别返回 5 和 6 项，指向上述同一形式化项目。`"rainbow" "subdivision" "quota" extension:lean` 返回的 7 项在法规文本仓库。两组包含 `rainbow H-free` 或 `1-subdivision` 与 `distribution` 的 TeX 查询未命中。连已知的近期仓库也可能未被代码索引，因此另行逐项核对固定提交。
* Crossref 书目关键词查询的前八项没有直接匹配。OpenAlex 被引列表和 Semantic Scholar 本次请求均返回 429，未取得完整的被引清单。未由此推断零引用。未逐篇覆盖其他语言、会议稿、未索引学位论文、平行研究和其他证明助手。
* 本文区分三个问题。数学上，未检出已给出上述路径定理、例外关系下的丰富网格和两个起始例精确阶的早先结果。方法上，分配算法、点对命中、矩、稀疏性及贪心避色有先例。形式化上，未检出相同主声明的更早 Lean 库，不能排除未索引的等价形式化。核验记录只检验推导。
