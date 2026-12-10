# Stage 1 全尺度 EPS 与 Stage 2 定量二点 Elliott 形式化报告

在基线 `e6f84fd` 上，Lean 4.36.0 验证了四个 Stage 1 主定理、三个 Stage 2 主定理、四个推论及五个必要性反例。Stage 2 的三个主定理以四项文献命题为显式前提。Stage 1 的四个主定理以全部八项文献命题为前提，并在每个充分大的实数前缀上成立。本文中的“全尺度”指没有例外尺度集。文献前提和内核公理分别审计。[Stage 1 主定理](lean/AllScalesEPSElliott/Assembly/AllScalesEPSMain.lean) · [Stage 2 主定理](lean/AllScalesEPSElliott/Stage2Elliott/MainTheorem.lean)

## 结论与量词

* **Stage 2。** 对每个实数 $X\ge3$，允许两个函数随 $X$ 改变。对每个正整数位移 $h\le L^{1/100}$ 和每个整数剩余类 $b$，非归一化定理适用于所有 $l\ge1$。归一化定理适用于 $1\le l\le L^{\varepsilon_0}$。两条结论共用 `uniform_quantitative_binary_elliott_joint` 的常数。普通互素积性足够，主定理也涵盖在所有正整数上取零的函数。固定 $h,l$ 的特化对所有 $X\ge3$ 给出常数 $C_{h,l}$。[共同定量估计](lean/AllScalesEPSElliott/Stage2Elliott/MainTheorem.lean) · [固定参数的吸收](lean/AllScalesEPSElliott/Stage2Elliott/FixedRate.lean)
* **Stage 1。** 对 $F=\Omega,\omega$，全前缀局部极限定理同时控制每个 $m\in\mathbb Z$ 的差分计数，误差为 $O(U^{-5/8})$，其中 $U=\log\log X$。令 $m=0$ 得到前两项 EPS 结论。$\tau$ 的等值计数除以 $X$ 后，主项为 $c_\tau/(2\sqrt{\pi U})$，误差同为 $O(U^{-5/8})$，且 $0<c_\tau<1$。[四条定理的精确签名](lean/AllScalesEPSElliott/Assembly/AllScalesEPSMain.lean)
* **推论。** 有限尺度逆定理给出 $M_*\le B_1\log(B_2/\eta)$。Mertens 上界 $M_*\le 2\sum_{p\le X}1/p$ 处理对数截断生效的分支。混合推论给出 Liouville 和 Möbius 函数分别对任意一有界积性函数的归一化进展相关界。闭区间推论在两个端点上使用同一距离下界，给出 $[X,2X]$ 和 $[X,X+H]$ 的节省，其中 $X(\log X)^{-c_0/2}\le H\le X$。第四个推论同时给出普通频率相关和 $\tau$ 所用进展相关的 $\exp(-c\sqrt U)$ 界。[推论入口](lean/AllScalesEPSElliott/Stage2Elliott/Corollaries.lean) · [闭端点](lean/AllScalesEPSElliott/Stage2Elliott/ClosedIntervals.lean) · [Stage 1 高频估计](lean/AllScalesEPSElliott/Stage2Elliott/StageOneHighFrequency.lean)

## 文献前提

[文献接口文件](lean/AllScalesEPSElliott/LiteratureInputs.lean) 中恰有八个 `structure … : Prop`。原有七项的定义保留，仅新增最后一项。

| 命题 | 形式化中使用的内容 |
|---|---|
| `ModFiveThetaInput` | 模 5 的两类素数对数和。用于 Chebyshev 界、素数带及 padding 的素数和 |
| `MertensInput` | 素数倒数和。用于均值、粗糙数 Fourier 界、距离及低频模型 |
| `MRTShortExponentialInput` | MRT v3 定理 1.7。固定同一频率后对短和作积分 |
| `ColemanVKPrimeSumInput` | 高频窗的特征扭曲素数和估计 |
| `ClassicalPNTPrimeSumInput` | 中间频率窗的素数和估计 |
| `FundamentalSieveLemmaInput` | 区间余项形式的二维基本筛引理，用于 Stage 1 |
| `SmoothNumberTailInput` | 单个整数光滑部分的 Rankin 型尾界，用于 Stage 1 |
| `OpenAI007WordwiseTraceAndCutInput` | 无相位算术边的逐词期望绝对值之和、两端删边的非负包络，以及测试向量所需的截断站点权重均值 |

007 原文对固定 $h,l$ 陈述非回溯矩估计。新接口采用其证明中的逐词上界，并把截断 $Q$、跳选素数带及移动 $h,l$ 的一致性作为 Sol 审核过的扩展显式列为前提。该扩展本身未在本仓库重新证明。$C_1,C_2,C_{\rm cut}$ 在 $A,W,L$、块和函数之前量化。测试权重均值为有限律对平移整数区间的截断权重比较。接口不量化积性函数或边相位，也不假设压缩算子范数、双线性估计或最终相关界。[007 的取迹证明](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/04-paths-trace.tex) · [算术图和逐词矩的 Lean 定义](lean/AllScalesEPSElliott/Stage2Elliott/ArithmeticGraph.lean) · [Sol 的参数审核](../goldbach-factgraph/probes/2026-12-10-stage2-uniform-quantitative-elliott/sol_stage2_redteam_report.md)

## Stage 2 证明链

1. **距离和幅度亏损。** $M_*$ 的素数截断为 $X/2$，高度为 $X^2$，模数上界为 $(\log(2X^2))^{1/125}$。两类模 5 对数和相加得到 $\theta$，由此控制所有素数幂的 $\log(p^k)$ 权重。互素分解、有限 Euler 积与 Mertens 界给出 `elementary_halberstam_richert_upper`。大亏损分支对每个 $b$ 成立，平移第二个函数的代价至多为 $h/X$。整个证明没有加入 Hall–Tenenbaum 或 Chebyshev 文献前提。[尺度](lean/AllScalesEPSElliott/Stage2Elliott/ElliottScale.lean) · [素数幂](lean/AllScalesEPSElliott/Stage2Elliott/ChebyshevElementary.lean) · [初等均值](lean/AllScalesEPSElliott/Stage2Elliott/ElementaryMean.lean) · [Case 1](lean/AllScalesEPSElliott/Stage2Elliott/CaseOne.lean)
2. **素数带与有效质量。** 在 $M\ge25$ 的统一阈值上证明 $8\#\mathrm{bad}\le M$，取 $J=\lfloor M/2\rfloor=\lfloor\log L/(2400W)\rfloor$ 个好带。两个 Euler 积的损失合计不超过 $L^{11\lambda_0}$。只有全整除项的因子分布使用包含概率 $4r_p/(p+4r_p)$。图的 $u,S,w,\rho$ 沿用原权重。在同一组选出的数值标签和分箱上，$S_0^e\ge L^{-11\lambda_0} S V_*/2>0$。[好带及 Euler 比](lean/AllScalesEPSElliott/Stage2Elliott/GoodBandSelection.lean) · [实际图上的保留质量](lean/AllScalesEPSElliott/Stage2Elliott/TiltedEffectiveMassSupply.lean)
3. **加相图。** 对每对定向词，先对实际整数块原点取期望，再取绝对值。`nonbacktracking_hs_word_bound` 支持任意确定性的一有界系数，`large_eigenvalue_origins` 控制异常块。将 $Q$ 次数、padding 密度和禁止路径用于边，$P$ 次数用于后置投影。行界使用固定环境中的 padding 逆向归纳；两个 Hermitian 部分分别使用加权 Schur 界和非交换谱转移，再重建定向算子。两个独立测试向量和精确的重叠重数给出区间相关界，包含边界和取整误差。原和与保留和之差由无相位非负包络直接控制。[删边与取迹](lean/AllScalesEPSElliott/Stage2Elliott/DirectedGraphCorrelation.lean) · [矩阵到算子的转移](lean/AllScalesEPSElliott/Stage2Elliott/MatrixTransfer.lean) · [块平均](lean/AllScalesEPSElliott/Stage2Elliott/BlockAverage.lean) · [谱估计](lean/AllScalesEPSElliott/Stage2Elliott/SpectralCorrelation.lean)
4. **中心化及常数。** 零值相位也满足乘法分解。非互素误差以绝对值逐项累加，保留余缺因子的倒数。用长度 $hD$ 的第二 Fourier 窗得到单个剩余类的 $L^{-21/20}+h L^{-31/20}$ 界，小乘子项对 $h\ge1$ 强于所需的 $\sqrt h L^{-21/20}$。分箱、缺失标签和 $l$ 个剩余类求和后再除以实际的 $S_0^e$。取 $C_Q=100$，$\kappa=1/40$，$A\ge1000$ 且 $A>C_1+20$，选 $W\ge10$ 使 $e^5 C_3/\sqrt W\le e^{-1}$，然后取 $\lambda_0=1/(200000W)$，$a=1/(2400W)$，$\varepsilon_0=\lambda_0/4$，$\beta=\lambda_0/2$。对 $l\ge L^{\lambda_0}$ 直接按进展计数；较小的 $l$ 与所选素数自动互素。用 $L^{-\gamma}=\max((\log X)^{-\gamma/A},\exp(-\kappa\gamma M_*))$ 处理小尺度。[移动中心化](lean/AllScalesEPSElliott/Stage2Elliott/MovingCenteringAndDivision.lean) · [有效质量除法](lean/AllScalesEPSElliott/Stage2Elliott/SmallDefectRate.lean) · [全模数组装](lean/AllScalesEPSElliott/Stage2Elliott/RateAssembly.lean)

## Stage 1 与必要性反例

高频估计直接使用归一化的 Stage 2 定理。三频段素数距离下界同时覆盖 $\Omega,\omega$ 的相位和带小素数互素条件的函数。对 $\tau$，精确 CRT 展开保留两个未用素数的互素条件，并将其放入两个积性函数；每个光滑类的代价至多为 $\tau(d_0)\tau(d_1)$。对所有允许光滑类先控制缺失模型质量，再筛选奇部相等的类。低频联合测试对互斥的类只计一次筛误差。由此得到以 $c_\tau$ 为常数的二进区间主项，经取整和前缀求和推广至实数 $X$。[带互素条件的 CRT](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticCRT.lean) · [低频联合模型](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticJointLaw.lean) · [直接模型尾界](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticModelMomentRetained.lean) · [二进区间](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticDyadic.lean) · [全实数前缀](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticPrefix.lean)

对左右两个光滑部分，独立模型分别给出 $\mathbb E[d_i^{1/\log w}]\le e^K$ 和 $\mathbb E[\tau(d_i)]\le C\log w$。前者的单素数因子精确为 $(1-1/p)/(1-p^{1/\log w}/p)$。用 Markov 不等式控制两个边缘分布，实际保留类的缺失质量至多为 $2\exp(K-\log T/\log w)+2C\log w/H$。取 $w=\lfloor U\rfloor$、$T=\exp(U^{1/4})$、$H=U$ 得到 $O(U^{-5/8})$。最终的 `all_scales_eps_tau` 在证明项中使用这两个矩估计。[指数矩](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticModelMoment.lean) · [除数一阶矩](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticModelMomentDivisor.lean) · [保留类质量](lean/AllScalesEPSElliott/LowFrequency/TauArithmeticModelMomentRetained.lean)

五个必要性反例均不取文献命题作为参数。它们分别给出奇素数上的完整二次特征移位和、素数连乘模数的精确归一化均值、死带导致的零质量、$h=11$ 时标签 $11,31,11$ 的消失与重现，以及对每个 $N\ge1$ 用 CRT 构造的相关等于 $1$ 的无限制位移。最后一项构造完全积性的第二个函数，并控制指定素数在相应平移整数中的精确赋值。[前四个反例](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCounterexamples.lean) · [任意正整数 N 的 CRT 构造](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCRT.lean)


## 构建与审计

| 检查项 | 核验结果 |
|---|---|
| 工具链 | Lean v4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 项目 Lean 源文件 | 138 个，19,323 行，最大文件 365 行 |
| 源码显式公开定理 | 420 个。基线按相同口径为 234 个 |
| 项目冷构建 | 从空项目构建目录开始，使用固定 Mathlib 缓存。按依赖顺序逐模块构建，警告视为失败。全部 138 个模块通过 |
| 最终整库命令 | `timeout 180 lake build` 成功，Lake 报告 7,946 个任务，零错误、零警告 |
| 内核公理审计 | 1,099 个不同的公开内核定理均通过。包括自动生成的等式和投影。16 个交付目标另有显式检查，总计 1,115 条输出 |
| 源码静态检查 | 138 个模块均关闭隐式参数推断及异步 elaboration。禁用标记、整体 Mathlib 导入、自定义公理和超长文件均为零 |

[VerifyAll.lean](lean/AllScalesEPSElliott/VerifyAll.lean) 从导入模块的内核声明枚举公开定理，逐个运行 `#print axioms`，并在出现白名单以外的依赖时使检查失败。允许集合为 `{propext, Classical.choice, Quot.sound}`。单独执行 `timeout 180 lake env lean lean/AllScalesEPSElliott/VerifyAll.lean` 得到相同结论。全部 Lean/Lake 调用设有 180 秒超时，项目编译由互斥锁串行执行。

另行遍历最终证明项，核对了联合 Elliott 定理到 15 个指定中间结果、$\tau$ 主定理到 9 个中间结果、联合局部极限定理到 2 个中间结果的传递依赖。复跑 Stage 1 数学检查脚本通过；Stage 2 红队脚本的标准输出与归档结果逐字节一致。[Stage 1 检查脚本](scripts/verify_stage1_math.py) · [Stage 2 检查脚本](../goldbach-factgraph/probes/2026-12-10-stage2-uniform-quantitative-elliott/verify_stage2_redteam.py)
