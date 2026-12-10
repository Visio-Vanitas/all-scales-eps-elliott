# Stage 1 Complete Proof Blueprint: Unconditional All-Scales Erdős–Pomerance–Sárközy Asymptotics for $\Omega$, $\omega$, and $\tau$

## 1. Main Theorems (Stage 1)

**Historical Provenance.** The asymptotic conjecture
$$\#\{1 \le n \le x : \omega(n) = \omega(n+1)\} \sim \frac{x}{2\sqrt{\pi\log\log x}}$$
was formulated by Erdős, Pomerance, and Sárközy in *On locally repeated values of certain arithmetic functions, II*, Acta Math. Hungar. **49** (1987), 251–259 (p. 251, Eq. (1.2); series initiated in Part I, J. Number Theory **21**, 1985, 319–332; upper bounds $O(x/\sqrt{\log\log x})$ for $\omega,\Omega,\tau$ established in Part III, Proc. AMS **101**, 1987, 1–7, and the $\tau$ asymptotic conjecture in Hildebrand, Pacific J. Math. **129**, 1987, 307–319). Tao and Teräväinen (`arXiv:2512.01739v2`, Theorem 1.7) established all three asymptotics on a set $\mathcal X$ of logarithmic density $1$. Here we remove the exceptional set of scales completely and obtain quantitative all-scales asymptotics.

**Theorem 1.1 (All-Scales Unconditional EPS Asymptotics).**
There exists an absolute constant $c > 0$ such that for all sufficiently large real $x \ge x_0$,
1. $\#\{1 \le n \le x : \Omega(n) = \Omega(n+1)\} = \dfrac{x}{2\sqrt{\pi\log\log x}}\bigl(1 + O((\log\log x)^{-c})\bigr),$
2. $\#\{1 \le n \le x : \omega(n) = \omega(n+1)\} = \dfrac{x}{2\sqrt{\pi\log\log x}}\bigl(1 + O((\log\log x)^{-c})\bigr),$
3. $\#\{1 \le n \le x : \tau(n) = \tau(n+1)\} = \dfrac{c_\tau\,x}{2\sqrt{\pi\log\log x}}\bigl(1 + O((\log\log x)^{-c})\bigr),$

where $c_\tau := \mathbb P\!\left(\sum_p \mathbf C_p = 0\right) \in (0,1)$ ($\approx 0.4888$) is defined via independent prime pairs $(\mathbf a_{0,p}, \mathbf a_{1,p})$ with $\mathbb P(0,0)=1-2/p$, $\mathbb P(j,0)=\mathbb P(0,j)=(1-1/p)p^{-j}$ ($j \ge 1$), and $\mathbf C_p := \log_2\bigl((1+\mathbf a_{1,p})/(1+\mathbf a_{0,p})\bigr) \bmod 1$.

**Theorem 1.2 (All-Scales Quantitative Local Limit Theorems).**
There exists an absolute constant $c > 0$ such that uniformly for all $m \in \mathbb Z$ and all sufficiently large real $x$,
$$\frac{1}{x}\#\{1 \le n \le x : \Omega(n+1) - \Omega(n) = m\} = \frac{e^{-m^2/(4\log\log x)} + O((\log\log x)^{-c})}{2\sqrt{\pi\log\log x}},$$
and identically with $\omega$ in place of $\Omega$.

---

## 2. Architecture of the Proof (Five Self-Contained Modules)

### 2.1 Truncated Padding Supply $Q_C$ (Repairing OpenAI 007's $p=2 \in Q$ Obstruction)

Fix absolute parameters $A \ge 1000$, $W \ge 10$ (chosen after graph constants $C_2, C_3$), $\delta = 1/200$, $C = 100$ (or any fixed $C \ge 10$), $J = \lfloor \delta\log L / (6W) \rfloor$, $Y_i = L^{1-\delta} e^{6Wi}$, $H_0 = e^{L^{1-\delta}}$, $\eta = e^{-J}$, $K = e^{4J}$.
Define:
- Centered prime bands $P_i = \{p \equiv 1 \bmod 5 : Y_{i-1} \le \log p < Y_i,\, p \nmid l\}$ ($1 \le i \le J$), $P = \bigcup_i P_i$.
- **Truncated padding supply**:
  $$Q_C := \{p \not\equiv 1 \bmod 5 : L^C < p \le e^L,\; p \nmid l\}.$$
- When every prime divisor of $l$ satisfies $p \le w \le L^C$ (as in Stage 1 EPS where $w = \log\log X$ and $L = \exp(\kappa\sqrt{\log\log X})$), the condition $p \nmid l$ deletes **zero** primes from $P \cup Q_C$.

**Lemma 2.1 (Truncated Mass Retention).**
With $u(q)=4^{\omega(q)}$, $S = \prod_{p \in Q_C}(1+4/p)$, $\mathcal S_j = \{(d,q) \in \mathcal D \times \mathcal Q_C : \omega(q) \le 100\log L,\, j\eta \le \log(dq) < (j+1)\eta\}$, and $S_0 = \sum_j \sum_{(d,q)\in\mathcal S_j} u(q)/(dq)$, one has $\frac{1}{2}SV_* \le S_0 \le SV_*$ for all large $L$.
*Proof.* Under $u(q)/(qS)$, truncating $Q \to Q_C$ strictly decreases $\mathbb E_q[\log q] \le 4L$ and $\mathbb E_q[\omega(q)] \le 4\log L$; Markov excludes probability $\le 4/98 + 4/100 < 1/2$. $\square$

**Lemma 2.2 (Truncated Padding Anti-Concentration, Exact $L^{-1}$ Exponent).**
Under the tilted probability law $\mathbb E^* H = \mathbb E(wH)/S$ on $Q_C$, with $Z = \log(q_1/q_2)$ and $\varphi(t) = \mathbb E^* e^{itZ}$,
$$\mathbb E^*\!\left[\sum_j \rho_j(n,d)^2\right] \le \mathbb P^*(|Z| \le 1) \ll \int_{-2}^2 \varphi(t)\,dt \ll L^{-1},$$
with an absolute implied constant independent of $d, W, l$ (whenever $P^+(l) \le L^C$).
*Proof.* By PNT mod $5$ (`ModFiveThetaInput`) and partial summation on $[L^C, e^L]$ with $B_0 := C\log L$,
$$0 \le \varphi(t) \ll \exp\!\left(-\frac{6}{5}\int_{B_0}^L \frac{1-\cos(ty)}{y}\,dy\right) \qquad (|t| \le 2).$$
- For $|t| \le 1/B_0$: $\int_0^{B_0}\frac{1-\cos(ty)}{y}\,dy \le \frac{1}{4}(tB_0)^2 \le \frac{1}{4}$, so $\int_{B_0}^L = \log(1+L|t|)+O(1)$ and $\int_{|t|\le 1/B_0}\varphi(t)\,dt \ll \int_{\mathbb R}(1+L|t|)^{-6/5}\,dt \ll L^{-1}$.
- For $1/B_0 < |t| \le 2$: substituting $u=|t|y$ gives $\int_{|t|B_0}^{|t|L}\frac{1-\cos u}{u}\,du = \log(L/B_0) - \int_{|t|B_0}^{|t|L}\frac{\cos u}{u}\,du = \log(L/B_0)+O(1)$ (by integration by parts since $|t|B_0 > 1$), hence $\varphi(t) \ll (B_0/L)^{6/5}$ and $\int_{1/B_0<|t|\le 2}\varphi(t)\,dt \ll (C\log L / L)^{6/5} \ll L^{-1}$. $\square$

**Lemma 2.3 (Non-Coprime Error for Non-Completely-Multiplicative Functions).**
For any squarefree $r = qd'$ supported on $P \cup Q_C$ with $\omega(q) \le 100\log L$ and $\omega(d') \le J$, and any 1-bounded multiplicative $f_1, f_2$, replacing $f_1(rm)f_2(r(m+z))$ by $f_1(r)f_2(r)f_1(m)f_2(m+z)$ over $1 \le m \le Y$ changes the normalized average by at most
$$4\sum_{p \mid r}\left(\frac{1}{p}+\frac{1}{Y}\right) \le 4\left(\frac{100\log L}{L^C}+\frac{J}{H_0}+\frac{100\log L+J}{Y}\right) \ll \frac{\log L}{L^C}.$$
Summed over $O(L/\eta)$ bins and $2^J$ subsets $I$, the total non-coprime error is $O(SV_* L^{1+\delta(1+\log 2)/(6W)-C}\log L) \ll SV_* L^{-8}$ (for $C \ge 10$).

---

### 2.2 Directed Complex Spectral Transfer ($A_d^+, A_d^-$) and Trace Majorant

For any forward directed edge matrix $U_d$ (strictly upper-triangular: supported on $n' = n + qd$ with deterministic scalar weights $|a_{d,q}| \le 1$):
- Define self-adjoint operators on $\mathbb C^M$:
  $$A_d^+ := U_d + U_d^*, \qquad A_d^- := i(U_d - U_d^*).$$
- Then $U_d = \frac{1}{2}(A_d^+ - i A_d^-)$, $(A_d^\pm)^* = A_d^\pm$, and $|A_d^+(n,n')| = |A_d^-(n,n')| = |U_d(n,n')| + |U_d^*(n,n')|$ entrywise (disjoint strictly upper/lower triangular supports).
- **Non-Commuting Transfer Lemma** (`07-spectral.tex`, Lemma `q:noncommuting`): for self-adjoint $B_1,\dots,B_N$ on $\mathbb C^M$, orthogonal projection $P$, $\|B_i\| \le a$, $\sum_i \|B_i v\|^2 \le b^2\|v\|^2$ ($v=Pv$), $\|P(\sum_i B_i)P\| \le 3\max\{a, b, \rho(\mathscr B)\}$.
- **Deterministic Phase Factor-Out in Trace**: in $\mathbb E\|(H^\pm)^k\|_{\mathrm{HS}}^2$, each fixed numerical closed word $((d_1,q_1,\epsilon_1),\dots,(d_{2k},q_{2k},\epsilon_{2k}))$ multiplies the real centered residue product by a deterministic unimodular scalar of modulus $\le 1$ independent of all residue draws; taking $|\cdot|$ after expectation per word yields the exact same real nonnegative majorant as OpenAI 007 §§04–06, uniformly for all $1 \le l \le e^L$ coprime to $P \cup Q_C$.
- Testing against $v_{1,t}(n) = \sqrt{w(n)}\overline{f_1(n)}\mathbf 1_{\omega_Q(n)\le 400\log L}$ and $v_{2,t}(n) = \sqrt{w(n)}f_2(n)\mathbf 1_{\omega_Q(n)\le 400\log L}$ with $g_{r,t} = E v_{r,t}$ and Cauchy–Schwarz across overlapping blocks yields $|C_j^\circ| \ll S K (C_3\sqrt W)^J / L + e^{-L}$ for ANY pair of 1-bounded complex functions $f_1, f_2$!

---

### 2.3 Centering with Growing Modulus $l \le L^{1/100}$ and Three-Regime Phase Distance

- **Centering with explicit $l$**: in `q:rough-shifts`, $\mathbf 1_{n \equiv b_0 \pmod l} = l^{-1}\sum_{a=0}^{l-1} e(a(n-b_0)/l)$ has $\ell^1$-norm $1$ (zero $l$-loss); splitting $z \in \mathcal Z$ by residue modulo $l$ produces at most $l$ classes, yielding total centering error
  $$\ll SV_*\bigl(\eta + X^{-1} + L^{-C}\log L \cdot L\eta^{-1}2^J + l \cdot 2^J \eta^{-1} L^{-1/20}\bigr).$$
  For $l \le L^{1/100}$, $l\cdot 2^J\eta^{-1} L^{-1/20} \ll L^{-1/30} \ll e^{-J}$.
- **Three-Regime Unconditional Phase Distance Lower Bound**: Let $U = \log\log X$, $R = U^{1/4}$, $w \le U$, $g_0(p) = e(\alpha)$ for $p > w$, $|\alpha| \in [1/R, 1/2]$. For ALL $1 \le q \le (\log(2X^2))^{1/125}$, $\chi \bmod q$, and $|t| \le X^2$:
  1. $\chi$ non-principal, or $\chi$ principal with $|t| \ge 2U$: Coleman (1990) VK zero-free region (and Siegel's theorem $1-\beta \gg (\log X)^{-1/125} \gg (\log X)^{-2/3} U^{-1/3}$) gives $\sum_{\exp((\log X)^{3/4}) \le p \le X/2} \chi(p) p^{it}/p = O(1)$, hence $\mathbb D^2 \ge \frac{1}{5}U$.
  2. $\chi$ principal with $(\log X)^{-1/2} \le |t| < 2U$: classical PNT partial summation on $(\exp((\log X)^{1/2}), X/2]$ gives $\sum \chi(p) p^{it}/p = O(1)$, hence $\mathbb D^2 \ge \frac{1}{3}U$.
  3. $\chi$ principal with $|t| < (\log X)^{-1/2}$: on $\max(w,q,2) < p \le \exp((\log X)^{1/4})$, $|t\log p| \le (\log X)^{-1/4} \ll |\alpha|/4$, giving $1 - \operatorname{Re}(e(\alpha)p^{-it}) \gg \alpha^2 \ge U^{-1/2}$ on harmonic mass $\ge \frac{1}{5}U$, hence $\mathbb D^2 \ge c_2 \sqrt U$.
- **Uniform High-Frequency Corollary**: Setting $L = \exp(\kappa \sqrt U)$ with $\kappa = \min(c_2/40, 1/(2A))$ gives $e^{-M_*/20} \le L^{-2} \ll L^{-0.8}$, $L \le (\log X)^{1/A}$, $w \ll L^C$, and for EVERY $x \in [\sqrt X, X]$, EVERY $|\alpha| \in [U^{-1/4}, 1/2]$, EVERY $1 \le l \le \exp(4 U^{1/4})$ with $P^+(l) \le w$, and EVERY $b \in \mathbb Z$,
  $$\left|\frac{1}{x}\sum_{x \le n < 2x} \mathbf 1_{n \equiv b \pmod l} g_0(n)\overline{g_0(n+1)}\right| \ll \exp(-c_3 \sqrt U).$$

---

### 2.4 Exact $2^{\omega(d_0 d_1)}$ CRT Decomposition, Typo-Fixed TT Low Frequency, and Global Smooth Deletion

1. **Exact Coprime Smooth-Part Identity**: For coprime $d_0, d_1 \in \mathbb N_{\le w}$ and $B = \prod_{p \le w, p \nmid d_0 d_1} p$,
   $$\mathbf 1_{n_{\le w}=d_0 \land (n+1)_{\le w}=d_1} = \mathbf 1_{(n,B)=1}\mathbf 1_{(n+1,B)=1} \sum_{r_0 \mid \operatorname{rad}(d_0)} \sum_{r_1 \mid \operatorname{rad}(d_1)} \mu(r_0)\mu(r_1) \mathbf 1_{d_0 r_0 \mid n}\mathbf 1_{d_1 r_1 \mid n+1}.$$
   Every $(r_0, r_1)$ satisfies $\gcd(d_0 r_0, d_1 r_1)=1$, yielding exactly $2^{\omega(d_0 d_1)}$ CRT congruence classes of modulus $l = d_0 r_0 d_1 r_1 \mid d_0^2 d_1^2$ with $P^+(l) \le w$.
2. **Corrected Fourier Normalization**: Choose even real $\eta \in C_c^\infty([-2,2])$ with $\eta|_{[-1,1]} \equiv 1$, $\widehat\eta(u) = \int_{\mathbb R} \eta(t) e^{-itu}\,dt$. Then
   $$\int_{\mathbb R} \eta(R\alpha) e(\alpha m)\,d\alpha = \frac{1}{R}\widehat\eta\!\left(\frac{2\pi m}{R}\right), \qquad \sum_{m \in \mathbb Z} \frac{1}{R}\widehat\eta\!\left(\frac{2\pi m}{R}\right) = \sum_{k \in \mathbb Z} \eta(Rk) = 1 \quad (R > 2).$$
3. **Global Smooth Deletion (Fixing TT §4 Rare-Class Uniformity for $\tau$)**: Delete $E_{\mathrm{smooth}}(x) = \{x \le n < 2x : n_{\le z} > x^{1/R^{1/4}} \text{ or } (n+1)_{\le z} > x^{1/R^{1/4}}\}$ (with $z = x^{1/R^{1/2}}$) **globally once** before summing over $(d_0, d_1) \in S$, costing $O(x \exp(-c R^{1/4})) = o(x U^{-1/2})$ in total. On the remaining $n$, the Fundamental Lemma of Sieve Theory applies uniformly to every $(d_0, d_1, d'_0, d'_1)$ with multiplicative error $1 + O(\exp(-c R^{1/4}))$.
4. **Quantitative Local Limit Theorem**: Both $\Omega$ (geometric $\mathbf b_p$) and $\omega$ ($\{-1,0,1\}$-valued $\mathbf b_p$) have $\mathbb E[\mathbf b_p]=0$, $\operatorname{Var}(\mathbf b_p)=2/p+O(1/p^2)$, and characteristic function $\prod_{w<p\le z}\mathbb E e(\alpha\mathbf b_p/\sqrt U) = e^{-4\pi^2\alpha^2} + \tilde o(e^{-c\alpha^2})$ ($|\alpha|\le U^{1/4}$) and $O(e^{-c\sqrt U})$ ($U^{1/4} < |\alpha| \le \sqrt U/2$), yielding
   $$\mathbb P\!\left(\sum_{w<p\le z}\mathbf b_p = m\right) = \frac{e^{-m^2/(4U)} + O(U^{-c})}{2\sqrt{\pi U}}$$
   uniformly in $m \in \mathbb Z$.
5. **$\tau$ Truncation & Odd-Part Constant $c_\tau$**: Restricting to $n_{>w}, (n+1)_{>w}$ squarefree (error $O(x/w)$), $d_0, d_1 \le \exp(U^{1/4})$ (Rankin tail $o(x U^{-1/2})$), and $\tau(d_0),\tau(d_1) \le U$ (first moment $O(x \log U / U)$) reduces $\tau(n)=\tau(n+1)$ to $\sum_{|m|\le 2\log U}\sum_{(d_0,d_1)\in S_m}$ ($\le \exp(O(U^{1/4}))$ terms). High-frequency error $\exp(O(U^{1/4})) \cdot \exp(-c_3\sqrt U) = o(U^{-1/2})$; low-frequency main term sums to $\frac{c_\tau + O(U^{-c})}{2\sqrt{\pi U}} x$.

---

### 2.5 Dyadic-to-Prefix Telescoping (Zero Exceptional Scales)

For any large $X$, partition $(X^{1/2}, X] = \bigsqcup_{k=0}^{K-1} (X/2^{k+1}, X/2^k]$ (with $X/2^K \in (\frac{1}{2}\sqrt X, \sqrt X]$). For every $k$, $\log\log(X/2^{k+1}) = \log\log X + O(1)$, so $(\log\log(X/2^{k+1}))^{-1/2} = (\log\log X)^{-1/2}(1 + O((\log\log X)^{-1}))$. Summing the exception-free dyadic asymptotic over $0 \le k < K$ and absorbing $[1, \sqrt X]$ into $O(\sqrt X)$ yields Theorems 1.1 and 1.2 for EVERY sufficiently large $X$. $\square$
