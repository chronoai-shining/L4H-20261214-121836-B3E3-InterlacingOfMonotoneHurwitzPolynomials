# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Coulter–Do Conjecture 4.22 on interlacing of bt-monotone Hurwitz polynomials

## Original statement

    For each $i\in\{1,\ldots,n\}$, conjecturally the polynomial $P(t)=\vec H^{(bt)}_{g,n}(\boldsymbol\mu)$ interlaces $Q(t)=\vec H^{(bt)}_{g,n}(\boldsymbol\mu+\mathbf e_i)$. Here $\mathbf e_i$ increments only the $i$th entry.
    
    Interlacing means that $P$ is constant (including zero) and $Q$ has degree one, or that for some integer $d\ge1$, $P$ and $Q$ have degrees $d$ and $d+1$ and all their roots are real. In the second case, their roots $a_1\le\cdots\le a_d$ and $z_1\le\cdots\le z_{d+1}$, listed with multiplicity, satisfy
    $$z_j\le a_j\le z_{j+1}\qquad (1\le j\le d).$$
    
    For a profile $\boldsymbol\lambda=(\lambda_1,\ldots,\lambda_n)$, let $k=|\boldsymbol\lambda|=\sum_{j=1}^n\lambda_j$. The identity pairing is $e_k=(1\,2\mid3\,4\mid\cdots\mid2k-1\,\,2k)$ on $\{1,\ldots,2k\}$. Choose any pairing $m$ such that the union of the edges of $m$ and $e_k$ has alternating components of sizes $2\lambda_1,\ldots,2\lambda_n$, with coincident edges counted as a doubled edge. Then
    $$\vec H^{(bt)}_{g,n}(\boldsymbol\lambda)=
    \frac{1}{\prod_{j=1}^n\lambda_j}
    \sum_{\substack{\tau\in\mathrm{CMono}(m)\\\ell(\tau)=k+2g-2+n}}
     b^{\operatorname{flip}(\tau)}\,t^{\operatorname{hive}(\tau)}.$$
    
    A sequence $\tau=(\tau_1,\ldots,\tau_r)$ is in $\mathrm{CMono}(m)$ if $\tau_j=(u_j\,v_j)$ with $u_j<v_j$, the $v_j$ are odd and weakly increasing, $\tau_1\cdots\tau_r\cdot m=e_k$ under relabeling (rightmost transposition first), and the transpositions together with the involution of $e_k$ generate a transitive action on the labels. The hive number is the number of distinct $v_j$. To count flips, apply $\tau_r,\ldots,\tau_1$ to $m$ in that order. Immediately before each swap, color the union of the current pairing and $e_k$ with alternating signs and give the largest label in each component positive sign. Count the swaps whose endpoints have opposite signs.

## Source or original work

    Xavier Coulter and Norman Do, From Weingarten calculus for real Grassmannians to deformations of monotone Hurwitz numbers and Jucys–Murphy elements, arXiv:2506.04002v1 (4 June 2025). Section 4.3, p. 32, Conjecture 4.22 and the definition of interlacing immediately preceding it.

## Definitions and assumptions

    Let $g\in\frac12\mathbb{Z}_{\ge0}$, let $n\ge1$ be an integer and let $\boldsymbol\mu=(\mu_1,\ldots,\mu_n)$ have positive integer entries. Fix $b\in\mathbb{R}\setminus\{0,-1\}$.
