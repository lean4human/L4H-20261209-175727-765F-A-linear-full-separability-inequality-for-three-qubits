# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A linear full-separability inequality for three qubits

## Original statement

    Order the three-qubit basis with the first qubit most significant. For a three-qubit matrix $\sigma$ write $p_{xyz}=\sigma_{xyz,xyz}$ and $z=\sigma_{000,111}$. Let $\mathcal S_3$ be the convex hull of pure product projectors $|u_1\otimes u_2\otimes u_3\rangle\langle u_1\otimes u_2\otimes u_3|$ with unit vectors $u_j\in\mathbb C^2$. Then every $\sigma\in\mathcal S_3$ satisfies $\operatorname{Re}z\le\frac15\left(\frac{p_{001}}6+\frac{3p_{110}}2\right)+\frac45\left(\frac{p_{000}}{12}+\frac{p_{011}}{12}+\frac{3p_{101}}4+\frac{3p_{110}}4\right)$.

## Source or original work

    Mathesis: consiglio-apollaro-wiesniak-2022-xmems-css-shape, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23904463-refuting-the-x-mems-closest-separable-state-conjecture-in-arxiv-2209/blob/530d0ac3e702a7ef4116a51af548b8071c6c00c4/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 4391..4652 sha256 5e09455904a2505eca1f894b196a56a987bd8907bbf86157bfb229d924c7b352
    Mathesis target: mathesis-papers/10.5281-zenodo.23904463-refuting-the-x-mems-closest-separable-state-conjecture-in-arxiv-2209/direct-2fe38a54c9266489a57077e8
    Source SHA-256: d61c3a26aee023332a0312a79b9dc97624ef5957b9bc5d0fd1388ddc1cdefcc5
    Target SHA-256: 4a7c805288eda467ce0aada91a4fe26d390804e39a31552f39bb5d2cfb9c7ecd
    Public package SHA-256: 7daf9dd4dba1d5f091f0e976c03abd32034f3dbab053c0ed7dd8bcc5163f0834

## Definitions and assumptions

    definitions: $p_{xyz}=\sigma_{xyz,xyz}$, $z=\sigma_{000,111}$; basis ordered with first qubit most significant. $\mathcal S_3$: convex hull of pure three-qubit product projectors.
    
    domains: $\sigma\in\mathbb C^{8\times8}$, $\sigma\in\mathcal S_3$.
    
    quantifiers: For every fully separable three-qubit $\sigma$.
    
    assumptions: $\sigma\in\mathcal S_3$.
    
    boundaries: Holds for all of $\mathcal S_3$ including product states and boundary points; equality attained by $S_*=S(3/8,9/16,1/16)$ (halfspace $h=0$).
    
    nonvacuity: $\mathcal S_3$ is nonempty (e.g. $|000\rangle\langle000|$); the inequality is tight at $S_*$ and is violated by $\eta$ (Tr$(H\eta)=1/512$), so it is a nontrivial entanglement witness.
    
    prerequisites: Positivity of local $2\times2$ density matrices; weighted AM–GM; linearity under convex mixtures.
