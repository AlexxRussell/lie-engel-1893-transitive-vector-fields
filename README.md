# Polynomial and Exponential-Polynomial Normal Forms for Transitive Complex Lie Algebras of Vector Fields

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25678330](https://doi.org/10.5281/zenodo.25678330)

[Read the paper (PDF)](paper/lie_engel.pdf) · [LaTeX source](paper/lie_engel.tex) · [Symbolic G2 chart checks](code/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In volume III of *Theorie der Transformationsgruppen* (1893, pp. 177 and 313), Sophus Lie and Friedrich Engel conjectured that in every dimension $n$, every finite-dimensional transitive complex Lie algebra of holomorphic vector fields admits local coordinates with exponential-polynomial coefficients, and every primitive Lie algebra admits purely polynomial coordinates. Answering all three parts of Question 12 of *Forgotten Open Questions* affirmatively for every prescribed Lie pair $(\mathfrak{g}, \mathfrak{h})$:

1. **General transitive Lie algebras (Lie & Engel 1893, p. 177):** Every finite-dimensional complex Lie pair $(\mathfrak{g}, \mathfrak{h})$ admits a local holomorphic chart in which all vector-field coefficients are polynomials in the coordinates and finitely many single-coordinate exponentials $e^{\lambda_j w_j}$.
2. **Reductive and primitive Lie algebras (Lie & Engel 1893, p. 313):** Every pair $(\mathfrak{g}, \mathfrak{h})$ with reductive ambient algebra $\mathfrak{g}$ (regardless of whether $\mathfrak{h}$ is algebraic or spherical), and consequently every primitive transitive Lie algebra of holomorphic vector-field germs, admits a purely polynomial chart.
3. **Explicit 11-dimensional $(\mathfrak{g}_2, \text{principal }\mathfrak{sl}_2)$ chart:** A direct conjugate Bruhat section $s = c^{-1} \exp(U)\, t\, \exp(Z)\, c$ with constant transverse determinant $112$ gives explicit polynomial formulas for all 14 generators of $\mathfrak{g}_2$ in 11 variables.

## Proof Idea

A self-contained projective-orbit reduction constructs a parabolic $P = U \rtimes L$ and an $\mathfrak{m}$-centralized transverse subspace $W \subset \mathfrak{u}^-$ on any semisimple homogeneous space $S/K$. A single torus-variable substitution $t_1 = x_1 D(Z)^2$ eliminates the transverse determinant $D(Z)$ from all base velocities, stabilizer remainders, and logarithmic denominator derivatives. Passing to the Zariski closure of the projected isotropy in the Levi factor splits off abelian exponential coordinates, and scaling a basis of the nilpotent ideal $\mathfrak{n} = [\mathfrak{g}, \mathfrak{r}]$ by powers of the denominator along its lower central series absorbs every remaining rational pole.

## Verification Scope

All theorems are proved analytically in full in `paper/lie_engel.pdf`. Symbolic Python scripts in `code/` independently construct and verify all bracket relations and transversality for the explicit 11-variable $(\mathfrak{g}_2, \mathfrak{sl}_2)$ polynomial chart.

## Acknowledgements and Use of Automated Tools

The author directed the investigation and verification and takes full responsibility for the mathematical content. Large language models and symbolic computation tools were used to assist with proof search, literature checks, drafting, and algebraic verification of the explicit $\mathfrak{g}_2$ chart.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the verification scripts.
