import Mathlib

/-!
# Capelli determinant = Duflo (determinant)

Source: https://mathoverflow.net/questions/92348
Credit: @henrybjames2006-crypto

Let `gl_n` be the general linear Lie algebra of `n × n` matrices over `ℚ`, with standard basis
`E_{ij}` (1 at entry `(i, j)` and 0 elsewhere), and let `C` be the `n × n` matrix with entries
`C_{ij} = E_{ij}`.

In the symmetric algebra `S(gl_n)` (identified with `MvPolynomial (Fin n × Fin n) ℚ`), `det(C)`
is a `gl_n`-invariant element (in the Poisson center). The Duflo map `Duflo : S(gl_n) → U(gl_n)`
is the composition `PBW ∘ j^{1/2}(∂)`, where `PBW` is the Poincaré–Birkhoff–Witt symmetrization
map and
  `j^{1/2}(x) = det((sinh(ad(x) / 2)) / (ad(x) / 2))^{1/2}`
              `= exp((1 / 2) * tr(log((sinh(ad(x) / 2)) / (ad(x) / 2))))`
              `= exp(∑_{m ≥ 1} (B_{2m} / (4 m (2m)!)) tr(ad(x)^{2m}))`,
acting as a constant-coefficient differential operator on `S(gl_n)`.

In the universal enveloping algebra `U(gl_n)`, the shifted Capelli column determinant is
  `det^{column}(C + diag(n - 1, n - 2, ..., 1, 0) - ((n - 1) / 2) Id)`,
with the column-determinant convention that factors from column `0` come first, column `1`
second, ..., column `n - 1` last.

The claim (MathOverflow 92348; A. Chervov, arXiv:1203.5759, Proposition 1) is that for every
`n : ℕ`,
  `Duflo(det(C)) = det^{column}(C + diag(n - 1, n - 2, ..., 1, 0) - ((n - 1) / 2) Id)`
in `U(gl_n)`.

Conventions:
* Base field `ℚ` (characteristic zero, containing all rational coefficients of the Duflo series
  and half-integer Capelli shifts; the identity over `ℂ` follows by base change).
* `gl_n` is `Matrix (Fin n) (Fin n) ℚ` with its standard commutator Lie algebra structure, and
  `U(gl_n)` is `UniversalEnvelopingAlgebra ℚ (Matrix (Fin n) (Fin n) ℚ)`.
* `adMatrix n` represents `ad(x)` in the standard basis `E_{ab}`: for `x = ∑ x_{ij} E_{ij}`,
  `[x, E_{cd}] = ∑_a x_{ac} E_{ad} - ∑_b x_{db} E_{cb}`, so its `((a, b), (c, d))` entry is
  `δ_{bd} x_{ac} - δ_{ac} x_{db}`.
* Truncating the formal power series for `j^{1/2}` at degree `d = f.totalDegree` is exact when
  acting as a differential operator on a polynomial `f` of total degree `d`, since every higher
  homogeneous term annihilates `f`.
-/

namespace OMA.S_mo_92348

open scoped BigOperators

/-- The universal enveloping algebra `U(gl_n)` over `ℚ`, using the commutator Lie algebra
structure on `Matrix (Fin n) (Fin n) ℚ`. -/
abbrev Ugl (n : ℕ) :=
  @UniversalEnvelopingAlgebra ℚ (Matrix (Fin n) (Fin n) ℚ) _
    LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Standard basis element `E_{ij}` of `gl_n` mapped into the universal enveloping algebra
`U(gl_n)`. -/
noncomputable def stdGen (n : ℕ) (i j : Fin n) : Ugl n :=
  @UniversalEnvelopingAlgebra.ι ℚ (Matrix (Fin n) (Fin n) ℚ) _
    LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
    (Matrix.single i j (1 : ℚ))

/-- Entry `(i, j)` of the shifted Capelli matrix
`C + diag(n - 1, n - 2, ..., 0) - ((n - 1) / 2) Id` in `U(gl_n)`. -/
noncomputable def capelliEntry (n : ℕ) (i j : Fin n) : Ugl n :=
  if i = j then
    stdGen n i j +
      algebraMap ℚ (Ugl n)
        (((n : ℚ) - 1 - (i.val : ℚ)) - ((n : ℚ) - 1) / 2)
  else
    stdGen n i j

/-- Column determinant of the shifted Capelli matrix in `U(gl_n)`, multiplying from column `0`
on the left to column `n - 1` on the right. -/
noncomputable def capelliDet (n : ℕ) : Ugl n :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) •
      ((List.finRange n).map fun j => capelliEntry n (σ j) j).prod

/-- The determinant `det(C)` in the symmetric algebra `S(gl_n) ≃ MvPolynomial (Fin n × Fin n) ℚ`. -/
noncomputable def symDet (n : ℕ) : MvPolynomial (Fin n × Fin n) ℚ :=
  Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))

/-- PBW symmetrization of a monomial `m` in `S(gl_n)` into `U(gl_n)`. -/
noncomputable def pbwMonomial (n : ℕ) (m : (Fin n × Fin n) →₀ ℕ) : Ugl n :=
  let L : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun i =>
      (List.finRange n).flatMap fun j =>
        List.replicate (m (i, j)) (i, j)
  ((L.length.factorial : ℚ)⁻¹) •
    ∑ τ : Equiv.Perm (Fin L.length),
      ((List.finRange L.length).map fun k =>
        let p := L.get (τ k)
        stdGen n p.1 p.2).prod

/-- The PBW symmetrization map `S(gl_n) → U(gl_n)`. -/
noncomputable def pbw (n : ℕ) (f : MvPolynomial (Fin n × Fin n) ℚ) : Ugl n :=
  f.support.sum fun m => MvPolynomial.coeff m f • pbwMonomial n m

/-- Matrix of the adjoint operator `ad(x)` on `gl_n` in the standard basis `E_{ab}`, with
entries in `MvPolynomial (Fin n × Fin n) ℚ`. -/
noncomputable def adMatrix (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (MvPolynomial (Fin n × Fin n) ℚ) :=
  Matrix.of fun u v =>
    (if u.2 = v.2 then MvPolynomial.X (u.1, v.1) else 0) -
      (if u.1 = v.1 then MvPolynomial.X (v.2, u.2) else 0)

/-- Truncated polynomial for `(1 / 2) * tr(log((sinh(ad(x) / 2)) / (ad(x) / 2)))` containing all
terms up to degree `2 * d`. -/
noncomputable def dufloLogHalf (n d : ℕ) : MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ m ∈ Finset.Icc 1 d,
    MvPolynomial.C (bernoulli (2 * m) / ((4 * m * (2 * m).factorial : ℕ) : ℚ)) *
      Matrix.trace ((adMatrix n) ^ (2 * m))

/-- Truncated polynomial for `j^{1/2}(x) = exp(dufloLogHalf(x))` containing all terms of degree
up to `d` (higher terms annihilate any polynomial of total degree `≤ d`). -/
noncomputable def dufloSqrt (n d : ℕ) : MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.C (((k.factorial : ℚ)⁻¹)) * (dufloLogHalf n d) ^ k

/-- Action of the monomial differential operator `∂^α` on `f ∈ S(gl_n)`. -/
noncomputable def applyMonomialDiff (n : ℕ) (α : (Fin n × Fin n) →₀ ℕ)
    (f : MvPolynomial (Fin n × Fin n) ℚ) : MvPolynomial (Fin n × Fin n) ℚ :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).foldl
    (fun acc e => (MvPolynomial.pderiv e)^[α e] acc) f

/-- Action of a constant-coefficient differential operator `q(∂)` on `f ∈ S(gl_n)`. -/
noncomputable def applyDiff (n : ℕ) (q f : MvPolynomial (Fin n × Fin n) ℚ) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  q.support.sum fun α => MvPolynomial.coeff α q • applyMonomialDiff n α f

/-- The Duflo map `PBW ∘ j^{1/2}(∂) : S(gl_n) → U(gl_n)`. -/
noncomputable def duflo (n : ℕ) (f : MvPolynomial (Fin n × Fin n) ℚ) : Ugl n :=
  pbw n (applyDiff n (dufloSqrt n f.totalDegree) f)

/-- MathOverflow 92348: the Duflo image of `det(C)` equals the shifted Capelli column
determinant in `U(gl_n)` for every `n : ℕ`. -/
theorem main : ∀ n : ℕ, duflo n (symDet n) = capelliDet n := by
  sorry

end OMA.S_mo_92348
