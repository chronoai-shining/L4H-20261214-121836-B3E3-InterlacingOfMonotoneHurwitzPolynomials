import Mathlib

open scoped BigOperators

/-- (j, false) and (j, true) have one-based labels 2j+1 and 2j+2. -/
abbrev CoulterDo422.Point (k : ℕ) := Fin k × Bool

abbrev CoulterDo422.Matching (k : ℕ) :=
  {p : CoulterDo422.Point k → CoulterDo422.Point k //
    Function.Involutive p ∧ ∀ v, p v ≠ v}

open CoulterDo422

/-- The identity matching from Definition 2.2. -/
def CoulterDo422.identityPartner {k : ℕ} (v : Point k) : Point k :=
  (v.1, !v.2)

def CoulterDo422.pointLabel {k : ℕ} (v : Point k) : ℕ :=
  2 * v.1.val + (if v.2 then 2 else 1)

/-- The components of the union of the identity matching and p. -/
def CoulterDo422.sameComponent {k : ℕ} (p : Point k → Point k)
    (x y : Point k) : Prop :=
  Relation.EqvGen (fun u v => v = identityPartner u ∨ v = p u) x y

/-- A type profile counts half the vertices in each alternating component. -/
def CoulterDo422.hasCosetType {k n : ℕ} (m : Matching k) (μ : Fin n → ℕ) : Prop :=
  ∃ component : Point k → Fin n,
    (∀ x y, component x = component y ↔ sameComponent m.val x y) ∧
    ∀ i : Fin n, (Finset.univ.filter fun v => component v = i).card = 2 * μ i

abbrev CoulterDo422.Transposition (k : ℕ) := Point k × Point k

/-- Apply the first i swaps in increasing order of their positions, starting at e_k. -/
def CoulterDo422.afterPrefix {k r : ℕ} (τ : Fin r → Transposition k) :
    ℕ → Point k → Point k
  | 0 => identityPartner
  | i + 1 =>
      if hi : i < r then
        let s := τ ⟨i, hi⟩
        let σ := Equiv.swap s.1 s.2
        fun v => σ (afterPrefix τ i (σ v))
      else
        afterPrefix τ i

/-- The connected monotone factorizations of Definition 3.8. -/
def CoulterDo422.isConnectedMonotone {k r : ℕ} (m : Matching k)
    (τ : Fin r → Transposition k) : Prop :=
  (∀ i, pointLabel (τ i).1 < pointLabel (τ i).2 ∧ (τ i).2.2 = false) ∧
  Monotone (fun i => pointLabel (τ i).2) ∧
  afterPrefix τ r = m.val ∧
  ∀ x y : Point k,
    Relation.EqvGen (fun u v => v = identityPartner u ∨
      ∃ i, (u = (τ i).1 ∧ v = (τ i).2)) x y

/-- Definition 4.1 gives positive charge to the largest label in each component. -/
def CoulterDo422.haveOppositeCharges {k : ℕ} (p : Point k → Point k)
    (s : Transposition k) : Prop :=
  ∃ charge : Point k → Bool,
    (∀ v, charge v ≠ charge (identityPartner v) ∧ charge v ≠ charge (p v)) ∧
    (∀ v, (∀ u, sameComponent p v u → pointLabel u ≤ pointLabel v) → charge v = true) ∧
    charge s.1 ≠ charge s.2

/-- The source of the i-th reverse-path swap is the state after forward swap i. -/
noncomputable def CoulterDo422.flipNumber {k r : ℕ} (τ : Fin r → Transposition k) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin r =>
    haveOppositeCharges (afterPrefix τ (i.val + 1)) (τ i)).card

def CoulterDo422.hiveNumber {k r : ℕ} (τ : Fin r → Transposition k) : ℕ :=
  (Finset.univ.image fun i : Fin r => (τ i).2).card

def CoulterDo422.profileSize {n : ℕ} (μ : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, μ i

/-- Proposition 4.18, with G = 2g. -/
noncomputable def CoulterDo422.hurwitzPolynomial {n : ℕ} (G : ℕ) (b : ℝ)
    (μ : Fin n → ℕ) (m : Matching (profileSize μ)) : Polynomial ℝ := by
  classical
  let r := profileSize μ + G + n - 2
  exact Polynomial.C ((∏ i : Fin n, (μ i : ℝ))⁻¹) *
    ((Finset.univ : Finset (Fin r → Transposition (profileSize μ))).filter
      (isConnectedMonotone m)).sum
      (fun τ => Polynomial.monomial (hiveNumber τ) (b ^ flipNumber τ))

def CoulterDo422.incrementPart {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) (j : Fin n) : ℕ :=
  μ j + (if j = i then 1 else 0)

/-- Factoring over real linear factors records all roots with multiplicity. -/
noncomputable def CoulterDo422.realFactorization {d : ℕ} (c : ℝ)
    (roots : Fin d → ℝ) : Polynomial ℝ :=
  Polynomial.C c * ∏ j : Fin d, (Polynomial.X - Polynomial.C (roots j))

/-- Weak interlacing, including the case `P = Polynomial.C c` and `Q.natDegree = 1`. -/
def CoulterDo422.interlaces (P Q : Polynomial ℝ) : Prop :=
  ((∃ c : ℝ, P = Polynomial.C c) ∧ Q.natDegree = 1) ∨
    ∃ (d : ℕ) (a : Fin d → ℝ) (b : Fin (d + 1) → ℝ) (c e : ℝ),
      0 < d ∧ c ≠ 0 ∧ e ≠ 0 ∧ Monotone a ∧ Monotone b ∧
      P = realFactorization c a ∧ Q = realFactorization e b ∧
      ∀ j : Fin d, b j.castSucc ≤ a j ∧ a j ≤ b j.succ

/-- Coulter–Do Conjecture 4.22 in arXiv:2506.04002v1. -/
def wishpool_target_prop : Prop :=
  ∀ (G n : ℕ), 0 < n →
    ∀ (μ : Fin n → ℕ), (∀ j, 0 < μ j) →
    ∀ (b : ℝ), b ≠ 0 → b ≠ -1 →
    ∀ (i : Fin n) (m : Matching (profileSize μ))
      (m' : Matching (profileSize (incrementPart μ i))),
      hasCosetType m μ → hasCosetType m' (incrementPart μ i) →
      interlaces (hurwitzPolynomial G b μ m) (hurwitzPolynomial G b (incrementPart μ i) m')
