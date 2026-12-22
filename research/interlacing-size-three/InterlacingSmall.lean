import Target

open Polynomial

namespace CoulterDo422

theorem linear_monomial_interlaces_quadratic (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    interlaces (C a * X) (C b * X + C c * X ^ 2) := by
  let r : ℝ := -b / c
  have hm : c * r = -b := by
    dsimp [r]
    field_simp
  have hQ : C b * X + C c * X ^ 2 = C c * ((X - C r) * X) := by
    calc
      _ = C c * X ^ 2 - C (c * r) * X := by rw [hm, map_neg]; ring
      _ = _ := by rw [map_mul]; ring
  by_cases hr : r ≤ 0
  · right
    refine ⟨1, ![0], ![r, 0], a, c, by omega, ha, hc, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j _
      fin_cases i
      fin_cases j
      exact le_rfl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try (exact le_rfl)
      · exact hr
      · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    · simp [realFactorization]
    · simpa [realFactorization, Fin.prod_univ_two] using hQ
    · intro j
      fin_cases j
      exact ⟨hr, le_rfl⟩
  · have hr' : 0 ≤ r := le_of_lt (lt_of_not_ge hr)
    right
    refine ⟨1, ![0], ![0, r], a, c, by omega, ha, hc, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j _
      fin_cases i
      fin_cases j
      exact le_rfl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try (exact le_rfl)
      · exact hr'
      · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    · simp [realFactorization]
    · rw [hQ]
      simp [realFactorization, Fin.prod_univ_two, mul_comm]
    · intro j
      fin_cases j
      exact ⟨le_rfl, hr'⟩

theorem quadratic_sign_brackets {a b c x : ℝ} (ha : a ≠ 0)
    (hs : a * (a * x ^ 2 + b * x + c) ≤ 0) :
    ∃ l u : ℝ, l ≤ x ∧ x ≤ u ∧
      ∀ y : ℝ, a * (y - l) * (y - u) = a * y ^ 2 + b * y + c := by
  let m : ℝ := -b / (2 * a)
  let w : ℝ := m ^ 2 - c / a
  have hm : 2 * a * m = -b := by
    dsimp [m]
    field_simp
  have hw : a * (m ^ 2 - w) = c := by
    rw [show m ^ 2 - w = c / a by simp [w]]
    field_simp
  have completeSquare (y : ℝ) : a * ((y - m) ^ 2 - w) = a * y ^ 2 + b * y + c := by
    linear_combination hw - y * hm
  have hDist : (x - m) ^ 2 ≤ w := by
    rw [← completeSquare, ← mul_assoc, ← pow_two] at hs
    have hSquare : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    by_contra! hOpposite
    exact (not_lt_of_ge hs) (mul_pos hSquare (sub_pos.mpr hOpposite))
  have hw0 : 0 ≤ w := (sq_nonneg _).trans hDist
  let radius := Real.sqrt w
  have hRadius : radius ^ 2 = w := Real.sq_sqrt hw0
  have hRadiusNonnegative : 0 ≤ radius := Real.sqrt_nonneg _
  have hAbs : |x - m| ≤ radius := by
    apply (sq_le_sq₀ (abs_nonneg _) hRadiusNonnegative).mp
    simpa only [sq_abs, hRadius] using hDist
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hAbs
  refine ⟨m - radius, m + radius, by linarith, by linarith, ?_⟩
  intro y
  rw [← completeSquare, ← hRadius]
  ring

theorem quadratic_cubic_common_zero_interlace {p q x l u : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hl : l ≤ x) (hu : x ≤ u) :
    interlaces (C p * (X - C x) * X) (C q * (X - C l) * (X - C u) * X) := by
  have pack (v w d e f : ℝ)
      (h₁ : d ≤ v) (h₂ : v ≤ e) (h₃ : e ≤ w) (h₄ : w ≤ f)
      (hP : C p * (X - C x) * X = C p * ((X - C v) * (X - C w)))
      (hQ : C q * (X - C l) * (X - C u) * X =
        C q * ((X - C d) * (X - C e) * (X - C f))) :
      interlaces (C p * (X - C x) * X) (C q * (X - C l) * (X - C u) * X) := by
    right
    refine ⟨2, ![v, w], ![d, e, f], p, q, by omega, hp, hq, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j
      exact h₂.trans h₃
    · rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j
      · exact h₁.trans h₂
      · exact h₃.trans h₄
    · simpa [realFactorization, Fin.prod_univ_two] using hP
    · simpa [realFactorization, Fin.prod_univ_three] using hQ
    · intro j
      fin_cases j
      · exact ⟨h₁, h₂⟩
      · exact ⟨h₃, h₄⟩
  by_cases hL : 0 ≤ l
  · exact pack 0 x 0 l u le_rfl hL hl hu (by simp; ring) (by simp; ring)
  by_cases hU : u ≤ 0
  · exact pack x 0 l u 0 hl hu hU le_rfl (by simp; ring) (by simp; ring)
  by_cases hX : x ≤ 0
  · exact pack x 0 l 0 u hl hX le_rfl (le_of_not_ge hU) (by simp; ring) (by simp; ring)
  · exact pack 0 x l 0 u (le_of_not_ge hL) le_rfl (le_of_not_ge hX) hu
      (by simp; ring) (by simp; ring)

theorem quadratic_cubic_coefficient_test {p₁ p₂ q₁ q₂ q₃ : ℝ}
    (hp : p₂ ≠ 0) (hq : q₃ ≠ 0)
    (hs : q₃ * (q₁ * p₂ ^ 2 - q₂ * p₁ * p₂ + q₃ * p₁ ^ 2) ≤ 0) :
    interlaces (C p₁ * X + C p₂ * X ^ 2)
      (C q₁ * X + C q₂ * X ^ 2 + C q₃ * X ^ 3) := by
  let x : ℝ := -p₁ / p₂
  have hX : p₂ * x = -p₁ := by
    dsimp [x]
    field_simp
  have hSign : q₃ * (q₃ * x ^ 2 + q₂ * x + q₁) ≤ 0 := by
    have hpSq : 0 < p₂ ^ 2 := sq_pos_of_ne_zero hp
    have scaled :
        p₂ ^ 2 * (q₃ * (q₃ * x ^ 2 + q₂ * x + q₁)) =
          q₃ * (q₁ * p₂ ^ 2 - q₂ * p₁ * p₂ + q₃ * p₁ ^ 2) := by
      dsimp [x]
      field_simp
      ring
    rw [← scaled] at hs
    by_contra! h
    exact (not_lt_of_ge hs) (mul_pos hpSq h)
  obtain ⟨l, u, hl, hu, he⟩ := quadratic_sign_brackets hq hSign
  have hP : C p₁ * X + C p₂ * X ^ 2 = C p₂ * (X - C x) * X := by
    apply Polynomial.funext
    intro y
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub]
    linear_combination y * hX
  have hQ : C q₁ * X + C q₂ * X ^ 2 + C q₃ * X ^ 3 =
      C q₃ * (X - C l) * (X - C u) * X := by
    apply Polynomial.funext
    intro y
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub]
    linear_combination -y * (he y)
  rw [hP, hQ]
  exact quadratic_cubic_common_zero_interlace hp hq hl hu

end CoulterDo422
