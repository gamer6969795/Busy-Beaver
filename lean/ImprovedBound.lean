import LaverLowerBounds.OriginalBMSBound

/-!
# A stronger period-32 bound from the same finite-table construction

`FiniteFGHBound.lean` uses the final upgrade `finalHeight D 18` only through
`x + 1 = 4` iterations of the dynamic stage. The upgrade actually performs
`D (dynamic D 18) + 1` iterations, and the counting estimate makes this number
at least `2 ^ (F_Lambda(N) + 1)`, where `N = F_(Lambda+omega)(3)` is the value
already simulated by the first dynamic step. Using `N + 2` of those iterations
gives

  q(5) > F_(Lambda+omega+1)(F_(Lambda+omega)(3)),

and the final count even exceeds `2 ^ (F_Lambda(that value) + 1)`.

No Laver-table argument is changed: the finite input is exactly
`finite_feedback_stops`, as in the original theorem. All FGH calls are again
actual finite evaluations (for the original numerical BM4 rule), not values of
a totalized function.
-/

set_option autoImplicit false

namespace LaverLowerBounds

theorem iter_succ_inner (f : Nat → Nat) (n x : Nat) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter_succ] at ih ⊢; rw [ih]

/-- `iter d (N+2) 3 = F_(Lambda+omega+1)(N)` when `N = d 3`. -/
theorem iter_diagonal_eq_omegaSuccessor (g : Nat → Nat) :
    iter (diagonal g) (diagonal g 3 + 2) 3 = omegaSuccessor g (diagonal g 3) := by
  unfold omegaSuccessor
  rw [iter_succ_inner]

/-- The extra iterations of the last upgrade simulate
`F_(Lambda+omega+1)` at input `F_(Lambda+omega)(3)`. -/
theorem finalHeight_simulates_nested {D g : Nat → Nat} (hg : Grows g)
    (hD : CountingEstimate D g) :
    buffer (omegaSuccessor g (diagonal g 3)) ≤ finalHeight D 18 := by
  have hd := diagonal_grows g hg
  have hdyn := dynamic_simulates hg hD
  let N := diagonal g 3
  have hN : 3 < N := hd 3 (by decide)
  have hsim : buffer N ≤ dynamic D 18 := hdyn 3 18 (by decide) (by decide)
  -- the number of iterations performed by the final upgrade is large enough
  have hcount := hD N (dynamic D 18) (by omega) hsim
  have hgN := hg N (by omega)
  have hpow : g N + 1 < 2 ^ (g N + 1) := Nat.lt_two_pow_self
  have hiters : N + 2 ≤ D (dynamic D 18) + 1 := by omega
  have h := iter_simulates_of_le hd hdyn hiters (x := 3) (h := 18) (by decide) (by decide)
  rw [iter_diagonal_eq_omegaSuccessor] at h
  exact h

end LaverLowerBounds

namespace LaverLowerBounds.ParentBMS

theorem relIter_growth {R : Nat → Nat → Prop} (hR : ∀ a b, R a b → a < b)
    {n x y : Nat} (h : RelIter R n x y) : x + n ≤ y := by
  induction h with
  | zero x => omega
  | step _ hlast ih => have := hR _ _ hlast; omega

theorem finiteLevelEval_growth (n : Nat) : ∀ x y, FiniteLevelEval n x y → x < y := by
  induction n with
  | zero => intro x y h; exact FastEval.growth h
  | succ n ih => intro x y h; have := relIter_growth ih h; omega

theorem omegaEval_growth {x y : Nat} (h : OmegaEval x y) : x < y :=
  finiteLevelEval_growth (x + 1) x y h

theorem relIter_cons {R : Nat → Nat → Prop} {n x a y : Nat}
    (hx : R x a) (h : RelIter R n a y) : RelIter R (n + 1) x y := by
  induction h with
  | zero a => exact .step (.zero x) hx
  | step _ hlast ih => exact .step (ih hx) hlast

/-- Along a deterministic strictly increasing relation, longer chains from the
same start end strictly higher. -/
theorem relIter_lt_of_lt {R : Nat → Nat → Prop} (hR : ∀ a b, R a b → a < b)
    (hu : ∀ a b c, R a b → R a c → b = c) {k x z : Nat} (hz : RelIter R k x z) :
    ∀ n y, n < k → RelIter R n x y → y < z := by
  induction hz with
  | zero x => intro n y hn _; omega
  | @step k x w z hw hlast ih =>
      intro n y hn hy
      have hwz := hR _ _ hlast
      by_cases hk : n < k
      · have := ih n y hk hy; omega
      · have he : n = k := by omega
        subst he
        have := RelIter.unique hu hy hw
        omega

theorem relIter_nested_lt {y₀ N y : Nat} (h₀ : OmegaSuccessorEval 3 y₀)
    (h₁ : OmegaEval 3 N) (h₂ : OmegaSuccessorEval N y) : y₀ < y := by
  have hN := omegaEval_growth h₁
  have hchain : RelIter OmegaEval (N + 2) 3 y := relIter_cons h₁ h₂
  exact relIter_lt_of_lt (fun a b h => omegaEval_growth h)
    (fun a b c => finiteLevelEval_unique (a + 1) a b c) hchain 4 y₀ (by omega) h₀

end LaverLowerBounds.ParentBMS

namespace LaverLowerBounds.FiniteTable

/-- Parent-array form of the improved bound. `N = F_(Lambda+omega)(3)`,
`y = F_(Lambda+omega+1)(N)`, `z = F_Lambda(y)`, all as actual finite
evaluations, and `2^(z+1) < m`. -/
theorem threshold_nested_fgh_bound (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) :
    ∃ N y z, ParentBMS.OmegaEval 3 N ∧ ParentBMS.OmegaSuccessorEval N y ∧
      ParentBMS.LambdaEval y z ∧ y < z ∧ 2 ^ (z + 1) < m := by
  let g := ParentBMS.diagonalFast
  let D := ParentBMS.tripleCount
  have hg : Grows g := ParentBMS.diagonalFast_grows
  have hD : CountingEstimate D g := ParentBMS.triple_countingEstimate
  let N := diagonal g 3
  let y := omegaSuccessor g N
  have hN : 3 < N := diagonal_grows g hg 3 (by decide)
  have hy : N < y := omegaSuccessor_grows g hg N (by omega)
  have hbuf : buffer y ≤ finalHeight D 18 := finalHeight_simulates_nested hg hD
  obtain ⟨n, hn, hnm⟩ := finite_feedback_stops family m hm
  have hbase : ∀ a, 2 ≤ a → a ≤ y → ParentBMS.LambdaEval a (g a) := by
    intro a ha hay
    exact (ParentBMS.triple_diagonal_bound (by omega)
      (Nat.le_trans (buffer_mono hay) hbuf) hn).1
  have hNeval : ParentBMS.OmegaEval 3 N :=
    ParentBMS.finiteLevel_realized hg hbase 4 3 (by decide) (by
      change diagonal g 3 ≤ y; omega)
  have hyeval : ParentBMS.OmegaSuccessorEval N y :=
    ParentBMS.omegaSuccessor_realized hg hbase (by omega) (Nat.le_refl _)
  obtain ⟨hz, hzn⟩ := ParentBMS.triple_diagonal_bound (by omega) hbuf hn
  exact ⟨N, y, g y, hNeval, hyeval, hz, hg y (by omega), Nat.lt_of_le_of_lt hzn hnm⟩

end LaverLowerBounds.FiniteTable

namespace LaverLowerBounds.NumericBMS

theorem omegaEval_iff (x y : Nat) : OmegaEval x y ↔ ParentBMS.OmegaEval x y :=
  finiteLevelEval_iff (x + 1) x y

theorem omegaEval_unique {x y z : Nat} (hy : OmegaEval x y) (hz : OmegaEval x z) : y = z :=
  ParentBMS.finiteLevelEval_unique (x + 1) x y z
    ((omegaEval_iff x y).mp hy) ((omegaEval_iff x z).mp hz)

theorem lambdaEval_unique {x y z : Nat} (hy : LambdaEval x y) (hz : LambdaEval x z) : y = z :=
  ParentBMS.finiteLevelEval_unique 0 x y z
    ((lambdaEval_iff x y).mp hy) ((lambdaEval_iff x z).mp hz)

end LaverLowerBounds.NumericBMS

namespace LaverLowerBounds.FiniteTable

/-- Original numerical BM4 form: if the first row of `A_m` has period at least
32, then with `N = F_(Lambda+omega)(3)`, `y = F_(Lambda+omega+1)(N)` and
`z = F_Lambda(y)` (all finite evaluations), `2^(z+1) < m`; in particular
`y < m`. -/
theorem threshold_nested_original_bms_bound (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) :
    ∃ N y z, NumericBMS.OmegaEval 3 N ∧ NumericBMS.OmegaSuccessorEval N y ∧
      NumericBMS.LambdaEval y z ∧ y < z ∧ 2 ^ (z + 1) < m := by
  obtain ⟨N, y, z, hN, hy, hz, hyz, hzm⟩ := threshold_nested_fgh_bound family m hm
  exact ⟨N, y, z, (NumericBMS.omegaEval_iff 3 N).mpr hN,
    (NumericBMS.omegaSuccessorEval_iff N y).mpr hy,
    (NumericBMS.lambdaEval_iff y z).mpr hz, hyz, hzm⟩

/-- **Improved q(5) bound.** If `q(5) = m`, then
`m > F_(Lambda+omega+1)(F_(Lambda+omega)(3))` for the original numerical BM4
rule, and both FGH values exist as finite evaluations. -/
theorem q5_nested_original_bms_bound (family : BinaryFamily) (m : Nat)
    (hm : Q5At family m) :
    ∃ N y, NumericBMS.OmegaEval 3 N ∧ NumericBMS.OmegaSuccessorEval N y ∧ y < m := by
  obtain ⟨N, y, z, hN, hy, _, hyz, hzm⟩ := threshold_nested_original_bms_bound family m hm.1
  have hp : z + 1 < 2 ^ (z + 1) := Nat.lt_two_pow_self
  exact ⟨N, y, hN, hy, by omega⟩

/-- Evaluation-independent form: any finite evaluations of
`F_(Lambda+omega)(3)` and `F_(Lambda+omega+1)` at that value lie below q(5). -/
theorem q5_above_nested_original_bms_value (family : BinaryFamily) (m : Nat)
    (hm : Q5At family m) {N y : Nat} (hN : NumericBMS.OmegaEval 3 N)
    (hy : NumericBMS.OmegaSuccessorEval N y) : y < m := by
  obtain ⟨N', y', hN', hy', hlt⟩ := q5_nested_original_bms_bound family m hm
  have hNN := NumericBMS.omegaEval_unique hN hN'
  subst hNN
  have := NumericBMS.omegaSuccessorEval_unique hy hy'
  omega

/-- The improvement strictly contains the original statement: the old value
`F_(Lambda+omega+1)(3)` is below the new one. -/
theorem original_value_lt_nested_value {y₀ N y : Nat}
    (hy₀ : NumericBMS.OmegaSuccessorEval 3 y₀) (hN : NumericBMS.OmegaEval 3 N)
    (hy : NumericBMS.OmegaSuccessorEval N y) : y₀ < y := by
  have h₀ := (NumericBMS.omegaSuccessorEval_iff 3 y₀).mp hy₀
  have h₁ := (NumericBMS.omegaEval_iff 3 N).mp hN
  have h₂ := (NumericBMS.omegaSuccessorEval_iff N y).mp hy
  -- Both chains start with the same first step 3 ↦ N; the new one then
  -- iterates N+1 ≥ 4 more times, while the old one iterates 3 more times.
  exact ParentBMS.relIter_nested_lt h₀ h₁ h₂

#print axioms threshold_nested_original_bms_bound
#print axioms q5_nested_original_bms_bound
#print axioms q5_above_nested_original_bms_value
#print axioms original_value_lt_nested_value

end LaverLowerBounds.FiniteTable
