import LaverLowerBounds.ImprovedBound

/-!
# A further strengthening: boosted first step and longer final iteration

Two more pieces of slack in the numerical layer are used.

1. The first dynamic step from height 18 runs `stage D (depth D 18)`, and
   `depth D 18 ≥ F_Lambda(F_Lambda(3)) + 1`, not just `4`. So the first
   simulated value is `N = F_(Lambda+L)(3)` with `L = F_Lambda(F_Lambda(3)) + 1`.
2. The final upgrade iterates the dynamic stage at least
   `2^(F_Lambda(N)+1) + 1` times, so `F_Lambda(N) + 1` iterations of
   `F_(Lambda+omega)` starting from `N` are available.

Result (q(5) = m, original numerical BM4, all values finite evaluations):

  m > 2^(F_Lambda(Y)+1),   Y = F_(Lambda+omega)^(F_Lambda(N)+1)(N),
  N = F_(Lambda + F_Lambda(F_Lambda(3)) + 1)(3).

In particular `m > F_(Lambda+omega+1)(N)`.
The finite Laver-table input is again exactly `finite_feedback_stops`.
-/

set_option autoImplicit false

namespace LaverLowerBounds

/-- `F_(Lambda + g(g x) + 1)(x)`: what one dynamic step really simulates. -/
def boost (g : Nat → Nat) (x : Nat) : Nat := level g (g (g x) + 1) x

theorem depth_ge_strong {D g : Nat → Nat} (hg : Grows g)
    (hD : CountingEstimate D g) {x h : Nat} (hx : 2 ≤ x) (hh : buffer x ≤ h) :
    g (g x) + 1 ≤ depth D h := by
  have hT := base_simulates hg hD x h hx hh
  have hx₁ := hg x hx
  have hb := hD (g x) (base D h) (by omega) hT
  have hn : D (base D h) ≠ 0 := by
    have hpos : 0 < 2 ^ (g (g x) + 1) := Nat.two_pow_pos _
    omega
  exact (Nat.le_log2 hn).mpr hb

theorem dynamic_simulates_boost {D g : Nat → Nat} (hg : Grows g)
    (hD : CountingEstimate D g) : Simulates (dynamic D) (boost g) := by
  intro x h hx hh
  have hn := depth_ge_strong hg hD hx hh
  have hl := level_mono g hg x hx hn
  exact Nat.le_trans (buffer_mono hl) (stage_simulates hg hD (depth D h) x h hx hh)

/-- Boosted first step at 3, ordinary `F_(Lambda+omega)` afterwards. -/
def hybrid (g : Nat → Nat) (x : Nat) : Nat := if x = 3 then boost g 3 else diagonal g x

theorem boost_ge_diagonal_three (g : Nat → Nat) (hg : Grows g) :
    diagonal g 3 ≤ boost g 3 := by
  have h3 := hg 3 (by decide)
  exact level_mono g hg 3 (by decide) (show 4 ≤ g (g 3) + 1 by
    have := hg (g 3) (by omega); omega)

theorem hybrid_grows (g : Nat → Nat) (hg : Grows g) : Grows (hybrid g) := by
  intro x hx
  unfold hybrid
  split
  · subst x
    have h1 := diagonal_grows g hg 3 (by decide)
    have h2 := boost_ge_diagonal_three g hg
    omega
  · exact diagonal_grows g hg x hx

theorem dynamic_simulates_hybrid {D g : Nat → Nat} (hg : Grows g)
    (hD : CountingEstimate D g) : Simulates (dynamic D) (hybrid g) := by
  intro x h hx hh
  unfold hybrid
  split
  · subst x; exact dynamic_simulates_boost hg hD 3 h hx hh
  · exact dynamic_simulates hg hD x h hx hh

theorem iter_hybrid_eq (g : Nat → Nat) (hg : Grows g) (n x : Nat) (hx : 3 < x) :
    iter (hybrid g) n x = iter (diagonal g) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hge := iter_ge (diagonal g) (diagonal_grows g hg) n x (by omega)
      simp only [iter_succ, ih]
      unfold hybrid
      rw [if_neg (by omega)]

/-- Buffer of the final value is below the actual final height. -/
theorem finalHeight_simulates_strong {D g : Nat → Nat} (hg : Grows g)
    (hD : CountingEstimate D g) :
    buffer (iter (diagonal g) (g (boost g 3) + 1) (boost g 3)) ≤ finalHeight D 18 := by
  let N := boost g 3
  have hN : 3 < N := by
    have h1 := diagonal_grows g hg 3 (by decide)
    have h2 := boost_ge_diagonal_three g hg
    omega
  have hsim : buffer N ≤ dynamic D 18 := dynamic_simulates_boost hg hD 3 18 (by decide) (by decide)
  have hcount := hD N (dynamic D 18) (by omega) hsim
  have hpow : g N + 1 < 2 ^ (g N + 1) := Nat.lt_two_pow_self
  have hiters : g N + 2 ≤ D (dynamic D 18) + 1 := by omega
  have h := iter_simulates_of_le (hybrid_grows g hg) (dynamic_simulates_hybrid hg hD)
    hiters (x := 3) (h := 18) (by decide) (by decide)
  rw [iter_succ_inner] at h
  have he : hybrid g 3 = N := by simp [hybrid, N]
  rw [he, iter_hybrid_eq g hg _ _ hN] at h
  exact h

end LaverLowerBounds

namespace LaverLowerBounds.ParentBMS

/-- The first step of a chain. -/
theorem relIter_first {R : Nat → Nat → Prop} {k x z : Nat} (h : RelIter R (k + 1) x z) :
    ∃ y, R x y ∧ RelIter R k y z := by
  induction k generalizing z with
  | zero =>
      cases h with
      | step h0 hlast => cases h0; exact ⟨z, hlast, .zero z⟩
  | succ k ih =>
      cases h with
      | step hprev hlast =>
          obtain ⟨y, hy, hrest⟩ := ih hprev
          exact ⟨y, hy, .step hrest hlast⟩

/-- A higher finite level at the same input contains every lower level as its
first step, hence gives a value at least as large. -/
theorem finiteLevelEval_lower (x : Nat) :
    ∀ b z, FiniteLevelEval b x z → ∀ a, a ≤ b → ∃ y, FiniteLevelEval a x y ∧ y ≤ z := by
  intro b
  induction b with
  | zero =>
      intro z hz a ha
      have : a = 0 := by omega
      subst a; exact ⟨z, hz, Nat.le_refl _⟩
  | succ b ih =>
      intro z hz a ha
      by_cases hab : a = b + 1
      · subst a; exact ⟨z, hz, Nat.le_refl _⟩
      · change RelIter (FiniteLevelEval b) (x + 1) x z at hz
        obtain ⟨w, hw, hrest⟩ := relIter_first hz
        have hwz := relIter_growth (finiteLevelEval_growth b) hrest
        obtain ⟨y, hy, hyw⟩ := ih w hw a (by omega)
        exact ⟨y, hy, by omega⟩

/-- Every prefix of an increasing chain ends no higher than the chain. -/
theorem relIter_prefix_le {R : Nat → Nat → Prop} (hR : ∀ a b, R a b → a < b)
    {n x z : Nat} (hz : RelIter R n x z) :
    ∀ k, k ≤ n → ∃ y, RelIter R k x y ∧ y ≤ z := by
  induction hz with
  | zero x =>
      intro k hk
      have : k = 0 := by omega
      subst k; exact ⟨x, .zero x, Nat.le_refl _⟩
  | @step n x w z hw hlast ih =>
      intro k hk
      by_cases hkn : k ≤ n
      · obtain ⟨y, hy, hyw⟩ := ih k hkn
        have := hR _ _ hlast
        exact ⟨y, hy, by omega⟩
      · have : k = n + 1 := by omega
        subst k; exact ⟨z, .step hw hlast, Nat.le_refl _⟩

end LaverLowerBounds.ParentBMS

namespace LaverLowerBounds.FiniteTable

open ParentBMS in
/-- Parent-array form. With `a = F_Lambda(3)`, `b = F_Lambda(a)`,
`N = F_(Lambda+b+1)(3)`, `c = F_Lambda(N)`, `Y = F_(Lambda+omega)^(c+1)(N)`,
`w = F_Lambda(Y)`, all realized: `2^(w+1) < m`. -/
theorem threshold_strong_fgh_bound (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) :
    ∃ a b N c Y w, LambdaEval 3 a ∧ LambdaEval a b ∧ FiniteLevelEval (b + 1) 3 N ∧
      LambdaEval N c ∧ RelIter OmegaEval (c + 1) N Y ∧ LambdaEval Y w ∧
      2 ^ (w + 1) < m := by
  let g := diagonalFast
  let D := tripleCount
  have hg : Grows g := diagonalFast_grows
  have hD : CountingEstimate D g := triple_countingEstimate
  let N := boost g 3
  let Y := iter (diagonal g) (g N + 1) N
  have hd := diagonal_grows g hg
  have h3 := hg 3 (by decide)
  have hg3 := hg (g 3) (by omega)
  have hN3 : 3 < N := by
    have h1 := hd 3 (by decide)
    have h2 := boost_ge_diagonal_three g hg
    omega
  have hNY : N < Y := iter_gt (diagonal g) hd (g N + 1) N (by omega) (by omega)
  have hbuf : buffer Y ≤ finalHeight D 18 := finalHeight_simulates_strong hg hD
  obtain ⟨n, hn, hnm⟩ := finite_feedback_stops family m hm
  have hbase : ∀ a, 2 ≤ a → a ≤ Y → LambdaEval a (g a) := by
    intro a ha hay
    exact (triple_diagonal_bound (by omega) (Nat.le_trans (buffer_mono hay) hbuf) hn).1
  -- g (g 3) ≤ level g 1 3 ≤ N
  have hgg : g (g 3) ≤ N := by
    have hi : iter g 2 3 ≤ iter g 4 3 := iter_steps_mono g hg 3 (by decide) (by decide)
    have hl : level g 1 3 ≤ level g (g (g 3) + 1) 3 :=
      level_mono g hg 3 (by decide) (by omega)
    simp only [iter_succ, iter_zero] at hi
    change iter g 4 3 ≤ N at hl
    simp only [iter_succ, iter_zero] at hl
    omega
  have hgN := hg N (by omega)
  have hNeval : FiniteLevelEval (g (g 3) + 1) 3 N :=
    finiteLevel_realized hg hbase _ 3 (by decide) (by change N ≤ Y; omega)
  have hYeval : RelIter OmegaEval (g N + 1) N Y :=
    relIter_realized hd (fun a ha hb => finiteLevel_realized hg hbase (a + 1) a ha hb)
      (g N + 1) N (by omega) (Nat.le_refl _)
  obtain ⟨hw, hwn⟩ := triple_diagonal_bound (by omega) hbuf hn
  exact ⟨g 3, g (g 3), N, g N, Y, g Y,
    hbase 3 (by decide) (by omega), hbase (g 3) (by omega) (by omega), hNeval,
    hbase N (by omega) (by omega), hYeval, hw, Nat.lt_of_le_of_lt hwn hnm⟩

end LaverLowerBounds.FiniteTable

namespace LaverLowerBounds.NumericBMS

theorem relIter_omegaEval_iff (k x y : Nat) :
    ParentBMS.RelIter OmegaEval k x y ↔ ParentBMS.RelIter ParentBMS.OmegaEval k x y :=
  relIter_congr (fun a b => omegaEval_iff a b) k x y

end LaverLowerBounds.NumericBMS

namespace LaverLowerBounds.FiniteTable

/-- **Strongest form, original numerical BM4.** If the first row of `A_m` has
period at least 32, then, with every value an actual finite evaluation,
`a = F_Lambda(3)`, `b = F_Lambda(a)`, `N = F_(Lambda+b+1)(3)`,
`c = F_Lambda(N)`, `Y = F_(Lambda+omega)^(c+1)(N)`, `w = F_Lambda(Y)`,
we have `2^(w+1) < m`. -/
theorem threshold_strong_original_bms_bound (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) :
    ∃ a b N c Y w, NumericBMS.LambdaEval 3 a ∧ NumericBMS.LambdaEval a b ∧
      NumericBMS.FiniteLevelEval (b + 1) 3 N ∧ NumericBMS.LambdaEval N c ∧
      ParentBMS.RelIter NumericBMS.OmegaEval (c + 1) N Y ∧
      NumericBMS.LambdaEval Y w ∧ 2 ^ (w + 1) < m := by
  obtain ⟨a, b, N, c, Y, w, ha, hb, hN, hc, hY, hw, hm'⟩ :=
    threshold_strong_fgh_bound family m hm
  exact ⟨a, b, N, c, Y, w, (NumericBMS.lambdaEval_iff _ _).mpr ha,
    (NumericBMS.lambdaEval_iff _ _).mpr hb, (NumericBMS.finiteLevelEval_iff _ _ _).mpr hN,
    (NumericBMS.lambdaEval_iff _ _).mpr hc, (NumericBMS.relIter_omegaEval_iff _ _ _).mpr hY,
    (NumericBMS.lambdaEval_iff _ _).mpr hw, hm'⟩

/-- **Headline.** If `q(5) = m`, then
`m > F_(Lambda+omega+1)(N)` with `N = F_(Lambda + F_Lambda(F_Lambda(3)) + 1)(3)`,
for the original numerical BM4 rule; all values are finite evaluations. -/
theorem q5_strong_original_bms_bound (family : BinaryFamily) (m : Nat)
    (hm : Q5At family m) :
    ∃ a b N y, NumericBMS.LambdaEval 3 a ∧ NumericBMS.LambdaEval a b ∧
      NumericBMS.FiniteLevelEval (b + 1) 3 N ∧ NumericBMS.OmegaSuccessorEval N y ∧
      y < m := by
  obtain ⟨a, b, N, c, Y, w, ha, hb, hN, hc, hY, hw, hm'⟩ :=
    threshold_strong_original_bms_bound family m hm.1
  have hY' := (NumericBMS.relIter_omegaEval_iff _ _ _).mp hY
  have hc' := (NumericBMS.lambdaEval_iff _ _).mp hc
  have hNc : N < c := ParentBMS.finiteLevelEval_growth 0 N c hc'
  obtain ⟨y, hy, hyY⟩ := ParentBMS.relIter_prefix_le (fun _ _ h => ParentBMS.omegaEval_growth h) hY' (N + 1) (by omega)
  have hpw : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
  have hYw := ParentBMS.finiteLevelEval_growth 0 Y w ((NumericBMS.lambdaEval_iff _ _).mp hw)
  exact ⟨a, b, N, y, ha, hb, hN, (NumericBMS.omegaSuccessorEval_iff N y).mpr hy, by omega⟩

/-- The new inner argument dominates the previous one, `F_(Lambda+omega)(3)`. -/
theorem previous_inner_le_strong_inner {N₀ a b N : Nat}
    (hN₀ : NumericBMS.OmegaEval 3 N₀) (ha : NumericBMS.LambdaEval 3 a)
    (hb : NumericBMS.LambdaEval a b) (hN : NumericBMS.FiniteLevelEval (b + 1) 3 N) :
    N₀ ≤ N := by
  have ha' := ParentBMS.finiteLevelEval_growth 0 3 a ((NumericBMS.lambdaEval_iff _ _).mp ha)
  have hb' := ParentBMS.finiteLevelEval_growth 0 a b ((NumericBMS.lambdaEval_iff _ _).mp hb)
  obtain ⟨y, hy, hyN⟩ := ParentBMS.finiteLevelEval_lower 3 (b + 1) N
    ((NumericBMS.finiteLevelEval_iff _ _ _).mp hN) 4 (by omega)
  have he := ParentBMS.finiteLevelEval_unique 4 3 y N₀ hy ((NumericBMS.omegaEval_iff 3 N₀).mp hN₀)
  omega

#print axioms threshold_strong_original_bms_bound
#print axioms q5_strong_original_bms_bound
#print axioms previous_inner_le_strong_inner

end LaverLowerBounds.FiniteTable
