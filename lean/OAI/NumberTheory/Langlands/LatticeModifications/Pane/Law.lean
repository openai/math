module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.View

/-! # Integrating the rate -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane.Law

open Filter Topology intervalIntegral MeasureTheory

variable (b : Law) {i j : ℝ}

@[simp] theorem area_zero : b.area 0 = 0 := integral_same

theorem ok_zero : b.ok 0 := ⟨le_rfl,b.pos.le⟩
theorem ok_max : b.ok b.J := ⟨b.pos.le,le_rfl⟩

theorem nonneg (hj : b.ok j) : 0 ≤ b.B j :=
  b.zero.ge.trans (b.mono b.ok_zero hj hj.1)

theorem int (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) :
    IntervalIntegrable b.B volume i j :=
  (b.cont.mono (by rw [Set.uIcc_of_le hij]; exact Set.Icc_subset_Icc hi.1 hj.2)).intervalIntegrable

theorem area_sub (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) :
    b.area j - b.area i = ∫ x in i..j, b.B x := by
  rw [sub_eq_iff_eq_add', area, area,
    integral_add_adjacent_intervals (b.int b.ok_zero hi hi.1) (b.int hi hj hij)]

theorem area_lower (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) :
    (j-i)*b.B i ≤ b.area j - b.area i := by
  rw [b.area_sub hi hj hij, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact integral_mono_on hij intervalIntegrable_const (b.int hi hj hij) fun _ hx =>
    b.mono hi (Set.Icc_subset_Icc hi.1 hj.2 hx) hx.1

theorem area_upper (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) :
    b.area j - b.area i ≤ (j-i)*b.B j := by
  rw [b.area_sub hi hj hij, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact integral_mono_on hij (b.int hi hj hij) intervalIntegrable_const fun _ hx =>
    b.mono (Set.Icc_subset_Icc hi.1 hj.2 hx) hj hx.2

theorem chain (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j)
    {d : ℝ} (hd : 0 < d) {r : ℝ → ℝ → Prop}
    (trans : ∀ x y z, r x y → r y z → r x z)
    (step : ∀ x y, b.ok x → b.ok y → x ≤ y → y-x ≤ d → r x y) :
    r i j := by
  obtain ⟨n,hn⟩ := exists_lt_nsmul hd (j-i)
  rw [nsmul_eq_mul] at hn
  induction n generalizing i with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith
  | succ n ih =>
    push_cast at hn
    rcases le_or_gt (j-i) d with h|h
    · exact step i j hi hj hij h
    have h₁ := le_add_of_nonneg_right (a:=i) hd.le
    have h₂ : i + d ≤ j := by linarith
    have h₃ : b.ok (i+d) := ⟨hi.1.trans h₁,h₂.trans hj.2⟩
    exact trans _ _ _ (step _ _ hi h₃ h₁ (by simp)) (ih h₃ h₂ (by linarith))

theorem integrated_upper (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (h : ∀ x y, b.ok x → b.ok y → x ≤ y → f y - f x ≤ t * ((y-x)*b.B y)) :
    f j - f i ≤ t * (b.area j - b.area i) := by
  have hd (d : ℝ) (hd : 0 < d) :
      f j - f i ≤ t * (b.area j - b.area i + d * (b.B j - b.B i)) := by
    refine b.chain hi hj hij hd (r := fun x y =>
      f y - f x ≤ t * (b.area y - b.area x + d * (b.B y - b.B x))) ?_ ?_
    · intro x y z h₁ h₂; linarith only [h₁,h₂]
    · intro x y hx hy hxy hd
      refine (h _ _ hx hy hxy).trans (mul_le_mul_of_nonneg_left ?_ ht)
      linarith [b.area_lower hx hy hxy, mul_le_mul_of_nonneg_right hd
        (sub_nonneg.mpr (b.mono hx hy hxy))]
  have hc : Continuous (fun d =>
      t * (b.area j - b.area i + d * (b.B j - b.B i))) := by fun_prop
  simpa using ge_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    (mem_of_superset self_mem_nhdsWithin (fun d => hd d))

theorem integrated_lower {α : Type*} {l : Filter α} (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j)
    {t : ℝ} (ht : 0 ≤ t) {f : α → ℝ → ℝ}
    (h : ∀ x y, b.ok x → b.ok y → x ≤ y → ∀ d > 0,
      ∀ᶠ a in l, t * ((y-x)*(b.B x - d)) ≤ f a y - f a x)
    (r : ℝ) (hr : r < t * (b.area j - b.area i)) :
    ∀ᶠ a in l, r < f a j - f a i := by
  let low (x y d : ℝ) :=
    t * (b.area y - b.area x - d * (b.B y - b.B x + (y-x)))
  have hc : Continuous (low i j) := by unfold low; fun_prop
  have h0 : r < low i j 0 := by simpa [low]
  have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have hdr : ∀ᶠ d in 𝓝[>] (0:ℝ), r < low i j d :=
    hc.continuousWithinAt.eventually (lt_mem_nhds h0)
  obtain ⟨d,hd,hdr⟩ := (hd.and hdr).exists
  suffices ha : ∀ᶠ a in l, low i j d ≤ f a j - f a i from ha.mono fun _ => hdr.trans_le
  refine b.chain hi hj hij hd (r := fun x y => ∀ᶠ a in l, low x y d ≤ f a y - f a x) ?_ ?_
  · intro x y z h₁ h₂; unfold low at *
    filter_upwards [h₁,h₂] with a using by intros; linarith
  · intro x y hx hy hxy hdy
    refine (h _ _ hx hy hxy d hd).mono fun _ ha => (mul_le_mul_of_nonneg_left ?_ ht).trans ha
    linarith [b.area_upper hx hy hxy, mul_le_mul_of_nonneg_right hdy
      (sub_nonneg.mpr (b.mono hx hy hxy))]

theorem approach (hj : b.ok j) (hjp : 0 < j) {r : ℝ} (hr : r < b.B j) :
    ∃ i, 0 < i ∧ i < j ∧ r < b.B i := by
  have h : ∀ᶠ i in 𝓝[<] j, 0 < i ∧ i < j :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hjp)).and self_mem_nhdsWithin
  have he : Tendsto b.B (𝓝[<] j) (𝓝 (b.B j)) :=
    (b.cont j hj).mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (h.mono fun _ hi => ⟨hi.1.le,hi.2.le.trans hj.2⟩)))
  obtain ⟨i,⟨hi,hij⟩,hi'⟩ := (h.and (he.eventually (lt_mem_nhds hr))).exists
  exact ⟨i,hi,hij,hi'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pane.Law
