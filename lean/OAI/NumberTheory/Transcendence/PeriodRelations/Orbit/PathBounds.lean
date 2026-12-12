module

public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet
open Curves Curves.Kernel Set Path.Homotopic.Quotient

variable {A : Finset ℂ} {x y z : U A} {n k : ℕ} {p : πpath x y} {q : πpath y z}

def Walk (n : ℕ) (p : πpath x y) : Prop :=
  Link (fun _ => True) (fun x y => segment ℝ (x : ℂ) y ⊆ U A) n p

theorem Walk.refl : Walk 0 (.refl x) := Link.refl
theorem Walk.mono (hp : Walk n p) (hnk : n ≤ k) : Walk k p :=
  Link.mono_length hp hnk trivial (by simp [y.prop])
theorem Walk.one (h : segment ℝ (x : ℂ) y ⊆ U A) : Walk 1 (direct x y) :=
  Link.one h
theorem Walk.symm (hp : Walk n p) : Walk n p.symm :=
  Link.symm hp (fun _ _ h => by rwa [segment_symm])
theorem Walk.trans (hp : Walk n p) (hq : Walk k q) : Walk (n+k) (p.trans q) :=
  Link.trans hp hq trivial

theorem walk_of_short {R : ℝ} (hp : Short R n p) : Walk n p := by
  induction hp with
  | refl => exact .refl
  | step _ e ih => exact ih.trans (.one e.segment_subset)

theorem exists_walk (p : πpath x y) : ∃ n, Walk n p := by
  obtain ⟨_, _, n, hp⟩ := exists_short p
  exact ⟨n, walk_of_short hp⟩

private theorem segment_eventually (x : U A) {v : ℝ} (hv : (x:ℂ).im ≠ v) :
    ∀ᶠ t : ℝ in Filter.atTop, segment ℝ (x:ℂ) (⟨t,v⟩:ℂ) ⊆ U A := by
  have h (a : ℂ) (ha : a ∈ A) :
      ∀ᶠ t : ℝ in Filter.atTop, a ∉ segment ℝ (x:ℂ) (⟨t,v⟩:ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop
      ((x:ℂ).re + (a.re - (x:ℂ).re)*(v - (x:ℂ).im)/(a.im - (x:ℂ).im))]
      with t ht
    rintro ⟨u,w,-,-,eq,rfl⟩
    obtain rfl : u = 1 - w := by linarith
    have hw : w ≠ 0 := by
      rintro rfl
      simp at ha
      exact x.prop ha
    apply ht.ne
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    rw [show (1-w)*(x:ℂ).im + w*v - (x:ℂ).im = w*(v - (x:ℂ).im) by ring]
    have := sub_ne_zero.mpr hv.symm
    field_simp
    ring
  filter_upwards [(Filter.eventually_all_finset A).mpr h]
    with t ht z hz ha
  exact ht z ha hz

theorem exists_walk_two (x y : U A) : ∃ p : πpath x y, Walk 2 p := by
  obtain ⟨v,hx,hy⟩ : ∃ v, (x:ℂ).im ≠ v ∧ (y:ℂ).im ≠ v := by
    exact ⟨max (x:ℂ).im (y:ℂ).im + 1,
      (lt_add_of_le_of_pos (le_max_left ..) one_pos).ne,
      (lt_add_of_le_of_pos (le_max_right ..) one_pos).ne⟩
  obtain ⟨t,hx,hy⟩ := ((segment_eventually x hx).and (segment_eventually y hy)).exists
  let z : U A := ⟨⟨t,v⟩, hx (right_mem_segment ..)⟩
  exact ⟨_, (Walk.one (y := z) hx).trans (Walk.one hy).symm⟩

/-- Every loop is a composite of loops with ≤5 segments; a loop with ≤n segments
needs at most n generators. -/
theorem Walk.recLoop (x : U A) (P : ℕ → πpath x x → Prop)
    (base : P 0 (.refl x))
    (step : ∀ n p q, P n p → Walk 5 q → P (n+1) (p.trans q)) :
    ∀ {n : ℕ} {p : πpath x x}, Walk n p → P n p := by
  classical
  choose j hj jx using (show ∀ y : U A, ∃ p : πpath x y, Walk 2 p ∧
      ∀ h : x = y, p.cast rfl h = .refl x from by
    intro y
    by_cases h : x = y
    · subst y
      exact ⟨_, Walk.refl.mono (by decide), by simp⟩
    · obtain ⟨_,h'⟩ := exists_walk_two x y
      exact ⟨_, h', by simp [h]⟩)
  have jj : j x = .refl x := by simpa using jx x rfl
  have aux {n} {y} {p : πpath x y} (hp : Walk n p) : P n (rebase j p) := by
    induction hp with
    | refl => simpa [rebase] using base
    | step _ _ e ih =>
      rw [rebase_trans]
      apply step _ _ _ ih
      exact (hj _).trans ((Walk.one e).trans (hj _).symm)
  intro n p hp
  simpa [rebase, jj] using aux hp

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet
