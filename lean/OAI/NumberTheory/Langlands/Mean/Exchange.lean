module

public import OAI.NumberTheory.Langlands.MeanBasic
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.Mean.Local
import OAI.NumberTheory.Langlands.Mean.Saturation

/-!
# Exchanging tight mean with double limit

Consider kernels `f n i w z` for:
* n tending to infinity
* i in a countably incomplete ultrafilter
* internal samples w, with a mean depending on i
* external parameter z with a tight mean.

Assume that on every deterministic selection of samples and of parameters
in a small neighborhood, changing the parameter has vanishing effect in the
double limit. Then (given uniform bounds) we can transfer positivity of
the external mean of the kernels to the external mean of their averaged
double limit, despite possible lack of commutation of the two means.
-/

public section

namespace OAI.NumberTheory.Langlands.Mean

open Filter Set Topology

variable {Ω I : Type} {W : I → Type} [TopologicalSpace Ω]
  {μ : Mean Ω} {u : UFrame I} [u.CI] {m : ∀ i, Mean (W i)}
  {f : ℕ → ∀ i, W i → Ω → ℝ}
  {d : Ω → ℝ} {g : ℕ → Ω → ℝ}
  (tight : μ.Tight)
  (loc : ∀ z, ∃ T ∈ 𝓝 z, (∀ y ∈ T, d y = d z) ∧
    ∀ (w : ∀ i, W i) (y : I → Ω), (∀ i, y i ∈ T) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ᶠ i in u.f, |f n i (w i) (y i) - f n i (w i) z| < ε)
  (pos : ∀ n, ∀ᶠ i in u.f, ∀ w, 0 ≤ μ (f n i w))
  (inner : ∀ n z, Tendsto (fun i => m i (fun w => f n i w z)) u.f (𝓝 (g n z)))
  (outer : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (d z)))
  {C : ℝ} (db : ∀ z, |d z| ≤ C)

include tight loc pos inner outer db

private lemma exchange_aux (bd : ∀ n i w z, |f n i w z| ≤ C) :
    0 ≤ μ d := by
  classical
  let X := Σ i, W i × Ω
  let k (i : I) := (m i).bind (fun w => μ.map (Prod.mk w))
  let ν : Mean X := lim u.ultra (fun i => (k i).map (fun x => (⟨i,x⟩ : X)))
  let p (x : X) := x.2.2
  have proj : ν.map p = μ := by
    refine Mean.ext fun a => ?_
    change ultra u.ultra (fun i => m i (fun _ => μ a)) = μ a
    simp
  let v n (x : X) := f n x.1 x.2.1 (p x) - d (p x)
  have bv n x : |v n x| ≤ C + C :=
    (abs_sub ..).trans (add_le_add (bd ..) (db _))
  suffices L : Tendsto (fun n => ν (v n)) atTop (𝓝 0) by
    rw [← neg_nonpos]
    apply ge_of_tendsto' L
    intro n
    refine ge_of_tendsto (tendsto_lim _ _ (.of_abs_le (bv n))) ?_
    filter_upwards [pos n] with i hi
    change -μ d ≤ m i (fun w => μ (fun z => f n i w z - d z))
    simp only [Mean.sub, Mean.const]
    rw [le_sub_iff_add_le, neg_add_cancel]
    exact (m i).nonneg (.of_abs_le fun w => μ.abs_le (bd n i w)) hi
  apply tendsto_of_local (p := p) (by rwa [proj]) bv
  intro z
  obtain ⟨T,hT,flat,near⟩ := loc z
  refine ⟨T,hT,fun S hS => ?_⟩
  let E := p ⁻¹' S
  let gap n := E.indicator (fun x => f n x.1 x.2.1 (p x) - f n x.1 x.2.1 z)
  let refv n := E.indicator (fun x => f n x.1 x.2.1 z - d z)
  have nn : 0 ≤ C := (abs_nonneg _).trans (db z)
  have L : Tendsto (fun n => ν (gap n)) atTop (𝓝 0) := by
    apply tendsto_saturated u k (fun i x => (⟨i,x⟩ : X)) (C := C+C)
    · intro n x
      by_cases hx : x ∈ E
      · rw [show gap n x = _ from indicator_of_mem hx _]
        exact (abs_sub ..).trans (add_le_add (bd ..) (bd ..))
      · simp [gap,hx,add_nonneg nn nn]
    · intro x ε hε
      let y i := if (x i).2 ∈ S then (x i).2 else z
      have hy i : y i ∈ T := by
        unfold y
        split
        · exact hS (by assumption)
        · exact mem_of_mem_nhds hT
      filter_upwards [near (fun i => (x i).1) y hy ε hε] with n hn
      filter_upwards [hn] with i hi
      by_cases e : (x i).2 ∈ S
      · simpa [gap,E,p,e,y] using hi
      · simpa [gap,E,p,e] using hε
  have ref_eq n : ν (refv n) = (g n z - d z) * μ.mass S := by
    have hb : HasBound (refv n) :=
      ((HasBound.of_abs_le (fun x : X => bd n x.1 x.2.1 z)).sub (.const _)).indicator _
    apply tendsto_nhds_unique (tendsto_lim _ _ hb)
    refine (((inner n z).sub_const _).mul_const _).congr (fun i => ?_)
    change (_ - _) * _ = m i (fun w => μ (fun y => refv n ⟨i,w,y⟩))
    rw [← (m i).const (d z), ← Mean.sub, ← Mean.mul_const]
    refine (m i).congr (fun w => ?_)
    rw [← indicator_const]
    refine μ.congr (fun y => ?_)
    by_cases e : y ∈ S <;> simp [refv,E,p,e]
  have H := L.add (((outer z).sub_const (d z)).mul_const (μ.mass S))
  rw [sub_self, zero_mul, zero_add] at H
  apply H.congr
  intro n
  rw [← ref_eq, ← Mean.add]
  refine ν.congr (fun x => ?_)
  by_cases hx : x ∈ E
  · simp [gap,refv,v,show x ∈ p ⁻¹' S from hx,hx,flat (p x) (hS hx)]
  · simp [gap,refv,hx,show x ∉ p ⁻¹' S from hx]

omit db in
theorem exchange (bd : ∀ n, ∀ᶠ i in u.f, ∀ w z, |f n i w z| ≤ C) :
    HasBound d ∧ 0 ≤ μ d := by
  have db z : |d z| ≤ C := by
    apply le_of_tendsto' (outer z).abs (fun n => ?_)
    apply le_of_tendsto (inner n z).abs
    filter_upwards [bd n] with i hi
    exact (m i).abs_le (fun w => hi w z)
  classical
  let f' n i := if ∀ w z, |f n i w z| ≤ C then f n i else 0
  have eqn n : ∀ᶠ i in u.f, f' n i = f n i := (bd n).mono fun _ hi => ite_eq_left hi
  refine ⟨.of_abs_le db, exchange_aux (u := u) (m := m) (f := f') tight ?_ ?_ ?_ outer db ?_⟩
  · intro z
    obtain ⟨T,hT,flat,near⟩ := loc z
    refine ⟨T,hT,flat,fun w y hy ε hε => ?_⟩
    filter_upwards [near w y hy ε hε] with n hn
    filter_upwards [hn, eqn n] with i hi e
    rwa [e]
  · intro n
    filter_upwards [pos n, eqn n] with i hi e
    rwa [e]
  · intro n z
    apply (inner n z).congr'
    filter_upwards [eqn n] with i e
    simp only [e]
  · intro n i w z
    unfold f'
    split
    · rename_i h; exact h w z
    · simpa using (abs_nonneg _).trans (db z)

end OAI.NumberTheory.Langlands.Mean
