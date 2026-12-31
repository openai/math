module

import Mathlib.Topology.MetricSpace.UniformConvergence
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Bound

/-!
# Relations on stamps pass to weight values
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG AG.Space Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}
    [ChowBM R.k] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {μ : (A.alcove d).Stamp}
    [R.Valid] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas A.D)

abbrev Mark (b : A.ChartBook σ) := {μ // b.Trusted μ}

lemma Chamber.stable (H : Chamber A d i j e p)
    (s : Submodule ℂ (Mark (A.alcove d) → ℂ))
    (raw : ∀ u f, (A.alcove d).shelf.Domain u f → (fun m => m.val u f) ∈ s)
    (closed : ∀ a (x : Input S i a), IsClosed {y | (fun m => wide p m.val C x y) ∈ s})
    (z) : (fun m => strike C p m.val z) ∈ s := by
  induction z using induction_inject C with
  | z => simp only [map_zero]; exact s.zero_mem
  | add _ _ h k => simp only [map_add]; exact s.add_mem h k
  | smul _ _ h => simp only [map_smul]; exact s.smul_mem _ h
  | g a x y =>
    have eq (m : Mark (A.alcove d)) := H.strike_inject C m.property x y
    simp only [eq]
    refine C.dense.induction_on y (closed a x) ?_
    obtain ⟨w,hw,-⟩ := H.supply x
    have v := H.valid _ _ hw
    refine (H.mix x x x 0 (.inl (by simp)) hw hw hw).test _
        ((closed _ _).preimage C.inc.continuous) ?_ ?_ ?_ ?_
    · simp only [map_zero]; exact s.zero_mem
    · intro x y h k; simp only [map_add]; exact s.add_mem h k
    · intro c x h; simp only [map_smul]; exact s.smul_mem _ h
    · rintro V co c ⟨hc,_⟩ hs
      let f : ℤ → Mark (A.alcove d) → ℂ := fun δ m => (w.test δ c).price m.val
      have val : (fun m : Mark (A.alcove d) => wide p m.val C x (C.inc (A.D.plaques.chip hs))) =
          (R.Haar.real V : ℂ) • ∑ δ ∈ w.sectors, f δ := by
        funext m; rw [wide_inc,Pi.smul_apply,Finset.sum_apply]
        exact (H.receipt m.property x hw).read v m.property co hc Finset.Subset.rfl
      rw [val]
      refine s.smul_mem _ (s.sum_mem fun δ _ => ?_)
      have hcoin := hc.2.pay v.patrol v.co hc.1
      obtain ⟨u,h,⟨k⟩⟩ := v.reach δ hcoin
      let script := k.hom.script w.script
      have eq : f δ = fun m => m.val u script :=
        funext fun m => Leaf.price_eq (l := w.test δ c) m.property k
      rw [eq]
      exact raw _ _ ⟨h,k.eligible w.eligible⟩

lemma Chamber.linear (H : Chamber A d i j e p) (a b : ℂ)
    {μ ν ω} (hμ : (A.alcove d).Trusted μ)
    (hν : (A.alcove d).Trusted ν) (hω : (A.alcove d).Trusted ω)
    (h : ∀ x s, (A.alcove d).shelf.Domain x s →
      μ x s = a * ν x s + b * ω x s) (z) :
    strike C p μ z = a * strike C p ν z + b * strike C p ω z := by
  let s : Submodule ℂ (Mark (A.alcove d) → ℂ) :=
    { carrier := {f | f ⟨μ,hμ⟩ = a * f ⟨ν,hν⟩ + b * f ⟨ω,hω⟩}
      zero_mem' := by simp
      add_mem' := by
        simp only [Set.mem_ofPred_eq,Pi.add_apply]
        intros _ _ h k
        rw [h,k]
        ring
      smul_mem' := by
        simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul]
        intros _ _ h
        rw [h]
        ring }
  refine H.stable C s h (fun a x => ?_) z
  exact isClosed_eq (wide p μ C x).continuous
    ((continuous_const.mul (wide p ν C x).continuous).add
      (continuous_const.mul (wide p ω C x).continuous))

open Filter _root_.Topology Lab



lemma Chamber.net (H : Chamber A d i j e p)
    (z) (T : Tariff) (y : σ → ℝ) {r : ℝ} (hr : 0 < r) (hy : ∀ u, r ≤ y u) (m : ℝ)
    {I : Type} (l : Filter I) (μ : Mark (A.alcove d)) (ν : I → Mark (A.alcove d))
    (aff : ∀ k, (ν k).val.Affords T y m)
    (h : ∀ x s, (A.alcove d).shelf.Domain x s →
      Tendsto (fun k => (ν k).val x s) l (𝓝 (μ.val x s))) :
    Tendsto (fun k => strike C p (ν k).val z) l (𝓝 (strike C p μ.val z)) := by
  let s : Submodule ℂ (Mark (A.alcove d) → ℂ) :=
    { carrier := {f | Tendsto (fun k => f (ν k)) l (𝓝 (f μ))}
      zero_mem' := tendsto_const_nhds
      add_mem' := fun h k => Tendsto.add h k
      smul_mem' := fun c _ h => (tendsto_const_nhds (x := c)).smul h }
  refine H.stable C s h (fun a x => ?_) z
  obtain ⟨K,-,k⟩ := H.wide_bound C x T
  have e : Equicontinuous (fun k => ⇑(wide p (ν k).val C x)) :=
    (LipschitzWith.uniformEquicontinuous _ (K*m/r^j).toNNReal fun i =>
      (wide p _ C x).lipschitzWith.weaken
        (show ‖wide p (ν i).val C x‖ ≤ ↑(K*m/r^j).toNNReal from
          (k (ν i).property (aff i) hr hy).trans (Real.le_coe_toNNReal _))).equicontinuous
  exact e.isClosed_setOfPred_tendsto (wide p _ C x).continuous


lemma Chamber.tendsto (H : Chamber A d i j e p)
    (z) (T : Tariff) (y : σ → ℝ) (hy : (orthant σ).Pos y) (m : ℝ)
    {I : Type} (l : Filter I) {μ} (hμ : (A.alcove d).Trusted μ)
    {ν : I → (A.alcove d).Stamp}
    (hν : ∀ᶠ k in l, (A.alcove d).Trusted (ν k) ∧ (ν k).Affords T y m)
    (h : ∀ x s, (A.alcove d).shelf.Domain x s →
      Tendsto (fun k => ν k x s) l (𝓝 (μ x s))) :
    Tendsto (fun k => strike C p (ν k) z) l (𝓝 (strike C p μ z)) := by
  obtain ⟨r,hr,ry⟩ : ∃ r : ℝ, 0 < r ∧ ∀ u, r ≤ y u := by
    cases isEmpty_or_nonempty σ
    · exact ⟨1,zero_lt_one,isEmptyElim⟩
    · obtain ⟨i,hi⟩ := Finite.exists_min y
      exact ⟨_,orthant_pos.mp hy i,hi⟩
  let s : Set I := {k | (A.alcove d).Trusted (ν k) ∧ (ν k).Affords T y m}
  have e := (subtype_coe_map_comap s l).trans (inf_eq_left.mpr (le_principal_iff.mpr hν))
  rw [← e, tendsto_map'_iff]
  exact H.net C z T y hr ry m (comap (Subtype.val : s → I) l) ⟨μ,hμ⟩ (fun k => ⟨ν k.1,k.2.1⟩) (fun k => k.2.2)
    (fun x f a => (h x f a).comp tendsto_comap)

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
