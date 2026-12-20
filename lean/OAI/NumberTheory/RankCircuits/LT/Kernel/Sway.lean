module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Playback

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open Amp (point fluct fluct_nonneg)
open scoped Pointwise

section localfield

variable {F : Type} [NormedField F]

lemma continuous_fluct : Continuous (fluct (F := F)) := by
  unfold fluct
  fun_prop

lemma fluct_pos {g : GL2 F} (ne : g ≠ 1) : 0 < fluct g := by
  by_contra! le
  have z := le.antisymm (fluct_nonneg _)
  unfold fluct at z
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at z
  simp only [norm_eq_zero, sub_eq_zero] at z
  exact ne (GL2.ext z.1.1.1 z.1.1.2 z.1.2 z.2)

private lemma local_bound {D : Amp G} {p : GL2 F → G} (cp : Continuous p)
    (r : D.Rough p) {U : Set (GL2 F)} (hU : IsCompact U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L, IsCompact L ∧
      ∀ g ∈ U, (point (p g) * D - D).Bound (M * fluct g) L := by
  obtain ⟨A, A0, V, hV, h⟩ := r
  obtain ⟨W,hW,wopen,one⟩ := mem_nhds_iff.mp h
  obtain ⟨e, e0, gap⟩ :=
    (hU.diff wopen).exists_forall_le' continuous_fluct.continuousOn
      (fun _ hx => fluct_pos (fun eqn => hx.2 (eqn.symm ▸ one)))
  obtain ⟨b,B,hB,est⟩ := D.bounded
  let M := max A ((b+b)/e)
  have m : A ≤ M := le_max_left ..
  refine ⟨M,A0.trans m,_,hV.union (((hU.image cp).mul hB).union hB), fun g hg => ?_⟩
  by_cases gw : g ∈ W
  · have near : (point (p g) * D - D).Bound (A * fluct g) V := hW gw
    exact near.mono (mul_le_mul_of_nonneg_right m (fluct_nonneg _)) Set.subset_union_left
  have pe := (Amp.bound_point (p g)).mono le_rfl
    (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem p hg))
  have big := ((pe.mul est).mono le_rfl Set.subset_union_left).sub
    (est.mono le_rfl Set.subset_union_right)
  rw [one_mul] at big
  have high : b+b ≤ M*e := (div_le_iff₀ e0).mp (le_max_right ..)
  exact big.mono (high.trans (mul_le_mul_of_nonneg_left
    (gap g ⟨hg,gw⟩) (A0.trans m))) Set.subset_union_right

end localfield

/-- Remove the archimedean block. -/
def cold (g : G) := g * (Ade.postG none (Ade.getG none g))⁻¹

lemma cold_none (g : G) : Ade.getG none (cold g) = 1 := by
  rw [cold, map_mul, map_inv, Ade.getG_postG, mul_inv_cancel]

lemma cold_some (g : G) (p) : Ade.getG (some p) (cold g) = Ade.getG (some p) g := by
  rw [cold, map_mul, map_inv, Ade.getG_postG_of_ne (by simp), inv_one, mul_one]

lemma continuous_cold : Continuous (cold (K := K)) := by
  unfold cold
  fun_prop

lemma cold_congr {g h : G} (e : ∀ p, Ade.getG (some p) g = Ade.getG (some p) h) :
    cold g = cold h := by
  refine Ade.ext_getG ?_
  rintro (_|p)
  · rw [cold_none, cold_none]
  · rw [cold_some, cold_some, e]

@[expose] def Quiet (D : Amp G) (g : G) : Prop := point (cold g) * D = D

variable {D : Amp (GL2 (Ade K))}

lemma quiet_near (l : Ade.leftLevel K D) :
    ∀ᶠ g in 𝓝 1, Quiet D g := by
  have t := continuous_cold.tendsto (1 : G)
  rw [show cold (1 : G) = 1 by simp [cold]] at t
  filter_upwards [t.eventually (Ade.level_iff.mp l)] with g h
  exact h (cold_none g)

private lemma peel (v : Spot K none) (S : Finset (Spot K none)) (hv : v ∉ S)
    (g : G) (q : Quiet D g)
    (supp : ∀ w : Spot K none, w ≠ v → w ∉ S → w.place.readG g = 1) :
    let h := g * (v.place.postG (v.place.readG g))⁻¹
    Quiet D h ∧ (∀ w : Spot K none, w ∉ S → w.place.readG h = 1) ∧
      ∀ w ∈ S, w.place.readG h = w.place.readG g := by
  intro h
  have off (w : Spot K none) (ne : w ≠ v) :
      w.place.readG h = w.place.readG g := by
    have ne' : w.place ≠ v.place := by simpa [Spot.place]
    unfold h
    rw [map_mul, map_inv, Place.readG_postG_of_ne ne', inv_one, mul_one]
  refine ⟨?_,fun w hw => ?_,fun w hw => off w (by rintro rfl; contradiction)⟩
  · have e : cold h = cold g := cold_congr (by
      intro p
      unfold h
      rw [map_mul, map_inv, Place.postG_def, Ade.getG_postG_of_ne (by simp),
        inv_one, mul_one])
    rwa [Quiet,e]
  · by_cases e : w = v
    · rw [e]
      unfold h
      rw [map_mul, map_inv, Place.readG_postG, mul_inv_cancel]
    · rw [off w e, supp w e hw]

private lemma envelope_aux
    (r : ∀ v : Spot K none, D.Rough v.place.postG)
    (S : Finset (Spot K none)) {U : Set G} (hU : IsCompact U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L, IsCompact L ∧
      ∀ g ∈ U, Quiet D g →
        (∀ w : Spot K none, w ∉ S → w.place.readG g = 1) →
        ∀ b, (∀ w ∈ S, fluct (w.place.readG g) ≤ b) →
        (point g * D - D).Bound (M*b) L := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨0, le_rfl, ∅, isCompact_empty, fun g _ q supp b _ => ?_⟩
    have arch : Ade.getG none g = 1 := B.ext_readG (by
      intro w
      rw [map_one]
      exact supp w (by simp))
    rw [Quiet,cold,arch,map_one,inv_one,mul_one] at q
    rw [q, sub_self, zero_mul]
    exact Amp.bound_zero _
  | @insert v S hv ih =>
    let p := v.place.postG
    let read := v.place.readG
    let rest (g : G) := g * (p (read g))⁻¹
    let V := rest '' U
    have cp := v.place.continuous_postG
    have cr := v.place.continuous_readG
    have hV : IsCompact V :=
      hU.image (continuous_id'.mul (cp.comp cr).inv)
    obtain ⟨M,m,L,hL,last⟩ := ih hV
    obtain ⟨N,n,R,hR,here⟩ := local_bound cp (r v) (hU.image cr)
    refine ⟨N+M, add_nonneg n m, _, (hV.mul hR).union hL,
      fun g hg q supp b small => ?_⟩
    have rv : rest g ∈ V := ⟨_,hg,rfl⟩
    obtain ⟨q',supp',same⟩ := peel v S hv g q
      (fun w ne hw => supp w (by simp [ne,hw]))
    have small' (w : Spot K none) (hw : w ∈ S) :
        fluct (w.place.readG (rest g)) ≤ b :=
      (congrArg fluct (same w hw)).trans_le (small w (Finset.mem_insert_of_mem hw))
    have back := last _ rv q' supp' b small'
    have here' : (point (p (read g)) * D - D).Bound (N*b) R :=
      (here (read g) ⟨_,hg,rfl⟩).mono
        (mul_le_mul_of_nonneg_left (small v (Finset.mem_insert_self ..)) n)
        (Set.Subset.refl _)
    have front := ((Amp.bound_point (rest g)).mono le_rfl
      (Set.singleton_subset_iff.mpr rv)).mul here'
    rw [one_mul] at front
    have combined := (front.mono le_rfl Set.subset_union_left).add
      (back.mono le_rfl Set.subset_union_right)
    rw [mul_sub, sub_add_sub_cancel, ← mul_assoc, ← Amp.point_mul,
      show rest g * p (read g) = g by exact inv_mul_cancel_right ..,
      ← add_mul] at combined
    exact combined

/-- On a compact set, the local translation estimates and exactness
on the finite part combine to control the change. -/
lemma sway (r : ∀ v : Spot K none, D.Rough v.place.postG)
    {U : Set G} (hU : IsCompact U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L, IsCompact L ∧
      ∀ g ∈ U, Quiet D g →
        ∀ b, (∀ w : Spot K none, fluct (w.place.readG g) ≤ b) →
        (point g * D - D).Bound (M*b) L := by
  obtain ⟨M,m,L,hL,h⟩ := envelope_aux r Finset.univ hU
  exact ⟨M,m,L,hL,fun g hg q b hb => h g hg q (by simp) b (fun w _ => hb w)⟩

end OAI.NumberTheory.RankCircuits.LT.Kernel
