module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Stamp
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A mesh filter and sewing lemma

Near-zero length lower estimates for a superadditive quantity prolong to
the full band. We use the lower exponential frequency times log-length
on small bands and recover the integrated moment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Filter _root_.Topology

variable {b : ℝ} {I J K : FBand b}

lemma len_mono (h : J ≤ I) : J.len ≤ I.len :=
  sub_le_sub h.2 h.1

def tile (J : FBand b) := J.len * J.lower

lemma tile_pos (J : FBand b) : 0 < tile J := mul_pos J.len_pos J.lower_pos

lemma tile_le_moment (J : FBand b) : tile J ≤ J.moment := by
  have h := Real.add_one_le_exp J.len
  rw [FBand.len, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  rw [tile, FBand.moment, le_sub_iff_add_le, ← add_one_mul]
  exact h

lemma moment_le_tile (J : FBand b) : J.moment ≤ tile J * Real.exp J.len := by
  have h := Real.add_one_le_exp (J.lo - J.hi)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  rw [tile, mul_assoc, FBand.lower, ← Real.exp_add, FBand.len, add_sub_cancel]
  unfold FBand.moment FBand.upper FBand.lower
  linarith

structure Split (I J K : FBand b) : Prop where
  lo : J.lo = I.lo
  mid : J.hi = K.lo
  hi : K.hi = I.hi

namespace Split

lemma left (h : Split I J K) : J ≤ I :=
  ⟨h.lo.ge, h.mid.le.trans (K.lt.le.trans h.hi.le)⟩

lemma right (h : Split I J K) : K ≤ I :=
  ⟨h.lo.ge.trans (J.lt.le.trans h.mid.le), h.hi.le⟩

lemma disjoint (h : Split I J K) : Disjoint J.region K.region :=
  Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge (hx.2.trans h.mid.le)

lemma union (h : Split I J K) : J.region ∪ K.region = I.region := by
  unfold FBand.region
  rw [h.mid, Set.Ioc_union_Ioc_eq_Ioc (J.lt.le.trans h.mid.le) K.lt.le, h.lo, h.hi]

lemma moment (h : Split I J K) : J.moment + K.moment = I.moment := by
  unfold FBand.moment FBand.upper FBand.lower
  rw [h.mid,h.lo,h.hi]
  ring

lemma stamp_eq {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (h : Split I J K) (g : G) (a : ℝ) :
    stamp J g a + stamp K g a = stamp I g a := by
  classical
  ext x
  simp only [Profile.add_apply, stamp_apply, ← h.union, Set.mem_union]
  have hd : x.1.toAdd ∈ J.region → x.1.toAdd ∉ K.region :=
    fun hx => Set.disjoint_left.mp h.disjoint hx
  split_ifs <;> grind only

end Split

lemma split_half (I : FBand b) :
    ∃ J K, Split I J K ∧ J.len * 2 = I.len ∧ K.len * 2 = I.len := by
  let t := (I.lo + I.hi)/2
  have h := I.lt
  have s := I.short
  refine ⟨⟨I.lo,t,by unfold t; linarith,by unfold t; linarith⟩,
    ⟨t,I.hi,by unfold t; linarith,by unfold t; linarith⟩, ⟨rfl,rfl,rfl⟩, ?_, ?_⟩ <;>
    simp only [FBand.len,t] <;> ring

def mesh (I : FBand b) : Filter (FBand b) :=
  comap FBand.len (𝓝 0) ⊓ 𝓟 (Set.Iic I)

lemma mesh_len (I : FBand b) : Tendsto FBand.len (mesh I) (𝓝 0) :=
  tendsto_comap.mono_left inf_le_left

lemma mesh_le (I : FBand b) : ∀ᶠ J in mesh I, J ≤ I :=
  mem_of_superset (mem_inf_of_right (mem_principal_self (Set.Iic I))) (fun _ h => h)

lemma mesh_one (I : FBand b) :
    Tendsto (fun J => J.moment / tile J) (mesh I) (𝓝 1) := by
  have ht := (Real.continuous_exp.tendsto 0).comp (mesh_len I)
  rw [Real.exp_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun J => (one_le_div (tile_pos J)).mpr (tile_le_moment J))
    (fun J => (div_le_iff₀' (tile_pos J)).mpr (moment_le_tile J))

lemma mesh_induction {I : FBand b} (P : FBand b → Prop) (h : ∀ᶠ J in mesh I, P J)
    (hs : ∀ L J K, L ≤ I → Split L J K → P J → P K → P L) :
    P I := by
  rw [mesh, eventually_inf_principal, eventually_comap] at h
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  suffices ∀ n : ℕ, ∀ L, L ≤ I → L.len < δ * 2 ^ n → P L by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (I.len / δ) (by norm_num : (1:ℝ) < 2)
    exact this n I le_rfl ((div_lt_iff₀' hδ).mp hn)
  intro n
  induction n with
  | zero =>
    intro L hL hl
    simp only [pow_zero,mul_one] at hl
    have hd' : dist L.len 0 < δ := by simpa [Real.dist_eq, abs_of_pos L.len_pos]
    exact hd hd' L rfl hL
  | succ n ih =>
    intro L hL hl
    rw [pow_succ] at hl
    obtain ⟨J,K,s,hJ,hK⟩ := split_half L
    exact hs _ _ _ hL s
      (ih _ (s.left.trans hL) (by linarith only [hJ, hl]))
      (ih _ (s.right.trans hL) (by linarith only [hK, hl]))

lemma mesh_sew {I : FBand b} (f : FBand b → ℝ) {c : ℝ}
    (hs : ∀ L J K, L ≤ I → Split L J K → f J + f K ≤ f L)
    (h : ∀ x < c, ∀ᶠ J in mesh I, x ≤ f J / tile J) :
    c * I.moment ≤ f I := by
  rw [← le_div_iff₀ I.moment_pos]
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  rw [le_div_iff₀ I.moment_pos]
  obtain ⟨x,hax,hxc⟩ := exists_between ha
  refine mesh_induction (fun J => a * J.moment ≤ f J) ?_ ?_
  · have hh := (mesh_one I).const_mul a
    rw [mul_one] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hax), h x hxc] with J ha hx
    rw [← div_le_div_iff_of_pos_right (tile_pos J), mul_div_assoc]
    exact ha.le.trans hx
  · intro L J K hL s hJ hK
    rw [← s.moment, mul_add]
    exact (add_le_add hJ hK).trans (hs L J K hL s)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
