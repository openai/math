module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Inside
public import OAI.NumberTheory.ShaFiniteness.Bundle.ScoreScale

/-!
# Pack scale
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

def scale : ScoreScale P.I where
  ultra := hyperfilter ℕ
  round := Sigma.fst
  row n := Finset.univ.map ⟨Sigma.mk n, by intro x y; simp⟩
  mem_row := by
    rintro ⟨n,x⟩ m
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨_,e⟩; exact congrArg Sigma.fst e.symm,
      by rintro rfl; exact ⟨_,rfl⟩⟩
  wt _ := P.m⁻¹
  pos _ := inv_pos.mpr P.pos

theorem free : P.scale.Free := Nat.hyperfilter_le_atTop

theorem total (f n) : P.scale.total f n = P.m⁻¹ * ∑ j, f ⟨n,j⟩ := by
  simp [ScoreScale.total, scale, Finset.mul_sum]

theorem reads (f r) : P.scale.Reads f r ↔
    Tendsto (fun n => ∑ j, f ⟨n,j⟩) ultra (𝓝 (P.m * r)) := by
  constructor
  · intro h
    refine (h.tendsto.const_mul P.m).congr fun n => ?_
    rw [P.total,mul_inv_cancel_left₀ P.pos.ne']
  · intro h
    have g := h.const_mul P.m⁻¹
    rw [inv_mul_cancel_left₀ P.pos.ne'] at g
    exact g.congr fun n => (P.total f n).symm

theorem reads_mass : P.scale.Reads (fun i => (P.b i).mass) 1 := by
  rw [P.reads,mul_one]; exact P.mass


theorem fine_mesh {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in P.scale.filter, (P.b i).δ ≤ ε :=
  (P.scale.tendsto_round.eventually (P.mesh ε hε)).mono fun i hi => hi i.2

theorem reads_mesh : P.scale.Reads (fun i => (P.b i).δ * (P.b i).mass) 0 := by
  have hm (i) := (P.b i).mass_nonneg
  have h0 i := mul_nonneg (P.b i).δ_nonneg (hm i)
  have hub {ε} (he : 0 < ε) :=
    (P.fine_mesh he).mono (fun i hi => mul_le_mul_of_nonneg_right hi (hm i))
  have k := (P.scale.bound_zero.between' (P.reads_mass.const_mul 1).bound
    (Eventually.of_forall h0) (hub one_pos)).reads
  refine (le_antisymm ?_ (k.nonneg h0)) ▸ k
  exact le_of_forall_gt_imp_ge_of_dense fun ε he =>
    (k.le' (P.reads_mass.const_mul ε) (hub he)).trans_eq (mul_one _)

theorem bound_of_upper {f g : P.I → ℝ} (hg : P.scale.Bound g) (hl : ∀ i, g i ≤ f i)
    {C} (hu : ∀ᶠ n in ultra, ∑ j, f ⟨n,j⟩ ≤ C) : P.scale.Bound f := by
  obtain ⟨L,hL⟩ := hg
  refine ⟨max L (P.m⁻¹ * C), ?_⟩
  filter_upwards [hu,hL] with n hn h
  refine abs_le.mpr ⟨(abs_le.mp (h.trans (le_max_left ..))).1.trans
    (P.scale.total_mono _ fun i _ => hl i),le_max_of_le_right ?_⟩

  rw [P.total]
  exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr P.pos).le

theorem bound_iff_of_nonpos {f : P.I → ℝ} (hf : ∀ i, f i ≤ 0) :
    P.scale.Bound f ↔ ∃ C, ∀ᶠ n in ultra, C ≤ ∑ j, f ⟨n,j⟩ := by
  constructor
  · intro h
    exact ((P.reads ..).mp h.reads).isBoundedUnder_ge
  · rintro ⟨C,h⟩
    have h' := P.bound_of_upper (f:= fun i => - f i) P.scale.bound_zero
      (fun i => neg_nonneg.mpr (hf i)) (C := -C)
      (h.mono fun n hn => by rw [Finset.sum_neg_distrib]; exact neg_le_neg hn)
    exact h'.neg.congr fun i => neg_neg _

end Pack
end OAI.NumberTheory.ShaFiniteness
