/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Post
public import OAI.NumberTheory.RankCircuits.Assembly.Realize

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq

omit [PlaceAPI]

private theorem tiny_slot (a b t : ℝˢ) (ha : 0 < a)
    (hb : b ≺ 1) (hp : 0 < b) (ht : 0 < t) :
    ∃ s : Slot, s.a = a ∧ s.ell = b ∧ s.t = t := by
  have A := fence.a (x:=hlog a) hp
  have B : (fence (hlog a) b).b ≤ 2*(fence (hlog a) b).a := by
    rw [fence.b hp,A]
    have k : b ≤ 1/2 := by trop
    standardize with k
    rw [add_comm,Real.exp_add]
    gcongr
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp
    linarith [Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]
  refine ⟨Slot.mk _ _ ht B, ?_⟩
  rw [Slot.a,Slot.ell,Slot.I_mk,Slot.t_mk,A,fence.ell hp]
  standardize with ha; simp [Real.exp_log ha]

theorem needle_exists : ∃ s : Slot, Needle s := by
  obtain ⟨s,h⟩ := tiny_slot 1 thread thread (by trop) (by trop) (by trop) (by trop)
  exact ⟨s,by trop⟩

@[trop_unfold] abbrev strap : ℝˢ := (Q 50000)⁻¹


private theorem boot_exists : ∃ s : Slot, s.a = strap^16 ∧ s.ell = strap ∧ s.t = strap^10 :=
  tiny_slot _ _ _ (by trop) (by trop) (by trop) (by trop)

/-- Anchor slot. -/
@[no_expose] def boot : Slot := boot_exists.choose

theorem boot_spec : boot.a = strap^16 ∧ boot.ell = strap ∧ boot.t = strap^10 :=
  boot_exists.choose_spec

theorem boot_small : deskScale.Tiny boot.mu ∧ deskScale.Tiny boot.self ∧
    deskScale.Tiny boot.nu⁻¹ := by trop only [boot_spec]

theorem boot_good : boot.Good (QS 50000) := by trop only [boot_spec]

theorem Needle.good {s} (h : Needle s) : s.Good (QS 100000) := by trop

theorem Needle.tiny {s} (h : Needle s) : s.self ≺ₐ[deskScale.v] s.mu := by
  unfold Slot.self
  have e : 0 ≤ hlog (2/s.ell) ∧ hlog (2/s.ell) ≤ hlog (Q 100001) := by
    have u : 1 ≤ 2 / s.ell := by trop
    have v : 2 / s.ell ≤ Q 100001 := by trop
    standardize with u v
    exact ⟨Real.log_nonneg u,Real.log_le_log (one_pos.trans_le u) v⟩
  trop
