/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Probe.CutTest
public import OAI.NumberTheory.RankCircuits.Torque.Prism.Stripe
public import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.Pas.Board

open NSA HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S : NSA.Obj.{0}} [HIdx S] {b : Board S V}
variable {ok} (hb : b.Covers ok)
include hb

lemma Striped.via_mask {c d : Paint S} {X Y : V.Flag}
    (x : b.Striped c X) (y : b.Striped d Y)
    {P Q : V.Flag} {f : V.End} {e : ℝˢ} {me : G.Mod e}
    (pass : ∀ i t j u, j + u + e ≤ i + t →
      (b.mask (toggle (patch d j)) * f * b.mask (patch c i)).image (P.cut t) ≤ Q.cut u) :
    (X + P).Via f ((Y + Q).shift e me) := by
  intro z
  rw [Hom.image_le, Flag.cut_add_le]
  intro i t h
  rw [← Hom.image_le, Flag.cut_shift, Flag.le_cut_add_test]
  intro j u k
  rw [x,y, Hom.image_le_iff]
  intro v hv
  obtain ⟨r,p⟩ := Sub.mem_inf.mp hv
  have e : b.mask (patch c i) v = v := by
    obtain ⟨w,rfl⟩ := Hom.mem_range.mp r
    rw [← Hom.mul_apply, hb.mask_idem]
  have q := Hom.map_mem (pass i t j u (by linarith)) p
  rw [Hom.mul_apply,e,Hom.mul_apply] at q
  refine Sub.mem_sup.mpr ⟨_, Hom.apply_mem_range _ (f v), _, q, ?_⟩
  rw [← Hom.add_apply, hb.mask_add_toggle, Hom.one_apply]

end OAI.NumberTheory.RankCircuits.Pas.Board
