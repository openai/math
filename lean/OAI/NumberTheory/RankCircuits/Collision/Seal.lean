/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Mark
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Marker
public import OAI.NumberTheory.RankCircuits.Assembly.Register

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


open SQ Eng

namespace Assembly.Recipe

def number (d : Recipe) : d.Reg → ℕ
  | none => 0
  | some j => j.val + 1

end Assembly.Recipe

namespace Assembly.Cab

variable (d : Recipe) (q : Strip) (j : d.Reg) {ε : ℝˢ}

def daub (ε : ℝˢ) := F.torch.vertical (F.torch.flag (F.word d q (d.number j) ε))

lemma stub_mod (he : Eps ε) (i) :
    F.torch.stub (F.word d q (d.number j) ε i) ≤ Q 29999 := by
  rw [word_eq,icomp_apply,Torch.stub_formula]
  trop [marker_bound d q (d.number j) he.1.le (hpGet F.air.mix i)]



lemma daub_cost (he : Eps ε) : (QS 30000).Mod (z.main.price (F.daub d q j ε)) := by
  have h := (F.torch.flag_signal (F.stub_mod d q j he)).price_st F.torch
  rw [Torch.branch_uniform, Params.priceB_vert] at h
  unfold daub
  trop

def «seal» (he : Eps ε) : Marker z.main (QS 30000) where
  matrix := F.daub d q j ε
  cheap := F.daub_cost d q j he
  atSlot := F.mark d q (d.number j) ε
  eq_ver h := F.torch.mast_hom h (F.word_load d q _ _ he)

lemma seal_eq (he : Eps ε) :
    (F.seal d q j he).atSlot = F.mark d q (d.number j) ε := rfl

lemma main_seal (k : d.Run) (he : Eps ε) (q' : Strip) :
    (F.seal d q (some k) he).atSlot = F.mark d q' (k.val + 1) ε :=
  F.mark_independent _ _ (k.val+1) _ (Or.inl (by omega)) _

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
