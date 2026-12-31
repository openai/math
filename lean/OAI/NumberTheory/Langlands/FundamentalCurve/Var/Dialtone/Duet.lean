module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone

/-!
# Product queries
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

namespace Dialtone
variable (R : Dialtone g) (H : House g V C)
open AlignCal

variable {s t : Shape} (T : Script D s E) (U : Script D t F)

abbrev lhs (D : Arc M N) (s t : Shape) : (D.Mat s).Emb (D.Mat (s.pair t)) := .ofPanel _ .inl
abbrev rhs (D : Arc M N) (s t : Shape) : (D.Mat t).Emb (D.Mat (s.pair t)) := .ofPanel _ .inr

def duet : Script D (s.pair t) (E ⊗ₒ F) :=
  (Rule.push (tInterchange ..).hom (T.amplify ⊤)).extend (lhs D s t) ⊓
  (Rule.push ((tBraid ..).trans (tInterchange ..)).hom (U.amplify ⊤)).extend (rhs D s t)

variable {T U}
lemma duet_formula (h : D.Formula T) (k : D.Formula U) : D.Formula (duet T U) :=
  .inf (.extend (.push (.amplify h _) _) _) (.extend (.push (.amplify k _) _) _)

lemma push_trans {G : N} {m : Machine D.P} (f : Mor E F) (z : Mor F G) (T : Rule m E) :
    Rule.push (f ≫ₐ z) T = Rule.push z (Rule.push f T) := by
  funext n i
  rw [Rule.push,Rule.push,Rule.push, ← Mor.seq_push, wl_seq]

lemma narrow_duet (h : D.Formula T) (k : D.Formula U) :
    R.narrow (duet T U) = (R.narrow T).join (R.narrow U) := by
  funext z
  obtain ⟨x,y,rfl⟩ : ∃ x y, Sum.elim x y = z := ⟨_,_,Sum.elim_comp_inl_inr z⟩
  let w : Ctx Noise := ⟨s,x⟩
  let v : Ctx Noise := ⟨t,y⟩
  have l := g.into_star (.inl w v)
  have r := g.into_star (.inr w v)
  have a := (R.pack w).amp_pair (R.pack v) E F
  have seen := R.sees (w.pair v)
  rw [narrow,duet]
  erw [Pack.read_inf _ seen, Pack.read_extend _ seen l, Pack.read_extend _ seen r,
    IsoA.trans_hom (tBraid ..) (tInterchange ..), push_trans (tBraid ..).hom (tInterchange ..).hom,
    a.push (seen.mono l) (.amplify h _),
    a.push (seen.mono r) (.push (.amplify k _) _),
    Pack.read_left _ _ (R.sees w) h, Pack.read_right _ _ (R.sees v) k,
    ← (tInterchange ..).hom_monic.push_inf, ← Spool.box_inf, inf_top_eq, top_inf_eq]
  rfl

variable {H} (b : H.Built)
include b

lemma wide_duet [TensorMeasured C] (h : D.Formula T) (k : D.Formula U) :
    wide H (duet T U) =
      ((wide H T).join (wide H U)).push (H.amp.mul ..).hom := by
  funext z
  obtain ⟨x,y,rfl⟩ : ∃ x y, Sum.elim x y = z := ⟨_,_,Sum.elim_comp_inl_inr z⟩
  let w : Ctx Noise := ⟨s,x⟩
  let v : Ctx Noise := ⟨t,y⟩
  rw [wide,duet]
  erw [WindowPane.inf, WindowPane.extend _ (g.into_star (.inl w v)),
    WindowPane.extend _ (g.into_star (.inr w v)),
    (b.left w v E F).view _ h, (b.right w v E F).view _ k]
  erw [Stage.rect,Stage.rect, ← (H.bare.join w v E F).hom_monic.push_inf,
    ← Spool.box_inf, inf_top_eq, top_inf_eq, Stage.join,IsoA.trans_hom,Mor.seq_push]
  rfl

end Dialtone
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
