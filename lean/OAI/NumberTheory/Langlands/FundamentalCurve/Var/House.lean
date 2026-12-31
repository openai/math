module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rotate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Sorts.Sort
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Whole
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Stability

/-!
# Architecture of a family of parlors
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Parlor Filter Topology
variable {N C : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m n d : Machine D.P} {E F : N} {w w' : Ctx Noise}

variable (D) in
/-- Passive slot tensor. -/
abbrev Arc.purse (w : Ctx Noise) := w.eval (fun _ => D.B.coin)

/-- Family of parlors on slot tensors in category C with coefficients from N. -/
structure House (g : Gallery D) (V : Voice D) (C : Ac.{0}) [Abel C] [Tensor C]
    [Measured C] [LengthComplete C] where
  amp : TFun N C
  slot : Noise → C
  wall (w : Ctx Noise) :
    WindowPane g w.pos (D.purse w) (Sb (w.eval slot))
  hall (w : Ctx Noise) (E : N) :
    Parlor g V w.pos (D.purse w ⊗ₒ E) (Sb (w.eval slot ⊗ₒ amp E))

namespace House
variable (H : House g V C)

abbrev Pair := ∀ x y, Sb (H.slot x ⊗ₒ H.slot y)

@[instance_reducible]
def stage (p : H.Pair) : Stage M N C :=
  ⟨H.amp,H.slot,p,fun w E => (H.hall w E).Clear,fun w E => (H.hall w E).form⟩

/-- Dummy-pair stage. -/
abbrev bare := H.stage (fun _ _ => ⊥)

abbrev hallWord (w) (E) := H.bare.room w E

variable (D) in
abbrev leftIso (w w' : Ctx Noise) (E F : N) :
    IsoA ((D.purse w ⊗ₒ E) ⊗ₒ D.purse w' ⊗ₒ F) (D.purse (w.pair w') ⊗ₒ E ⊗ₒ F) :=
  tInterchange ..

variable (D) in
abbrev rightIso (w w' : Ctx Noise) (E F : N) :
    IsoA ((D.purse w' ⊗ₒ F) ⊗ₒ D.purse w ⊗ₒ E) (D.purse (w.pair w') ⊗ₒ E ⊗ₒ F) :=
  (tBraid ..).trans (tInterchange ..)

variable (D) in
abbrev shuffle (e : w.Iso w') : IsoA (D.purse w) (D.purse w') := e.coh _

structure Built : Prop where
  resident : V.Resident
  scales : H.amp.toAF.Scales 1

  paint {E : N} {m : Machine D.P} {w : Ctx Noise} (B : Book g w.pos m) {T} (s : Sb E) : D.Formula T →
    (H.hall w E).view B (T.amplify s) = ((H.wall w).view B T).tensor (H.amp.toAF.sub s)
  wall_left {m : Machine D.P} {w : Ctx Noise} (B : Book g w.pos m) {T} : D.Formula T → ∀ w',
    (H.wall (w.pair w')).view (B.reindex .inl) (T.amplify ⊤) = ((H.wall w).view B T).tensor ⊤
  wall_right {m : Machine D.P} {w' : Ctx Noise} (B : Book g w'.pos m) {T} : D.Formula T → ∀ w : Ctx Noise,
    (H.wall (w.pair w')).view (B.reindex .inr)
      (Rule.push (tBraid ..).hom (T.amplify ⊤)) = Sb.tensor ⊤ ((H.wall w').view B T)
  wall_turn {m : Machine D.P} {w w' : Ctx Noise} (B : Book g w.pos m) (e : w.Iso w') {T} : D.Formula T →
    (H.wall w').view (B.reindex e.equiv.toEmbedding) (Rule.push (shuffle D e).hom T) =
      (e.coh H.slot).hom.push ((H.wall w).view B T)

  sorts {E F : N} (w : Ctx Noise) (f : Mor E F) :
    (H.hall w E).Sorts (H.hall w F) (_ ◁ₐ f)
      (low (H.bare.move w f)) (high (H.bare.move w f))

  turns {w w' : Ctx Noise} (e : w.Iso w') (E : N) :
    (H.hall w E).Turns (H.hall w' E) e.equiv ((shuffle D e).tensor (.refl E))
      (H.bare.reindex e E).hom.push

  left (w w' : Ctx Noise) (E F : N) :
    (H.hall w E).Tube (H.hall (w.pair w') (E ⊗ₒ F))
      .inl (leftIso D w w' E F) (fun x => H.bare.rect x ⊤)
  right (w w' : Ctx Noise) (E F : N) :
    (H.hall w' F).Tube (H.hall (w.pair w') (E ⊗ₒ F))
      .inr (rightIso D w w' E F) (fun y => H.bare.rect ⊤ y)

  rectangles (w w' : Ctx Noise) (E F : N) (x : M.Probe (w.pair w').pos) :
    ∃ a b c, (H.hall w E).Hire (x ∘ Sum.inl) a ∧ (H.hall w' F).Hire (x ∘ Sum.inr) b ∧
      (H.hall (w.pair w') (E ⊗ₒ F)).Hire x c ∧
      ∀ α β (s t : ℝ), a α = ↑s → b β = ↑t →
        c (H.bare.rect α β) = ↑(s*rk β+t*rk α)

end House
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
