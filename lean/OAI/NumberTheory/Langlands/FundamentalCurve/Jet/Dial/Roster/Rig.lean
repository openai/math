module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.MixerRed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster

/-!
# Roster rigging
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
  {G : Type} (r : Roster P L G ι) (B : Box L)

def mixer (w) : Mixer r.coeff (r.slot B w) (r.S B w) :=
  ⟨⟨Rows.std _⟩⟩

lemma pack_eq (w U) : r.pack B w U = (r.mixer B w).gen.join U := rfl

abbrev ladder : Ladder P r.motion.retained B where
  F := r.S B
  step := r.rad B

lemma rad_has (p u w) :
    (r.mixer B u).obj.Has (r.mixer B w).obj
      (fun i => (r.tape i).radS p B (u + r.offset i) (w + r.offset i))
      (r.rad B p u w) := fun i =>
  bipro.incl_map (fun i =>
    (r.coeff i).obj ◁ₐ (r.tape i).radS p B (u + r.offset i) (w + r.offset i)) i

lemma radial_has (p u w) :
    (r.mixer B u).gen.Has (r.mixer B w).gen
      (fun i => (r.tape i).radSG p B (u + r.offset i) (w + r.offset i))
      (r.radial B p u w) :=
  (r.mixer B u).has _ (r.rad_has B p u w)

def res (C : Box L) (w) : Mor (r.S B w).obj (r.S C w).obj :=
  (r.mixer B w).obj.build (r.mixer C w).obj
    (fun i => (r.tape i).res B C (w + r.offset i))

lemma res_has (C w) :
    (r.mixer B w).obj.Has (r.mixer C w).obj
      (fun i => (r.tape i).res B C (w + r.offset i)) (r.res B C w) :=
  (r.mixer B w).obj.has_build _ _

abbrev restrict (C : Box L) (w) := (r.S B w).map (r.S C w) (r.res B C w)

lemma restrict_has (C w) :
    (r.mixer B w).gen.Has (r.mixer C w).gen
      (fun i => (r.tape i).resG B C (w + r.offset i)) (r.restrict B C w) :=
  (r.mixer B w).has _ (r.res_has B C w)

abbrev red (w p a b) := (r.mixer B w).red (P.place p) a b

abbrev win (w p a b) := P.reduce p a b (r.S B w).obj

def cross (C : Box L) (w p a b) : Mor (r.win B w p a b) (r.win C w p a b) :=
  (r.red B w p a b).build (r.red C w p a b)
    (fun i => (r.tape i).cross p B C (w + r.offset i) a b)

lemma cross_has (C w p a b) :
    (r.red B w p a b).Has (r.red C w p a b)
      (fun i => (r.tape i).cross p B C (w + r.offset i) a b) (r.cross B C w p a b) :=
  (r.red B w p a b).has_build _ _

def weight : ℝ := ∑ i, (r.coeff i).rank * (r.tape i).mult

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
