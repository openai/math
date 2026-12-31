module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill

/-!
Transfer register symmetries onto arithmetic.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill

namespace Valid

variable [R.Coherent] {C : ℝ} {o : Mill R E g κ j} (s : o.Valid C)
include s


open scoped Ac
open OrderDual

def turn (w) (f : A.Gate A) : IsoA ((o.view A).T w).obj ((o.view A).T w).obj :=
  s.spools.turn A _ (o.M.r.iso f).bdlObj.symm

abbrev turnG (w) (f : A.Gate A) :=
  ((o.view A).T w).map ((o.view A).T w) (s.turn w f).hom

lemma turn_Qdry (f : A.Gate A) (x) :
    (s.turnG w f).push (o.Q.dry A (octave j * w) x) =
      o.Q.dry A (octave j * w)
        (toDual (o.M.r.weave (o.k.t.T _) f.port x.ofDual)) := by
  refine (s.spools.dry_turn A _ _ x).symm.trans ?_
  rw [Regs.weave_gate]
  exact congrArg (fun z => o.Q.dry A _ (toDual z))
    (((IsoA.refl _).tensor (o.M.r.iso f).bdlGen).push_eq_pull x.ofDual).symm

lemma turn_dry (f : A.Gate A) (x) :
    (s.turnG w f).push (o.dry w X x) = o.dry w X ((day g j X).push f.port x) := by
  rw [dry, s.turn_Qdry, dry]
  exact (congrArg (fun y => o.Q.dry A _ (y _)) (s.deck.read_push f.port x)).symm

lemma turn_wet (hw : X.mass < w) (hp : g.K.good W.p)
    (f : A.Gate A) (x : (night κ j X W).Cut A) :
    ((E.P.reduce W.p W.a W.b).map (s.turn w f).hom).push (o.wet w X W x) =
      o.wet w X W ((night κ j X W).push f.port x) := by
  obtain ⟨F, hf⟩ := s.printing hw hp
  rw [hf, hf]
  refine (s.spools.wet_lift A _ _
    ((o.k.t.T _).obj ◁ₐ (o.M.r.iso f).bdlObj.inv) _ _ _ _).symm.trans ?_
  rw [F.send_gate]
  exact congrArg (fun z => o.Q.wet A _ _ _ _ (toDual z))
    (((o.k.P.reduce W.p (-W.b) (-W.a)).iso
      ((IsoA.refl _).tensor (o.M.r.iso f).bdlObj)).push_eq_pull _).symm

end Valid
end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
