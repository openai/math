module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData.Boards
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key

/-! # A Passport ticket for the slot of a run arrow

Over perfect tests one can choose a representative of the slot arrow and
both graded changes of frame simultaneously:
the Key lemma supplies honest relay data (not only finite approximations).
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space Race Profile VertexData Baton

namespace Stile

variable {R : Roster} {S : Shape R} {l : ℕ∞} (h : S.Fits 1 l)
    (i : R.I) {A B : R.Alg}

def dress (x : S.atlas l A) : (S.profile i).VertexData (WittVector R.p A) :=
  VertexData.map (WittVector.map (core.proj ..).hom.toRingHom)
    (S.carrier h.right_pos x i)

lemma dress_map (f : A ⟶ B) (x : S.atlas l A) :
    VertexData.map (WittVector.map f.hom.toRingHom) (dress h i x) =
      dress h i ((S.atlas l).map f x) := by
  rw [dress,dress,carrier_map]
  exact congrArg (fun g : R.Coord A ⟶ B => VertexData.map
    (WittVector.map g.hom.toRingHom) (S.carrier h.right_pos x i)) (core.map_proj R.p f).symm

variable [PerfectRing A R.p]

lemma dress_steps (x : S.atlas l A) :
    (S.run h ≫ S.locate 1 i).app x = (dress h i x).steps.pt := by
  rw [run,Category.assoc, comp_app, bridge_track,locate_track]
  rfl

abbrev pathMap : (S.gd l).Map (S.turnAct 1 i).gd (S.run h ≫ S.slot 1 i) :=
  (S.runMap h).trans (S.slotMap 1 i)

abbrev Mark (a : (S.gd l).arr A) :=
  isoJet.Imprint ((uAtlas.passportDry R.p R.k R.σ (S.room 1 i)).app
    ((pathMap h i).arr.app a))

private lemma mark {a : (S.gd l).arr A} {g : Pilot R A}
    (e : Pilot.signal _ g = (S.wire h).arr.app ((S.widen h).arr.app a)) :
    Mark h i a (Gauge.map (Ghost.map (core.proj ..).hom.toRingHom)
      (emit (twistW R A (g i)))) := by
  unfold Mark
  change isoJet.Imprint ((isoJet.F ..).app
    (((S.wire h).arr.app ((S.widen h).arr.app a)) i)) _
  rw [← e]
  change isoJet.Imprint ((isoJet.F ..).app ((isoJet ..).map _
    (isoJet.wjet _ (g i)))) _
  rw [Hom.naturality]
  apply isoJet.Imprint.map
  rw [isoJet.wjet, isoJet.F_pt,emit_twistW]
  exact ⟨_, (isoJet.ofGauge_pt ..).symm⟩

abbrev foot (j : (S.profile i).Leg) : R.E :=
  ((S.profile i).word.get j).factor

abbrev window (j : (S.profile i).Leg) :=
  S.pane i (.inl j) (foot i j)

omit [PerfectRing A R.p] in
private lemma pass {U V : MatUnit R.n (Ghost R.p (R.Coord A))}
    {g b : Gauge R.n R.E (WittVector R.p (R.Coord A))}
    {e : R.E} (eq : emit g e * U = V * emit b e) :
    let π := (core.proj R.p A).hom.toRingHom
    let f := MatUnit.map (Ghost.map (p:=R.p) π) (n:=R.n)
    let g' := Gauge.map (Ghost.map π) (emit g)
    ∃ m, g' e * f U = f V * MatUnit.map (algebraMap (WittVector R.p A) _) m ∧
      ∀ u v, R.redMat e (Gauge.map JetRing.of b) u v =
        WittVector.constantCoeff (m.val u v) := by
  intro π f g'
  refine ⟨Gauge.map (WittVector.map π) b e, ?_, ?_⟩
  · change f (emit g e) * f U = f V * emit (Gauge.map (WittVector.map π) b) e
    rw [←map_mul, eq, map_mul, ←map_emit]
    rfl
  · intro u v
    change π (JetRing.residue (l:=1) zero_lt_one (JetRing.of _)) = π _
    rw [JetRing.residue_of]
    rfl

def Moves (r U V : MatUnit R.n (Ghost R.p A))
    (X : Matrix (Fin R.n) (Fin R.n) A) : Prop :=
  ∃ b, r * U = V * MatUnit.map (algebraMap (WittVector R.p A) _) b ∧
    ∀ u v, X u v = WittVector.constantCoeff (b.val u v)

/-- Ticket for an arrow of the raw groupoid. -/
lemma ticket (j : (S.profile i).Leg)
    {x y : S.atlas l A} {a} (e : (S.gd l).Edge a x y) :
    ∃ g, Mark h i a g ∧
      Moves (g (foot i j)) ((dress h i x).crown j) ((dress h i y).crown j)
        ((window i j).src.mat ((S.forgetMap h.le).arr.app a)) ∧
      Moves (g (foot i j)) ((dress h i x).heel j) ((dress h i y).heel j)
        ((window i j).dst.mat ((S.forgetMap h.le).arr.app a)) := by
  obtain ⟨g,r,t⟩ := Talon.provide (a := (S.widen h).arr.app a)
    ((S.of_carrier h.right_pos x).trans e.src.symm)
    ((S.of_carrier h.right_pos y).trans e.tgt.symm)
  have actor : ((S.forgetMap h.le).arr.app a).actor = token 1 r := by
    obtain ⟨r',x',rfl⟩ := arrow_surj h.right_pos a
    exact (lower_token ..).trans ((Talon.widen h x' r').unique t)
  refine ⟨_, mark h i t.wire, ?_, ?_⟩
  · unfold dress
    rw [← map_crown, ← map_crown]
    change Moves _ _ _ (R.redMat _ ((S.srcLead i (.inl j)).act _))
    erw [actor]
    exact pass (crown_move j (t.book.sends i))
  · unfold dress
    rw [← map_heel, ← map_heel]
    change Moves _ _ _ (R.redMat _ ((S.dstLead i (.inl j)).act _))
    erw [actor]
    exact pass (heel_move j (t.book.sends i))

end Stile
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
