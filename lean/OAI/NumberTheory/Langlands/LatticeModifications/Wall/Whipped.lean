module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Arc.Buttonhole
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage.CreamWitt

/-!
# Assembling seam actors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped Ultra
open Filter _root_.CategoryTheory Shape _root_.OAI.NumberTheory.Langlands.Witt

namespace TwoStage

section

variable {I : Type} {Δ : UFrame I} {G : Ground} {F : FieldOver G} (Z : TwoStage F Δ)

abbrev creamAlg : G.Alg := CommAlgCat.of G.k Z.cream
instance : PerfectRing Z.creamAlg G.p := inferInstanceAs (PerfectRing Z.cream _)

abbrev crock : F.ring ⟶ Z.creamAlg := CommAlgCat.ofHom Z.constantCream

abbrev spoon (i : I) : Z.creamAlg ⟶ F.osc.bar := CommAlgCat.ofHom (Z.stir i)

lemma crock_spoon (i) : Z.crock ≫ Z.spoon i = F.admitBar := rfl

abbrev sieve : Z.creamAlg ⟶ CommAlgCat.of G.k Z.W := CommAlgCat.ofHom Z.meld

abbrev taste : Z.creamAlg ⟶ CommAlgCat.of G.k Z.κ := Z.sieve ≫ CommAlgCat.ofHom Z.spec

end

variable {I : Type} {Δ : UFrame I} {R : Roster} {S : Shape R}
  {F : FieldOver R.toGround} (Z : TwoStage F Δ)

lemma spoonJoint {x y} (h : ∀ i, R.jetMap ⊤ (Z.spoon i) x = R.jetMap ⊤ (Z.spoon i) y) :
    x = y := by
  apply unjet_bijective.1
  refine Z.stirW_joint fun i => ?_
  exact (R.map_unjet (Z.spoon i) _).trans (by rw [h]; exact (R.map_unjet ..).symm)

lemma fit_whip {a : S.Actor ⊤ Z.creamAlg} {q : S.inputs F.ring}
    (h : ∀ i, (Actor.map (Z.spoon i) a).Fits (S.inputs.map F.admitBar q)) :
    a.Fits (S.inputs.map Z.crock q) := by
  refine Changes.fit_joint _ Z.spoonJoint fun i => ?_
  have e : (fun j => R.jetMap ⊤ (Z.spoon i) (S.tags ⊤ (S.inputs.map Z.crock q) j)) =
      S.tags ⊤ (S.inputs.map F.admitBar q) := by
    rw [← Z.crock_spoon i, S.inputs.map_comp]
    exact funext fun _ => R.map_tag ⊤ (Z.spoon i) _
  rw [e]
  exact h i

end TwoStage

lemma Shape.Actor.uncast_changeWB {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    (a : S.Changes F.osc.WB) :
    uncast (changeWB ⊤ a) = Changes.map WB.witt a := by
  rw [changeWB, lower_refl]
  exact congrArg (Changes.map · a)
    (show (R.unjet _).comp (castWB R F) = WB.witt from RingHom.ext (unjet_castWB R F))

namespace Deck.Chart.Arc

open AlgebraicGeometry.Langlands

open Scene

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b}
  {F : FieldOver R.toGround} {C : Scene S F}
  {W : Setting R} {r : Reading W O} {ct : Y.Activation r C}
  {δ : ℝ}

variable {I : Type} {Δ : UFrame I}
  {x : I → j.Arc ct U δ} {z : (i : I) → (x i).Spot} {f : I → C.Framed}
  (Z : TwoStage F Δ)

lemma whipped [ReadingAPI]
    (hd : 0 < δ) (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Δ.f, LegsBound (x i).Γ U ε)
    (hm : ∀ᶠ i in Δ.f,
      (f i).strings = (x i).path.strings (z i) ∧
      (Tune.ofFramed (f i)).mer.Agrees
        (b.backdrop.localTune ((x i).Γ.branch (z i))).mer (δ/2))
    {s : S.Actor ⊤ (CommAlgCat.of R.k Z.W)}
    (ht : b.Tunnel Z (fun i => (x i).Γ.branch (z i))
      (fun i => Backdrop.validBranch (x i).sub _ _) s) :
    ∃ a : S.Actor ⊤ Z.creamAlg,
      a.Fits (S.inputs.map Z.crock ct.q) ∧
      Actor.map (CommAlgCat.ofHom Z.spec) (Actor.map Z.sieve a) =
        Actor.map (CommAlgCat.ofHom Z.spec) s ∧
      ∀ᶠ i in Δ.f, ∃ m, ((x i).path.evalTune (z i)).Transfer
        (Tune.ofFramed (f i)).mer m ∧
        ∀ l, Actor.map (Z.spoon i) (Actor.lower le_top a) = changeWB l m := by
  obtain ⟨m,c,hf,h,p⟩ := buttonhole_sequence hd hs hm
  obtain ⟨y,hy⟩ := Z.stir_change m (fun ε e => (p ε e).mono fun _ => And.left)
  obtain ⟨w,hw⟩ := Z.stir_change c (fun ε e => (p ε e).mono fun _ => And.right)
  have sw : Changes.map Z.meldW w = Actor.uncast s :=
    Z.meld_change_eq (a := fun i => (x i).actorShadow (z i))
      (h.mono fun i hi => (hw i).trans hi.1.shadow) ht
  obtain ⟨a,rfl⟩ := (Actor.uncast_bijective (A := Z.creamAlg)).2 y
  have e (i) : Actor.map (Z.spoon i) a = changeWB ⊤ (m i) := by
    apply Actor.uncast_bijective.1
    rw [Actor.uncast_map, Actor.uncast_changeWB]
    exact hy i
  refine ⟨a,Z.fit_whip (fun i => by rw [e]; exact hf i),?_,?_⟩
  · have : PerfectRing (CommAlgCat.of R.k Z.κ) R.p :=
      inferInstanceAs (PerfectRing Z.κ _)
    apply Actor.uncast_bijective.1
    rw [Actor.uncast_map, Actor.uncast_map, Actor.uncast_map, ← sw]
    exact Z.meld_change_spec (show 0 < δ/4 by positivity)
      (h.mono fun i hi => ⟨_,_,hy i,hw i,hi.2⟩)
  · refine h.mono fun i hi => ⟨_,hi.1.transfer, fun l => ?_⟩
    rw [← Actor.lower_map, e, changeWB, Actor.lower_lower]
    rfl

end Deck.Chart.Arc
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
