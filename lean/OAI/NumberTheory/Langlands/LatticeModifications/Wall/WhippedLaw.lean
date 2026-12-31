module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Westerly
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Whipped
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarRed

/-!
# Seam compatibility
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Shape AG Filter
open scoped Ultra

section

variable {G : Ground} {F : FieldOver G} {I : Type} {Δ : UFrame I} (P : TwoStage F Δ)

lemma cream_rep (X : Space G.k) (x : X P.creamAlg) :
    Δ.Rep (X.map P.wH (X.map P.sieve x)) (fun i => X.map (P.spoon i) x) := by
  let d := UFrame.family P.spoon
  have e : d ≫ Δ.ult F.osc.bar = P.sieve ≫ P.wH := by
    ext y
    exact (P.meld_generic y).symm
  exact ⟨X.map d x,
    by rw [← X.map_comp, e, X.map_comp],
    .of_forall fun i => by rw [← X.map_comp,UFrame.family_proj]⟩

lemma crock_stdW : P.crock ≫ P.sieve = P.stdW := by
  ext x
  exact P.meld_constantCream x

end

namespace Deck.Chart.Slide

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}

  (s : j.Slide ct Δ U δ) (P : TwoStage F Δ) (g : s.Route)

lemma tunnel hv : b.Tunnel P s.β hv (g.seam P) := by
  cases g with
  | off h => exact b.tunnel_off P _ _ h
  | focus w hw h => exact b.tunnel_focus P _ _ h _

lemma whipped [ReadingAPI] (f : I → C.Framed) (h : ∀ᶠ i in Δ.f, (s.x i).Mate (s.z i) (f i)) :
    s.Seamed P g f := by
  obtain ⟨a,ha,e,t⟩ := Arc.whipped P s.pos s.short
    (h.mono fun _ k => ⟨k.strings,k.agrees⟩) (s.tunnel P g _)
  let x : S.dresser O.level P.creamAlg := ⟨_,_,ha.lower le_top⟩
  refine ⟨_,_,?_,?_,cream_rep P _ x,?_⟩
  · filter_upwards [h,t] with i hi ti
    obtain ⟨m,fm,u⟩ := ti
    exact ⟨⟨(S.inputs.map_comp P.crock (P.spoon i) ct.q).symm,m,fm,u _⟩,
      b.collar_badge _ _ (half_pos s.pos) hi.agrees⟩
  · rw [← crock_stdW,S.inputs.map_comp]
    rfl
  · change Actor.map _ (Actor.map _ (Actor.lower _ a)) = _
    rw [← Actor.lower_map, ← Actor.lower_map]
    exact congrArg _ e

end Deck.Chart.Slide

public theorem whippedLaw [ReadingAPI] : SeamLaw where
  seamed s P g := s.whipped P g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
