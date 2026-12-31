module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aligned

/-!
# Measurement API
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory Filter

class PlateauAPI (R : Roster) : Prop extends Deck.PlayAPI R where
  deck {S : Shape R} {O : Layer S} {T} {M : Model O T} : M.Valid → M.deck.Valid

  plateau {S : Shape R} {O : Layer S} {T} {M : Model O T} :
    M.Nice →
    ∀ {D} (r : Reading D O) {F : FieldOver R.toGround} {t : unitBall F.K},
      0 < -Real.log ‖t‖ → ∀ e,
        ∀ᶠ δ in atTop, ∀ p p' : Pilot S F, Pilot.Aligned δ p p' →
          ∀ d, M.measure r t p d e = M.measure r t p' d e

  invariant {S : Shape R} {A : Ordnance S} {O : Layer S} {M : Model O A.T} :
    M.Nice → M.Loose A.N →
    ∀ {D} (r : Reading D O) {F : FieldOver R.toGround} {t : unitBall F.K} {C : Scene S F}
      (h : A.Active C t) (p : Pilot S F) {a : S.Actor ⊤ F.ring}
      (ha : a.Fits h.q) d,
      M.measure r t (p.act ha h.red_q) d = M.measure r t p d


  park {S : Shape R} {O : Layer S} {σ : Type} [Finite σ] {Y : Deck O σ}
    (hy : Y.Valid) {D} (r : Reading D O) {F : FieldOver R.toGround} {t : unitBall F.K}
    (ht : 0 < -Real.log ‖t‖) :
    ∀ᶠ δ in atTop, ∀ p p' : Pilot S F, Pilot.Aligned δ p p' →
      ∀ d (w w' : F.Vec σ), (∀ i, ‖(w i : F.K) - w' i‖ ≤ Real.exp (-δ)) →
        ∀ x x', Y.Arrived r t d p w x → Y.Arrived r t d p' w' x' →
          Y.space.map F.red x = Y.space.map F.red x'

variable {R : Roster} {S : Shape R} [PlateauAPI R] {F : FieldOver R.toGround} {t : unitBall F.K}
  {D : Setting R} {O : Layer S} {A : Ordnance S}


lemma Model.Valid.arrives {T} {M : Model O T} (hv : M.Valid) (r : Reading D O)
    (ht : 0 < -Real.log ‖t‖) p d : ∃! x, M.Arrived r t p d x := by
  obtain ⟨x,hx,u⟩ := (Deck.PlayAPI.unique (PlateauAPI.deck hv) r ht d p
    (fun i => i.elim))
  exact ⟨x,hx.layer,fun _ h => u _ ⟨h,fun i => i.elim⟩⟩


lemma Ordnance.Active.calibrated {C : Scene S F} (h : A.Active C t) (X : A.Rig) :
    X.M.Calibrated X.r t C where
  pos := h.depth.symm ▸ A.positive
  unique := X.nice.toValid.arrives _ (h.depth.symm ▸ A.positive)
  reads x d := by
    obtain ⟨y,rfl⟩ := Scene.strings_surjective x
    have hm : X.M.Reads X.r t y.strings d (X.M.measure X.r t y.pilot d) := by
      intro z e
      obtain ⟨a,ha,k⟩ := Scene.Framed.pilot_eq_of_strings h.at_q h.red_q e.symm
      rw [← k]
      exact PlateauAPI.invariant X.nice X.loose X.r h y.pilot ha d
    rw [Model.read_eq hm]
    exact hm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
