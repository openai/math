module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels

/-!
# Zariski steering
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

lemma taxi_routes (m : ℕ∞) :
    ZarSurj (prod.lift (R.taxi m).src (R.taxi m).tgt) := by
  rintro A ⟨x,y⟩
  apply (ZLocal.all (fun i =>
    isoJet.ends_zarSurj (l:=m) (x i,y i))).mono
  intro B φ e
  choose a ha using e
  exact ⟨a,Prod.ext (funext fun i => congrArg Prod.fst (ha i))
    (funext fun i => congrArg Prod.snd (ha i))⟩

lemma seat_routes (m : ℕ∞) :
    ZarSurj (pb.fst (S.traffic m).tgt (S.seat m) ≫ (S.traffic m).src) := by
  intro A x
  apply (taxi_routes (S.throttle m) ((S.foot m).app x,R.standard.app ())).mono
  rintro B φ ⟨a,e⟩
  let y := (S.uTrim m).map φ x
  have b : (R.taxi _).src.app a = (S.foot m).app y :=
    (congrArg Prod.fst e).trans ((S.foot m).naturality φ x).symm
  let z : S.trim m B := ⟨((S.steer m).act a y b,()),
    ((S.steer m).app_act ..).trans ((congrArg Prod.snd e).trans
      (R.standard.naturality φ ()).symm)⟩
  exact ⟨⟨(⟨(a,y),b⟩,z),rfl⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
