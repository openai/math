module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Cross
public import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip

/-!
# Graded commutativity for external products
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Betti

variable {R : Type} [CommRing R]
  {I : Type*} [Category* I] [CartesianMonoidalCategory I] [BraidedCategory I]

lemma SS.cross_commUpTo (K : I ⥤ SSet.{0}) : (SS.cross K R).CommUpTo :=
  Cx.PairingF.cross_commUpTo _
    (SS.viaCupFlip K (AddMonoidHom.mul : R →+ R →+ R) _ mul_comm)

lemma cross_commUpTo (K : I ⥤ TopCat.{0}) : (cross K R).CommUpTo :=
  SS.cross_commUpTo _

variable {i j k l m ij kl ik jl : ℤ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma cupH_interchange (a : i+j=ij) (b : k+l=kl) (c : ij+kl=m) (d : i+k=ik) (e : j+l=jl)
    (x : cohom R X i) (y : cohom R X j) (z : cohom R X k) (w : cohom R X l) :
    cupH c (cupH a x y) (cupH b z w) =
      Cx.sign (j*k) • cupH (by omega) (cupH d x z) (cupH e y w) := by
  rw [cupH_assoc a rfl c, ← cupH_assoc (show j+k=j+k from rfl) b _, cupH_comm _ y z,
    map_zsmul, LinearMap.smul_apply, map_zsmul, cupH_assoc _ e, ← cupH_assoc d]
  omega

lemma cupH_extCupH (a : i+j=ij) (b : k+l=kl) (c : ij+kl=m) (d : i+k=ik) (e : j+l=jl)
    (x : cohom R X i) (y : cohom R Y j) (z : cohom R X k) (w : cohom R Y l) :
    cupH c (extCupH a x y) (extCupH b z w) =
      Cx.sign (j*k) • extCupH (by omega) (cupH d x z) (cupH e y w) := by
  rw [extCupH_eq, extCupH_eq, extCupH_eq, pullH_cupH, pullH_cupH, cupH_interchange a b c d e]

lemma prodComm_extCupH (h : i+j=k) (x : cohom R X i) (y : cohom R Y j) :
    pullH R (Homeomorph.prodComm Y X) k (extCupH h x y) =
      Cx.sign (i*j) • extCupH (by omega) y x := by
  change pullH R (ContinuousMap.snd.prodMk .fst) k (extCupH h x y) = _
  rw [prodMk_extCupH, cupH_comm, extCupH_eq]

end OAI.NumberTheory.Transcendence.Betti
