module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Shard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Gale
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.License
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Eventually

/-!
# Still center
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

open Sampling Deck
variable [ChartDimAPI R.k]
variable {X} {w : Floe X} {b : Bridge X} {t : b.deck.special.gd.Pixel}
variable (a : Crystal b w t)
include a

lemma Crystal.zero [IsDomain A] (x : ice X A) (hx : point x ⊥ ∈ t.set) :
    (vec X).app ((melt X).app x) = fun _ => 0 := by
  have m := (mem_red_iff (S:=t.set) x).mpr (fun q =>
    (((PrimeSpectrum.le_iff_specializes _ q).mp bot_le).map (continuous_point x)).mem_closed t.closed hx)
  have e : w.gp.app ((snowProj X).app x) = x :=
    congrArg (fun f : t.space ⟶ _ => Hom.app f ⟨x,m⟩) a.clear
  rw [← e]; rfl

lemma Crystal.still : StillCenter t :=
  fun _ h => congrFun (a.zero _ h)

lemma Crystal.shelter {f' : Fan S} {e : Season f' F}
    (ct : b.deck.Activation X.r e.C) :
    Sheltered ct t := by
  intro K T bg mem j U δ h
  refine j.short_vec ct U h (congrFun (a.zero bg.main.pt ?_))
  change point (b.deck.special.space.map (K.regGen _) bg.main.pt) ⊥ ∈ _ at mem
  have e : primeMap (K.regGen T) ⊥ = ⊥ := by
    ext x; change x.val = 0 ↔ x = 0; exact ⟨fun h => Subtype.ext h, by rintro rfl; rfl⟩
  erw [point_map,e] at mem
  exact mem

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
