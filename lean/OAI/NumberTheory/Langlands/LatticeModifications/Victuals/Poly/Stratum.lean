module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Strap
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Result
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Space.Lift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Calibration surface setup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open _root_.CategoryTheory AG Space Wall QC
open Link
variable {R : Roster} {S : Shape R} {A : R.Alg}
variable {O : Layer S} {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)

local notation "X" => w.sailModel O h

abbrev Stripe := Set (X).special.space.Pt

variable (Z : Stripe w h)

def zone := ((X).special.space.red Z).space
def sailPoint : zone w h Z ⟶ (X).space :=
  ((X).special.space.red Z).ι ≫ (X).spIncl
def plate : zone w h Z ⟶ O.space :=
  sailPoint w h Z ≫ (X).map
def viewer : zone w h Z ⟶ S.sailSpace :=
  sailPoint w h Z ≫ w.sailView O h
def seat (j : S.Panel) := panelSlot j (viewer w h Z)

variable (season : (w.sailModel O h).Season S.sailDim)
include season

lemma plate_closed [ChartedAPI R.k] (hc : IsClosed Z) :
    UniversallyClosed (plate w h Z) :=
  ((season.day.chart.red_closed hc).universallyClosed.comp
    season.climate.closed.universallyClosed).comp season.proper.universallyClosed

omit season in
private lemma sep {k : Type} [CommRing k] {U Y : Space k} [FpqcSheaf U]
    (g : U ⟶ Y)
    (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    (hg : ∀ {K : CommAlgCat.{0} k} [PerfectRing K p],
      Function.Injective (fun x : U K => g.app x))
    {K : CommAlgCat.{0} k} (hK : IsField K) :
    Function.Injective (fun x : U K => g.app x) := by
  let : Field K := hK.toField
  let L := AlgebraicClosure K
  have := ZeroCast.algebra k L p
  have := ZeroCast.charP L p
  let a : K ⟶ CommAlgCat.of k L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k K L)
  intro x y hxy
  have eq : U.map a x = U.map a y := hg ((g.naturality _ _).trans ((congrArg _ hxy).trans (g.naturality _ _).symm))
  have flat : a.hom.toRingHom.Flat := by
    change (algebraMap K L).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  let c : FlatCover K := ⟨Unit, fun _ => _, fun _ => a, fun _ => flat,
    fun _ => ⟨(), (⊥ : PrimeSpectrum L), Subsingleton.elim ..⟩⟩
  refine FpqcSheaf.eq ⟨c, ?_⟩
  rintro _ _ b
  change U.map (a ≫ b) x = U.map (a ≫ b) y
  rw [Space.map_comp, Space.map_comp, eq]

lemma seat_seen : Seen (seat w h Z) (plate w h Z) := by
  intro K hK x y he hm
  let : Field K := hK.toField
  have : Mono (X).spIncl := season.climate.closed.mono
  refine Subtype.ext (app_injective (X).spIncl ?_)
  have : FpqcSheaf (X).space := season.climate.charted.fpqcSheaf
  let g := prod.lift (X).map (w.sailView O h ≫ S.sailProj)
  refine sep g R.p ?_ hK (Prod.ext he (proj_match (viewer w h Z) x y hm))
  intro L _ x y hxy
  have hf := congrArg Prod.fst hxy
  have hs := congrArg Prod.snd hxy
  exact Prod.ext hf
    ((perfection.proj_bijective R.p).injective hs)

omit season in
lemma naked (p g : S.Panel → ℝ) :
    RealCoeff.map (EPic.forget _) (EPicR.pull
      ((X).special.gd.restrictMap ((X).special.space.red Z).ι)
      (w.billS O h p g)) =
        ∑ j, g j • RealCoeff.of (seat w h Z j).line.cls := by
  rw [Fan.Wrap.billS, Special.hrz_signed_formula _ h, map_sub, map_sub,
    map_sum, map_sum, map_sum, map_sum]
  refine (congrArg₂ (· - ·) (Finset.sum_eq_zero ?_) (Eq.refl _)).trans ?_
  · intro j _
    rw [map_smul, map_smul, EPicR.pull_cls, EPicR.cls, RealCoeff.map_of, EPic.forget_cls]
    change _ • RealCoeff.of (Line.one _).cls = _
    rw [Line.cls_one, map_zero, smul_zero]
  rw [zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, Fan.Wrap.ellS, map_neg, map_neg, smul_neg, neg_neg,
    EPicR.pull_cls, EPicR.pull_cls, EPicR.cls, RealCoeff.map_of, EPic.forget_cls]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
