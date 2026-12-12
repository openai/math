module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTray
public import OAI.NumberTheory.Transcendence.Deep.Absolute.UEtale
import Mathlib.RingTheory.Etale.Field
import OAI.NumberTheory.Transcendence.Arith.Local.UnramEtale

/-!
Invariance of the arithmetic tray under unramified base change,
and of stalks of U under passage from ℤp to the generic base field.
-/

public section

namespace OAI.NumberTheory.Transcendence

lemma Tray.U.etale
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyEtale R S]
    {L : ℕ∞} (hL : L ≠ ⊤)
    {P : PLRing} {f : (basic R).res.Hom P} {g : (basic S).res.Hom P}
    (h : (PLRing.Hom.id P).comp f = g.comp (basicMap (algebraMap R S)).res) :
    (map (le_refl L) _ _ h).IsIso :=
  isIso_etale hL h _ (map_base _ _ _ h) (map_residue _ _ _ h)
    (map_x _ _ _ h) (map_m _ _ _ h)

lemma PDBase.Valid.etale
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyEtale R S]
    {L : ℕ∞} (hL : L ≠ ⊤)
    {P : PLRing} {c : (Prelog.units R).bundle.Hom P} {c' : (Prelog.units S).bundle.Hom P}
    {hc : (basic R).Valid c} {hc' : (basic S).Valid c'}
    {h : (PLRing.Hom.id P).comp c =
      c'.comp (Prelog.unitsMap (algebraMap R S)).bundle} :
    (hc.map hc' (le_refl L) (PDBase.basic_map (algebraMap R S)) _ h).IsIso :=
  Tray.U.etale (R := R) (S := S) hL (hc.square hc' (PDBase.basic_map _) h)

namespace Deep.Period

open Arith.Local

variable (p : ℕ) [Fact p.Prime]

lemma etale : Algebra.FormallyEtale ℤ_[p] (Qpbar p) := by
  let : Algebra.FormallyEtale ℤ_[p] ℚ_[p] :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℤ_[p])
  let : Algebra.FormallyEtale ℚ_[p] (Qpbar p) := Algebra.FormallyEtale.of_isSeparable ..
  exact Algebra.FormallyEtale.comp _ ℚ_[p] _

lemma toW_isIso (L : ℕ) : (toW p L).IsIso := by
  intro X x
  unfold toW PLRingCoeffs.Chart.UBmap
  erw [PLRingCoeffs.Chart.Valid.map_app, PLRingSh.Chart.Valid.map_app]
  exact PDBase.Valid.etale (by simp)

lemma loc_isIso (L : ℕ) : (loc p L).IsIso := by
  let := etale p
  intro X x
  unfold loc PLRingCoeffs.Chart.UBmap
  erw [PLRingCoeffs.Chart.Valid.map_app, PLRingSh.Chart.Valid.map_app]
  exact PDBase.Valid.etale (by simp)

end Deep.Period
end OAI.NumberTheory.Transcendence
