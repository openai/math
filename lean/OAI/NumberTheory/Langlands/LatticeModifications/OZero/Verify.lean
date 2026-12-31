module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Stamps
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.Acoustic.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.TailInvariant
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Cover

/-!
# Putting the reader criteria together
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Duration Supply Filter ArithmeticIntersections Arith PressureRoots

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
  {B : Base} [B.Valid] [SlopeTensor B.R]
  {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} [(B.prime p).Central]
  (l : S.Scope p) (y : ℕ → S.QuakeShape)
  (f : Festival B P R) (e : EncoreSeat (B.prime p))

lemma verify [HaveTrajectory] [HaveLocale] [ShellAPI]
    (hf : f.Headliner) (rank : (vox f e).RankLaw)
    (cards : Postcards l)
    (station : ∀ {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges},
      r.Valid U A → Acoustic.stationLaw f r A U ∧ Stamps f e r A U) :
    Reader (inscription f e l y) := by
  have hv : (inscription f e l y).Valid := by
    intro I U T t z A h
    exact stamp_matches f e A U T t z (station h).2
  refine ⟨hv, hv.counted rank ?_, ?_, ?_⟩
  · intro I U r A h n
    filter_upwards [(station h).1 0 n] with i hi x hx j
    exact ((hi.2 x hx j.1 j.2).pitched e.s.e).taut
  · intro I U r A h
    have choir : (vox f e).choir.Valid := (hf.ready p).calibrated.choir e.s.e
    filter_upwards [(station h).1 0 0] with i hi x u hx
    symm
    apply r.cut_inFilm choir _ _ _ hi.1
    refine ⟨fun z => ⟨fun _ => ?_⟩, hx.offset⟩
    obtain ⟨j,w,eq⟩ := hx.slot z
    exact ⟨(1,j,w), rfl, by rw [eq]; rfl⟩
  · intro I U r A h b
    exact reanchors_valid l.geometry_OK cards b h

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
