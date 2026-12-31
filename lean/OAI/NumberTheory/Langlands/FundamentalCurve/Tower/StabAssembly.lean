module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Stab.FiniteCal
public import OAI.NumberTheory.Langlands.SceneAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.Conj
public import OAI.NumberTheory.Langlands.Prelim
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc
import OAI.NumberTheory.Langlands.LocPrime
import OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc.LocArch
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.SceneSupport
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PlacePt.PointRational
import OAI.NumberTheory.Langlands.SectorAPI

/-! Assembly of stabilizers. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith Stab _root_.NumberField

theorem calibrated_place {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] (x : PlacePt K) {p : Place ℚ} {g : ClosureHom ℚ p.Comp}
    (h : Calibrates K x g) (F : GField) : x.place F.base = RatLoc.place g F :=
  Place.ext fun a => by
    rw [RatLoc.place, Place.abv_ofEmb, ← x.abv_emb, LField.base_emb]
    exact h.unique (fun r => (x.rational_abv r).symm)
      (fun z hz b => by simpa only [hz] using x.abv_smul z b) _

variable {B : Base} [B.Valid] [B.R.Ambient]
    (T : Tower B) [T.Valid]
    [SceneAPI] [HaveCompact] [HaveSpectrum] [ArtinLevelAPI]
    [SlopeKit B.R] [EvalPointKit B.R]

local notation "L" => (Level.full : T.Level)

open WireSys.SubRightAct in
theorem stab_criterion (v) (e : (B.compact v).Eval) (F : GField) (t σ) :
    (∃ z : T.Z, z • (L).compactPt v e = (L).compactPt v e ∧
      z.1 = t ∧ F.proj (TimeGroup.gal T.K z) = σ) ↔
    (t,σ) ∈ (B.artin F).depthSupport e := by
  let x := (L).compactPt v e
  have n := ArtinLevelAPI.level B F
  have q := (T.proj_artin F).quotientPoints n
  obtain ⟨_,_,_,s⟩ := n.staged
  have ex : (B.artin F).D.restrictSpec e.point = (q.restrict x.pt).toPoint := by
    change _ = (B.artin F).D.sub.restrictSpec T.D.sub ((L).compactPt v e).point
    rw [(L).point_compactPt]
    exact (HaveRestricts.realize q.le e.point).symm
  rw [s.depthSupport_iff ex]
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    have e : z • x.pt = x.pt := congrArg Level.CompactPt.pt hz
    exact (q.smul z x.pt).symm.trans (congrArg _ e)
  · intro h
    obtain ⟨z,hz,he⟩ := q.stabilizer x.pt h
    have hp := Prod.mk.inj hz
    exact ⟨z,Level.CompactPt.pt_injective he,hp⟩

open RatLoc

theorem arch_loc [ArchTheory] (e : B.infinity.Eval) :
    ∃ g : ClosureHom ℚ (Place.ratEquiv.symm none).Comp,
      Calibrates T.K ((L).compactPt none e) g ∧
      ∀ F : GField, ∃ w : InfinitePlace F, place g F = w ∧
        ComplexEmbedding.IsConj w.embedding (B.conj F e) := by
  obtain ⟨g,hg⟩ := exists_conj default (B.conj · e)
    (B.conjLaw.mem · e) (fun h => B.conjLaw.res h e)
  refine ⟨g, calibrates_of_finite _ g ?_, fun F => hg F ▸ conj g F⟩
  intro F t σ
  erw [T.stab_criterion, PrimeMotion.depthSupport_eq (B.conjLaw.sees F e), ← hg]
  exact arch_support ..

theorem compat_arch [HaveStabilizers] [ArchTheory] (e : B.infinity.Eval) (F : GField) :
    ∃ w : InfinitePlace F, ((L).compactPt none e).asPlacePt.place F.base = w ∧
      ComplexEmbedding.IsConj w.embedding (B.conj F e) := by
  obtain ⟨_,p,h⟩ := T.arch_loc e
  rw [calibrated_place _ p F]
  exact h F

variable [PrelimTheory] [B.R.Grouping] [B.R.GroupingEval]

theorem prime_loc (p) (e : (B.prime p).Eval) :
    ∃ g : ClosureHom ℚ (Place.ratEquiv.symm (some p)).Comp,
      Calibrates T.K ((L).compactPt (some p) e) g ∧ ∀ F, place g F = B.sector p e F := by
  let v := Place.ratEquiv.symm (some p)
  let w (F : GField) := (B.sector p e F).toPlace
  have base (F) : (w F).restrict (algebraMap ℚ F.Carrier) = v := by
    change (.finite _ : Place ℚ) = Place.ratEquiv.symm _
    rw [Equiv.eq_symm_apply, Place.ratEquiv_finite, FinPlace.p_restrict,
      B.p_sector]
  obtain ⟨g,hg⟩ := exists_place v w base fun h =>
    congrArg Place.finite (B.restrict_sector p e h)
  refine ⟨g, calibrates_of_finite _ g ?_, hg⟩
  intro F t σ
  have s := (ArtinLevelAPI.level B F).staged.contact
  erw [T.stab_criterion, PrimeMotion.depthSupport_eq
    (fun _ hb => B.prelim.prime_depth F p e (s.cone hb))]
  exact prime_support (FinPlace.ratEquiv.symm p) g F _ (hg F) t σ

theorem compat_prime [HaveStabilizers] (p : Nat.Primes) (e : (B.prime p).Eval) (F : GField) :
    ((L).compactPt (some p) e).asPlacePt.place F.base = B.sector p e F := by
  obtain ⟨_,cal,h⟩ := T.prime_loc p e
  exact (calibrated_place _ cal F).trans (h F)

theorem exists_labels [ArchTheory] :
    ∃ l : PlaceLabels T.K (L).CompactPt, l.Projects := by
  apply Rational.produces (r := fun x => Place.ratEquiv.symm x.label)
  exact {
    surj := Place.ratEquiv.symm.surjective.comp Level.CompactPt.label_surjective
    orbit x y := Place.ratEquiv.symm.injective.eq_iff.trans (x.label_eq y)
    openOrbit x := x.isOpenMap_orbit
    compact p := by
      simp only [Equiv.symm_apply_eq]
      exact Level.CompactPt.isCompact_label _
    loc x := by
      have he := x.compactPt_eval
      generalize x.eval = e at he
      generalize x.label = v at *
      subst x
      cases v with
      | none => exact (T.arch_loc e).imp (fun _ => And.left)
      | some p => exact (T.prime_loc p e).imp (fun _ => And.left)
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
