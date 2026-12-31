module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Breakdown
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.TranslatesFar
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Signed
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Witness
import OAI.NumberTheory.Langlands.TranslatesOps
import OAI.NumberTheory.Langlands.FRep.PiCopies
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Applying the rational core
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

open FRep

private lemma rat_all (f : FinPlace ℚ → QpBar p) : (Track.all f).S = Set.univ := by
  ext v
  exact iff_of_true (by change v.q = _; simp) trivial

variable [PeriodRings] [GeoAPI]

theorem Signal.embeds {a : Track p F} {X Y : FRep (QpBar p) (AbsGal K)}
    (s : Signal a X) (e : Y.Embeds X) : Signal a Y :=
  s.transfer (fun g => g.of_embeds e) fun g eff τ i hi =>
    eff τ i (Multiset.mem_of_le (e.isSubquotient.ht_le g τ) hi)

variable [CoreTheorem] [FarTheorem]
  {f : AbsGal ℚ → QpBar p} {X : FRep (QpBar p) (AbsGal ℚ)}

omit [FarTheorem] in
private theorem height (w : Witness f X) (fin : X.FinitelyRamified)
    (h : HeightCondition (fun v => f v.aFrob) (primeDensityPlaces ℚ)) :
    X.Geometric ∧ (BoundedDen (fun v => f v.aFrob) (primeDensityPlaces ℚ) → X.Effective) := by
  have orig := h
  obtain ⟨E,fd,A,ha⟩ := h
  obtain ⟨c,eq,i,le⟩ := w E fd
  have small : c.Small := by
    refine ⟨by rwa [eq],?_⟩
    rw [eq]
    exact ha.mono fun _ h => le h.1
  rw [←eq, ← i.geometric_iff, Effective, ← i.ht]
  have r := i.finitelyRamified_iff.mpr fin
  exact ⟨CoreTheorem.geometric _ r small, CoreTheorem.effective _ r small⟩

private theorem signal (w : Witness f X) (fin : X.FinitelyRamified) :
    Signal (Track.all fun v => f v.aFrob) X := by
  constructor
  · rw [Track.all_density]
    exact fun h => (height w fin h).1
  · rw [Track.all_density]
    exact fun h => (height w fin h).2
  · rw [Track.Separated,rat_all]
    change _ → Separation (fun v => f v.aFrob) _
    obtain ⟨c,eq,i,-⟩ := w ⊥ inferInstance
    rw [←eq, ← i.geometric_iff]
    exact FarTheorem.separation _ (i.finitelyRamified_iff.mpr fin)

theorem rational {I : Type} [Fintype I] {c : Chorus (QpBar p) (AbsGal ℚ) I}
    (h : Clear c) (i : I) : Signal (listen c) (c.V i) := by
  have : Nonempty I := ⟨i⟩
  have full : c.Full :=
    ⟨span_range_simple _ h.simple h.distinct,fun j => (h.simple j).dim_pos,h.ne⟩
  refine (signal (witness_chorus full h.cont) ?_).embeds
    (embeds_of_pi_copies full.dim_pos (Iso.refl _) i)
  exact finitelyRamified_pi_iff.mpr fun j =>
    finitelyRamified_pi_iff.mpr fun _ => h.fin _

private theorem translate (h : FrobeniusFunction f) :
    Signal (Track.all fun v => f v.aFrob) (translateRep h.finite) := by
  by_cases ne : f ≠ 0
  · exact signal (witness_translate h ne) h.finitelyRamified
  simp only [ne_eq,not_not] at ne
  subst f
  have i : (translateRep h.finite).Iso 0 := by
    rw [iso_zero_iff]
    change Module.finrank (QpBar p) (translateSpan (0 : AbsGal ℚ → QpBar p)) = 0
    rw [translateSpan_zero]; simp
  refine Signal.embeds (X:=0) ?_ i.embeds
  exact ⟨fun _ => geometric_zero, fun _ _ τ j => by simp [ht_zero],
    fun h => (h geometric_zero).elim⟩

theorem rational_translates : TranslatesTheorem where
  geometric hf h := (translate hf).geom (by rw [Track.all_density]; exact h)

theorem rational_far : TranslatesFar where
  separation hf h := by
    have := (translate hf).far h
    rw [Track.Separated,rat_all] at this
    exact this

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
