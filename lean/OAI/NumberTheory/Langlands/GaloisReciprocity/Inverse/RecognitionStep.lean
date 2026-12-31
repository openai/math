module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Recognition
public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.GlobalOps
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Recognize
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-!
# Recognition, assuming geometricity from height
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open FRep GlobalLanglandsGroup _root_.Filter

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [HasLoc K] [HasCoeff K] [ParamCorr K] [IsobarSatake]
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}

private lemma isobar {T : Isobar ℚ} {X : FRep (QpBar p) (AbsGal ℚ)}
    (h : Satake ι X (T.globalParam K (.id ℚ))) :
    IsobarMatch ι X 0 T := by
  filter_upwards [isobar_satake_global K (.id ℚ) T, h] with v hr hs
  exact hr.trans (hs.trans (by simp [normalizedRoots]))

variable [PeriodRings] [GeoAPI] [Corr K] [Weak K] [SatakeAPI K] [LiftAPI K]

include K in
private lemma pair (X : FRep (QpBar p) (AbsGal ℚ))
    (hg : X.Geometric) (hw : X.HasWeight ι 0) :
    ∃ T, IsobarMatch ι X 0 T ∧ Pairing ι T X := by
  induction X using ses_induction with
  | zero X hd =>
    have hz : IsobarMatch ι X 0 0 := Eventually.of_forall (fun v => by
      have h := X.iso_zero_iff.mpr hd
      simp [normalizedRoots, gFrobRoots, h.roots])
    exact ⟨0, hz, 0, rfl, (X.factors_eq_zero.mpr hd).symm, by simp⟩
  | step A X Y e hs ih =>
    obtain ⟨ha, hy⟩ := e.geometric hg
    obtain ⟨hwa, hwy⟩ := e.hasWeight_iff.mp hw
    obtain ⟨U, hU, m, h1, h2, h3⟩ := ih hy hwy
    have l := Weak.lift K (.id ℚ) ι ha
    have hu := (l.satake.hasWeight_iff 0).mpr hwa
    simp at hu
    obtain ⟨V, h⟩ := Isobar.exists_globalParam hu
    have hV : IsobarMatch ι A 0 V := isobar K (h.symm ▸ l.satake)
    obtain ⟨σ, rfl⟩ := (Isobar.hasCoefficient h).cuspidal.mpr (l.simple_iff.mpr hs)
    have ht' : IsobarMatch ι X 0 ({σ} + U) := by
      filter_upwards [hU, hV] with v hv hv'
      rw [Isobar.satake_add, hv, hv']
      simp [normalizedRoots, gFrobRoots, e.roots]
    refine ⟨_, ht', ?_⟩
    refine ⟨(σ, A.irr hs) ::ₘ m, by rw [Multiset.map_cons, h1, Multiset.singleton_add],
      by rw [Multiset.map_cons, h2, e.factors, hs.factors, Multiset.singleton_add], ?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · have ei : (A.irr hs).out.Iso A := A.out_cl
      refine ⟨ei.geometric_iff.mpr ha, ei.hasWeight_iff.mpr hwa, ?_⟩
      simpa [IsobarMatch, normalizedRoots, gFrobRoots, ei.roots] using hV
    · exact h3 z hz

variable [Stabilizers K] [WeakCorr K] [LocSM1 K] [PNT.FrobeniusDensity]

include K in
theorem recognitionStep (hc : Capture) : Recognition := by
  intro p _ ι T f hf hm hctrl
  let e := ClosureHom.id ℚ
  let P := T.dual.globalParam K e
  have hu : P.Unitary := T.dual.unitary ..
  have hr : ∀ᶠ v in cofinite, ∀ n : ℕ, 0 < n →
      P.char (aFrob K e v ^ n) = ι (f (v.aFrob ^ n)) := by
    filter_upwards [hm, isobar_satake_global K e T] with v hv hs n hn
    rw [hv n hn, hs]
    unfold P Param.gFrobRoots
    rw [← Param.sum_roots, Param.roots_pow, Isobar.globalParam_dual, Param.roots_dual_eq]
    rfl
  obtain ⟨X, hg, hss, hs, he⟩ := recognize_powers hf (hc hf hctrl) hr
  have hw : X.HasWeight ι 0 := (hs.hasWeight_iff 0).mp (by simpa)
  have ht : IsobarMatch ι X 0 T.dual := isobar K hs
  obtain ⟨J, hj, hp⟩ := pair K X hg hw
  obtain rfl := hj.unique_of_sm1 K e ht
  exact ⟨X, hg, hss, he, hw, ht, hp, fun _ h h' =>
    (h.iso_iff_char_eq hss).mpr (h'.trans he.symm)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
