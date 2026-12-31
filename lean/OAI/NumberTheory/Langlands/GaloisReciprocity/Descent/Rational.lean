module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Claim
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Returns
public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ProjectionOps
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Pointwise Satake matches and the rational hypothesis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

/-!
## Passing pointwise Satake matches back and forth

A Satake match at a particular good finite place means, at the raw parameter
level, that the finite localization is unramified and the raw multisets agree.
Here we cross the isobar boundary, accounting for normalization.
-/

open _root_.NumberField _root_.Filter GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X : FRep (QpBar p) (AbsGal F)} {w : ℤ}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F} {P : Param (ZF K e)}

section

lemma eventually_eligible [PeriodRings] (hg : X.Geometric) :
    ∀ᶠ v in cofinite, Eligible X v := by
  let f := algebraMap ℚ F
  apply (FRep.eventually_over f _).mp
  filter_upwards [FinPlace.almost_every_unram f,
    (FRep.eventually_over f X.Good).mpr hg.eventually_good] with v h h' u hu
  subst v
  exact ⟨h, h'⟩

variable [HasCoeff K] [ParamCorr K] [IsobarSatake] [LocCompatible K]
  {n : ℕ} [NeZero n] {π : UCusp F n}

lemma matches_iff (v : FinPlace F)
    (h : (Isobar.of π).globalParam K e = P.twist ((w : ℂ) / 2)) :
    Matches ι X w π v ↔ MatchAt ι X P v := by
  let I := Isobar.of π
  calc
    _ ↔ I.Unramified v ∧ I.satake v = normalizedRoots ι X w v := by simp [I, Matches]
    _ ↔ I.Unramified v ∧
          (I.globalParam K e).gFrobRoots v = normalizedRoots ι X w v := by
      apply and_congr_right
      intro hu
      rw [IsobarSatake.satake _ _ hu, ParamCorr.params K e, Param.gFrobRoots_eq]
      rfl
    _ ↔ _ := by
      apply and_congr
      · rw [IsobarSatake.iff_unramified, ParamCorr.params K e]
        change ((I.globalParam K e).locFin v).Unramified ↔ _
        rw [h, Param.locFin_twist, Param.unramified_twist]
      · rw [h, Param.gFrobRoots_twist]
        let c := Complex.exp (((w : ℂ) / 2) * (↑(-Real.log v.q) : ℂ))
        have ec : (v.q : ℂ) ^ (-(w : ℂ) / 2) = c := by
          have h0 : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
          unfold c
          rw [Complex.cpow_def_of_ne_zero h0, Complex.ofReal_neg,
            Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
          congr 1; ring
        have en : normalizedRoots ι X w v = ((X.gFrobRoots v).map ι).map (c * ·) := by
          simp [normalizedRoots, ec]
        rw [en]
        exact (Multiset.map_injective (mul_right_injective₀ (Complex.exp_ne_zero _))).eq_iff

variable [Corr K]

variable (ι X w K e) in
lemma of_cusp (π : UCusp F n) :
    ∃ P : Param (ZF K e), P.Simple ∧ ∀ v, Matches ι X w π v → MatchAt ι X P v := by
  let P := ((Isobar.of π).globalParam K e).twist (-((w : ℂ) / 2))
  have eP : (Isobar.of π).globalParam K e = P.twist ((w : ℂ) / 2) := by simp [P]
  refine ⟨P, ?_, fun v => (matches_iff v eP).mp⟩
  simpa using (Isobar.hasCoefficient eP).cuspidal.mp (by simp)

omit [IsobarSatake] in
private lemma of_eventually (h : ∀ᶠ v in cofinite, Matches ι X w π v) :
    IsobarMatch ι X w (Isobar.of π) :=
  h.mono fun v hv => by simpa using hv.2

lemma to_matches [SatakeAPI K] [LocSM1 K]
    (hd : X.dim = n) (hw : X.HasWeight ι w) (hs : P.Simple)
    {U : FinPlace F → Prop} (hf : ∀ᶠ v in cofinite, U v)
    (h : ∀ v, U v → MatchAt ι X P v) :
    ∃ π : UCusp F n, (∀ v, U v → Matches ι X w π v) ∧
      (∀ᶠ v in cofinite, Matches ι X w π v) ∧
      (∀ τ : UCusp F n, (∀ᶠ v in cofinite, Matches ι X w τ v) → τ = π) := by
  have hs' : Satake ι X P := hf.mono fun v hv => (h v hv).2
  have hu := (hs'.hasWeight_iff _).mpr hw
  obtain ⟨I, hi⟩ := Isobar.exists_globalParam hu
  have hc := Isobar.hasCoefficient hi
  have hr : I.rank = n := by simpa [hs'.dim, hd] using hc.rank
  obtain ⟨π, rfl⟩ := (I.cuspidal_iff_of hr).mp (hc.cuspidal.mpr (by simpa))
  have hm (v) (hv : U v) := (matches_iff v hi).mpr (h v hv)
  refine ⟨π, hm, hf.mono hm, fun τ hτ => ?_⟩
  exact (Isobar.of_inj _ _).mp
    ((of_eventually hτ).unique_of_sm1 K e (of_eventually (hf.mono hm)))

end

/-!
## Pointwise rational input on projected matches

Turn the simple every-good hypothesis into fullness at every weight.
Also extend the pointwise matching to all homogeneous representations by
constituents. Thus projected matches over ℚ match even locally wherever good.
-/

section

open Selection

variable [PeriodRings]

lemma satake_of_every (hg : X.Geometric) (hv : ∀ v, X.Good v → MatchAt ι X P v) :
    Satake ι X P :=
  hg.eventually_good.mono fun v h => (hv v h).2

variable [HasCoeff K] [ParamCorr K] [IsobarSatake] [LocCompatible K] [Corr K]

variable (K) {Y : FRep (QpBar p) (AbsGal ℚ)}

lemma Rational.simple (r : ClosureHom ℚ ℚ) (h : Rational ι)
    (hs : Y.Simple) (hg : Y.Geometric) (hw : Y.HasWeight ι w) :
    ∃ P : Param (ZF K r), P.Simple ∧ ∀ v, Y.Good v → MatchAt ι Y P v := by
  obtain ⟨n, _, π, hπ⟩ := h hs hg hw
  obtain ⟨P, hs, hp⟩ := of_cusp ι Y w K r π
  exact ⟨P, hs, fun v hv => hp v (hπ v hv)⟩

variable [GeoAPI]

lemma Rational.full (r : ClosureHom ℚ ℚ) (h : Rational ι) (w : ℤ) :
    Full K r ι w := by
  intro Y hY
  refine ⟨hY.geom, fun hs hy => ?_⟩
  have hg := hY.geom.of_subquotient hy
  obtain ⟨P, hP, hv⟩ := h.simple K r hs hg (hY.wt.of_isSubquotient hy)
  exact ⟨P, hP, satake_of_every hg hv⟩

lemma Rational.every (r : ClosureHom ℚ ℚ) (h : Rational ι)
    (hg : Y.Geometric) (hw : Y.HasWeight ι w) :
    ∃ P : Param (ZF K r), ∀ v, Y.Good v → MatchAt ι Y P v := by
  unfold MatchAt Param.gFrobRoots FRep.gFrobRoots
  induction Y using FRep.ses_induction with
  | zero Y hy =>
    refine ⟨0, fun v _ => ?_⟩
    have : Y.roots v.gFrob = 0 := Multiset.card_eq_zero.mp ((Y.card_roots _).trans hy)
    simp [this]
  | step X Y Z he hs ih =>
    have hx := he.isSubquotient_left
    have hz := he.isSubquotient_right
    obtain ⟨P, _, hv⟩ := h.simple K r hs (hg.of_subquotient hx) (hw.of_isSubquotient hx)
    obtain ⟨Q, hv'⟩ := ih (hg.of_subquotient hz) (hw.of_isSubquotient hz)
    refine ⟨P + Q, fun v hvg => ?_⟩
    unfold MatchAt Param.gFrobRoots FRep.gFrobRoots at hv
    obtain ⟨hp, e⟩ := hv v (hvg.of_subquotient hx)
    obtain ⟨hq, e'⟩ := hv' v (hvg.of_subquotient hz)
    simp [hp, hq, e, e', he.roots]

variable {K} [SatakeAPI K] [LiftAPI K]

lemma Rational.at_good {r : ClosureHom ℚ ℚ} {Q : Param (ZF K r)} (h : Rational ι)
    (hY : Projected ι w Y Q) {v} (hv : Y.Good v) :
    MatchAt ι Y Q v := by
  obtain ⟨P, hp⟩ := h.every K r hY.geom hY.wt
  have hq := (Full.test (h.full K r w) hY).sat
  rw [hq.right_unique (satake_of_every hY.geom hp)]
  exact hp v hv

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
