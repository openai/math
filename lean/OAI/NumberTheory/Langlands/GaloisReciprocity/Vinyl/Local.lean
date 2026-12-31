module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Glow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Spinning
public import OAI.NumberTheory.Langlands.FundamentalCurve.StabCompat
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stabilize
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonBin
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocPrime
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Comparing finite-place Artin arithmetic with Galois-local maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

open MeasureTheory.Langlands
open FundamentalCurve.RatLoc


private theorem induces (v : FinPlace ℚ) (F : GField) (g : ClosureHom ℚ v.Comp)
    (w : FinPlace F) (eq : place g F = w.toPlace) :
    w.Induces g.base (emb g F) :=
  -- as in FundamentalCurve.RatLoc.prime_support
  ⟨dense g, emb_base g F, fun _ => by rw [← eq, place, Place.abv_ofEmb]⟩

private theorem places (v : FinPlace ℚ) (F : GField) :
    ∃ w : FinPlace F, place v.loc F = w.toPlace ∧ w.restrict (algebraMap ℚ F) = v := by
  have h := restrict v.loc F
  generalize place v.loc F = w at *
  cases w with
  | finite w =>
    rw [Place.restrict_finite] at h
    exact ⟨w, rfl, Place.finite.inj h⟩
  | infinite w =>
    rw [Place.restrict_infinite] at h
    cases h

theorem soundCheck {R : Type} (d : Disc R) : SoundCheck d := by
  intro v hv w hw
  obtain ⟨u, eq, eu⟩ := places v d.F
  have h := induces v d.F v.loc u eq
  have hu : u.ramIdx ℚ = 1 := by
    have bot : u.inertia ℚ = ⊥ := by
      rw [← h.map_inertia (d.F.proj.comp v.loc.galMap.toMonoidHom)
        (fun t x => (emb_proj v.loc d.F t x).symm)]
      refine le_bot_iff.mp ?_
      rintro _ ⟨x,hx,rfl⟩
      exact hv x ((AbsGal.mem_inertia ..).mp hx)
    rw [← FinPlace.card_inertia, bot]
    simp
  have res : w.restrict (algebraMap ℚ d.F) = u.restrict (algebraMap ℚ d.F) :=
    FinPlace.p_injective (by rw [eu, FinPlace.p_restrict, hw])
  constructor
  · obtain ⟨σ,rfl⟩ := FinPlace.exists_smul_eq res.symm
    rwa [FinPlace.ramIdx_smul]
  · have ar : d.F.proj (v.loc.galMap (AbsGal.aFrob _)) = u.arFrob ℚ :=
      FinPlace.arFrob_unique hu (h.isArithFrobAt
        (fun y => (emb_proj v.loc d.F _ y).symm) (AbsGal.degree_aFrob _))
    rw [ar]
    exact FinPlace.isConj_arFrob res

private theorem lift_at {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K] [StabProjection K]
    (v : FinPlace ℚ) (x : PlacePt K) (F : GField) (w : FinPlace F)
    (hx : x.rational = .finite v) (hw : x.place F.base = w.toPlace) :
    ∃ z ∈ x.D, z.1.toAdd = logPrime v.p ∧ F.proj (TimeGroup.gal K z) = w.arFrob ℚ := by
  obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) (.finite v) x hx
  have eq : place P.loc F = w.toPlace := by
    rw [← hw]
    refine Place.ext fun a => ?_
    have hh : F.base.bar (F.emb a) = algebraMap F _ a := by
      rw [← F.base_emb F.base.finite]
      exact F.base.bar_emb _ _
    rw [P.pt.place_abv F.base a (F.emb a) hh, P.abv, place, Place.abv_ofEmb]
    rfl
  obtain ⟨σ,hd,hs⟩ := ((induces v F _ w eq).frob_iff
    (F.proj.comp P.loc.galMap.toMonoidHom)
    (fun t y => (emb_proj P.loc F t y).symm) _ 1).mp (w.isFrobPow_arFrob 1)
  rw [zpow_one] at hs
  -- now as in Finale.tangent_lift
  obtain ⟨y,yg,yd⟩ := LocalWeil.exists_lift_na σ 1 (congrArg Multiplicative.toAdd hd)
  obtain ⟨u,ug,ut⟩ := P.exists_toGal_time y
  refine ⟨ZF.subtype K (.id ℚ) u, u.2, ?_, ?_⟩
  · change (P.time u).toAdd = _
    rw [ut]
    change (LocalWeil.ntime v.Comp y).toAdd = _
    rw [LocalWeil.ntime_apply_na, yd, FinPlace.resCard_comp, v.q_rat, Int.cast_one, one_mul]
    rfl
  · rw [← ZF.galMap_gal, ClosureHom.id_galMap_apply, ← P.galMap_toGal, ug, yg]
    exact hs

-- Reusing the private tangent step (proof below from Fwd.Pose.Stabilize).
open FundamentalCurve ArithmeticIntersections.Arith Fwd Fwd.Pose _root_.Filter
open scoped _root_.Topology

section

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid] [HaveStabilizers]
  [HaveSpectrum] [HaveCompact] [EvalGapKit] [TangentAPI] [Stock]

private abbrev levelFull : T.Level := .full

private theorem tangent (p : Nat.Primes) (e : (B.prime p).Eval) :
    ∀ z ∈ ((levelFull T).compactPt (some p) e).asPlacePt.D, Tangent T p e z := by
  let L := levelFull T
  let x := L.compactPt (some p) e
  intro z hz X a ha
  have fix : z • x = x := hz
  let s : Specialization (B.prime p) := B.P.spec p
  have : s.Good := (Stock.places B Set.univ).spec (Set.mem_univ p)
  have he : L.D.restrictSpec e.point = x.pt.toPoint :=
    (L.point_compactPt (some p) e).symm
  have stab : T.D.TanStab s e z :=
    (L.structured.tanStab_iff s he z).mpr (congrArg Tower.Level.CompactPt.pt fix)
  let A := B.R.ofN X
  let b := T.D.eval z a
  have lim := e.tendsto_tanDist s A a b
  rw [show e.tanDist s A a b = 0 from stab X a ha] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  change e.winDist s A r a b = e.dx (s.sp 0 r A a) (s.sp 0 r A b) / r
  rw [e.winDist_duration,show width 0 r = r by simp [width,hr.le]]
  exact (mul_div_cancel_left₀ _ hr.ne').symm

end

theorem artLift [HaveStabCompat] [HaveSpectrum] [EvalGapKit] [TangentAPI] [Stock] : ArtLift := by
  intro B _ T _ F p e
  obtain ⟨v,rfl⟩ : ∃ v : FinPlace ℚ, v.p = p := FinPlace.ratEquiv.surjective p
  let L := levelFull T
  let x := L.compactPt (some v.p) e
  have hx : x.asPlacePt.rational = .finite v :=
    Place.ratEquiv.injective (x.label_eq_rational.symm.trans (L.label_compactPt (some v.p) e))
  obtain ⟨z,hz,t,w⟩ := lift_at v x.asPlacePt F _ hx
    (HaveStabCompat.place_eq_sector T v.p e F)
  exact ⟨z, tangent T _ _ z hz, t, by rw [B.artin_h]; exact w⟩

/-! Artin horizon in a one-unit bin. -/

open ArithmeticIntersections Set _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology

private theorem unit_bin (F : GField) (ν : Nat.Primes → Measure F.G)
    [∀ p, IsFiniteMeasure (ν p)] (h : HorizonLaw ν) (x : F.G) :
    Tendsto (fun n : ℤ => ∑' p,
        (Ioo (0 : ℝ) (1 : ℝ)).indicator (fun _ => weightP p * (ν p).real {x})
          (logPrime p - n)) atTop
      (𝓝 ((haarProb F.G).real {x})) := by
  let I : Set (Multiplicative ℝ) := (Ioo (0 : ℝ) (1 : ℝ))
  let s := I ×ˢ {x}
  have cl : closure s = (show Set (Multiplicative ℝ) from Icc (0 : ℝ) (1 : ℝ)) ×ˢ {x} := by
    rw [closure_prod_eq, closure_singleton]
    exact congrArg (· ×ˢ {x}) (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1))
  have c : IsCompact (closure s) := by
    rw [cl]; exact IsCompact.prod (isCompact_Icc (a := (0 : ℝ))) isCompact_singleton
  have o : IsOpen s := IsOpen.prod (isOpen_Ioo (a := (0 : ℝ))) (isOpen_discrete _)
  have v : TimeGroup.kappa F.G s = (haarProb F.G) {x} := by
    rw [TimeGroup.kappa, Measure.prod_prod]
    erw [Real.volume_Ioo (a := 0) (b := 1), sub_zero, ENNReal.ofReal_one, one_mul]
  have nul : TimeGroup.kappa F.G (frontier s) = 0 := by
    rw [frontier, o.interior_eq, measure_sdiff subset_closure o.measurableSet.nullMeasurableSet
      (by rw [v]; exact measure_ne_top _ _), v, cl, TimeGroup.kappa, Measure.prod_prod]
    erw [Real.volume_Icc (a := 0) (b := 1), sub_zero, ENNReal.ofReal_one, one_mul, tsub_self]
  rw [measureReal_def, ← v]
  refine ((h.bin o.measurableSet c nul).comp tendsto_intCast_atTop_atTop).congr
    (fun n => tsum_congr fun p => ?_)
  change weightP p * (ν p).real {a | logPrime p - n ∈ Ioo 0 1 ∧ a ∈ ({x} : Set F.G)} = _
  by_cases t : logPrime p - n ∈ Ioo 0 1 <;> simp [t]

theorem binLaw [HaveGroupingKit] [HaveHorizonFrob] : BinLaw := by
  intro B _ F U hu f
  let := Fintype.ofFinite F.G
  let ν := artMass B F U
  have lim (x) : Tendsto (fun n => ∑ p ∈ primesIn U 0 1 n, weightP p * (ν p).real {x}) atTop
      (𝓝 ((haarProb F.G).real {x})) := by
    refine (unit_bin F ν (artHorizon B F U hu) x).congr fun n => ?_
    rw [tsum_eq_sum (s := primesIn U 0 1 n)]
    · exact Finset.sum_congr rfl fun p hp => indicator_of_mem ((mem_primesIn ..).mp hp).2 _
    · intro p hp
      rw [mem_primesIn] at hp
      by_cases h : p ∈ U
      · exact indicator_of_notMem (fun t => hp ⟨h,t⟩) _
      · have : ν p = 0 := indicator_of_notMem h _
        simp [this]
  have ct : Continuous f := continuous_of_discreteTopology
  have it (μ : Measure F.G) [IsFiniteMeasure μ] : Integrable f μ :=
    ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_fintype (it _)]
  refine (tendsto_finsetSum _ fun x _ => (lim x).mul_const (f x)).congr fun n => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : ∫ x, f x ∂ν p =
      ∫ e, f ((B.artin F).h p e) ∂(B.P.place p).law := by
    rw [show ν p = (B.artin F).law p from indicator_of_mem ((mem_primesIn ..).mp hp).1 _]
    rw [(B.artin F).law_eq_map p (continuous_art B F p).measurable.aemeasurable]
    exact integral_map (continuous_art B F p).measurable.aemeasurable ct.aestronglyMeasurable
  rw [← e, integral_fintype (it _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
