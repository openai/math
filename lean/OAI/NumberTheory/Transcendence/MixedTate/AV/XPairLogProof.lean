module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairLog
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairExtract
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.Log.RawForms
import OAI.NumberTheory.Transcendence.MixedTate.AV.XGermEval
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Relative Hodge periods are logarithmic

Application of the integration theorem and the algebraic Hodge filtration.
We verify explicitly the logarithmic condition on the resulting differential
form.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Filter Topology

lemma Diff.sum_dlog_of_local {A : Type*} [CommRing A] [IsLocalRing A]
    {P : Prelog A} (h : P.IsLog) {D : Diff P} (w : D.Omega) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (b : ι → P.M),
      w = ∑ i, a i • D.dlog (b i) := by
  induction w using Diff.omega_induction with
  | dx x =>
    have hx : ∃ y : A, IsUnit y ∧ D.dx x = D.dx y := by
      by_cases e : IsUnit x
      · exact ⟨x,e,rfl⟩
      exact ⟨x+1, (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
        (show IsUnit (-x + (x + 1)) from by rw [← add_assoc]; simp)).resolve_left (by simpa using e),
        by simp⟩
    obtain ⟨y,hy,he⟩ := hx
    obtain ⟨z,hz⟩ := (h hy.unit).exists
    rw [hy.unit_spec] at hz
    subst y
    exact ⟨Unit,inferInstance,fun _ => P.α z,fun _ => z, by simp [he,dx_α]⟩
  | dlog z => exact ⟨Unit,inferInstance,fun _ => 1,fun _ => z, by simp⟩
  | add x y hx hy =>
    obtain ⟨ι,_,a,b,rfl⟩ := hx
    obtain ⟨κ,_,a',b',rfl⟩ := hy
    exact ⟨ι ⊕ κ,inferInstance,Sum.elim a a',Sum.elim b b',
      by rw [Fintype.sum_sum_type]; rfl⟩
  | smul c _ hx =>
    obtain ⟨ι,_,a,b,rfl⟩ := hx
    exact ⟨ι,inferInstance,fun i => c * a i,b, by simp [mul_smul, Finset.smul_sum]⟩

lemma LogFam.eventually_rawVal_sum_dlog {S : LogSch} (X : LogFam S)
    (w : X.secCx.E 1) (p : X.total.X) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → X.total.X.Raw) (b : ι → X.total.log.Raw),
      (∀ i, X.total.X.RegAt p (a i)) ∧ (∀ i, X.total.log.RegAt p (b i)) ∧
      ∀ᶠ q in 𝓝 p, X.rawVal 1 w q =
        ∑ i, (X.diff.stalk q).of (a i q) * (X.diff.stalk q).Dlog (b i q) := by
  obtain ⟨v,hv⟩ := (X.diff.stalk p).gen.surjective ⟨_,X.rawVal_deg w p⟩
  obtain ⟨ι,_,a₀,b₀,rfl⟩ := Diff.sum_dlog_of_local (A := X.total.X.Os p)
    (X.total.isLog p) v
  choose a ha ha' using fun i => X.total.X.exists_regAt (a₀ i)
  choose b hb hb' using fun i => X.total.log.exists_regAt (b₀ i)
  have hr : X.RawRegAt p (fun q =>
      ∑ i, (X.diff.stalk q).of (a i q) * (X.diff.stalk q).Dlog (b i q)) := by
    have h := Sheets.regAt_sum (I := Finset.univ) (fun i _ => Sheets.RegAt.mul
      (X.regAt_rawOf (ha i)) (X.diff.map_Dlog.regAt (hb i)))
    convert h using 1
    funext q
    rw [Finset.sum_apply]
    rfl
  refine ⟨ι,_,a,b,ha,hb,Sheets.RegAt.eventuallyEq
    (X.rawVal_reg w (Set.mem_univ p)) hr ?_⟩
  have he := congrArg (fun x => x.val) hv
  rw [Diff.coe_gen, map_sum] at he
  simpa only [ha',hb',map_smul,Diff.smul_def,Diff.ι_dlog] using he.symm

namespace SnPair

open Analytic Geo

variable {K : Type} [Field K] (S : SNC K) (σ : K →+* ℂ)

local notation "u" => S.j.an (Sp.pt σ)
local notation "B" => S.family.log.raw

private lemma eval_j (x : S.U.pt (Sp.pt σ)) (a : S.bar.X.Raw) :
    (u x).val.eval a = x.val.eval (S.j.hom.rawMap a) :=
  Scheme.pt.eval_pt ..

private lemma eval_ne (x : S.U.pt (Sp.pt σ)) (b : S.family.log.Raw) :
    (u x).val.eval (B b) ≠ 0 := by
  rw [eval_j]
  change x.val.eval (S.logJ.hom.hom.rawMap (B b)) ≠ 0
  rw [← LogSch.Hom.comm_raw]
  let v : (S.U.X.Os x.val.support)ˣ := S.logJ.hom.rawMap b x.val.support
  exact (v.isUnit.map x.val.evalOs).ne_zero

private lemma term {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Plots V] [IsSmoothModel V]
    (x : S.U.pt (Sp.pt σ)) {p : V → S.U.pt (Sp.pt σ)} {t : V}
    (e : p t = x) (h : SmoothAt p t)
    (a : S.bar.X.Raw) (b : S.family.log.Raw)
    (hb : S.bar.X.RegAt (S.j.hom x.val.support) (B b)) :
    let y := S.j.hom x.val.support
    let D := S.family.diff.stalk y
    let L : D.Forms →+* _ := (algEval e h).comp (S.logJ.allows x.val.support).map.f
    let φ := fun z : S.bar.pt (Sp.pt σ) => z.val.eval (B b)
    L (D.of (a y) * D.Dlog (b y)) =
      ((u x).val.eval a / φ (u x)) • Ext.ι (fderiv ℝ (φ ∘ u ∘ p) t) := by
  intro y D L φ
  have h₀ (w : S.bar.X.Raw) :
      L (D.of (w y)) = algebraMap ℂ _ ((u x).val.eval w) := by
    rw [eval_j]
    refine (congrArg (algEval e h) ((S.logJ.allows x.val.support).map_of (w y))).trans ?_
    exact algEval_of e h ((S.j.hom.rawMap w) x.val.support)
  have h₁ : L (D.Dx ((B b) y)) = Ext.ι (fderiv ℝ (φ ∘ u ∘ p) t) := by
    have eq : φ ∘ u ∘ p = fun z => (p z).val.eval (S.j.hom.rawMap (B b)) :=
      funext fun z => S.eval_j σ (p z) (B b)
    rw [eq]
    refine (congrArg (algEval e h) ((S.logJ.allows x.val.support).map_Dx (B b y))).trans ?_
    exact algEval_Dx e h (hb.map S.j.hom _)
  rw [map_mul, h₀, ← Algebra.smul_def, ← h₁,
    show D.Dx ((B b) y) = D.of ((B b) y) * D.Dlog (b y) from D.Dx_α _,
    map_mul, h₀, ← Algebra.smul_def, smul_smul, div_mul_cancel₀ _ (S.eval_ne σ x b)]

lemma analyticLog_restrictΓ (w) :
    (asForm σ (S.restrictΓ.f 1 w)).AnalyticLog u := by
  intro y
  obtain ⟨ι,_,a,b,ha,hb,hv⟩ := S.family.eventually_rawVal_sum_dlog w y.val.support
  have hb' (i) : S.bar.X.RegAt y.val.support (B (b i)) :=
    S.bar.X.regAt_𝒪.mp (PrelogSh.raw_regAt (hb i))
  refine ⟨ι,inferInstance,fun i z => z.val.eval (a i),fun i z => z.val.eval (B (b i)),
    fun i => S.bar.π.regAt_eval (ha i),fun i => S.bar.π.regAt_eval (hb' i),?_⟩
  have ct := (Scheme.pt.continuous_support.comp continuous_subtype_val).continuousAt (x := y)
  filter_upwards [ct.eventually hv, eventually_all.mpr (fun i => ct.eventually (hb' i).eventually)]
    with z hz hzb x he
  subst z
  refine ⟨fun i => S.eval_ne σ x (b i),?_⟩
  intro V _ _ _ _ _ p t e h
  let D := S.family.diff.stalk (S.j.hom x.val.support)
  let L : D.Forms →+* Ext V :=
    (algEval e h).comp (S.logJ.allows x.val.support).map.f
  rw [← algEval_eq e h _ _ (raw_asForm σ (S.restrictΓ.f 1 w) x)]
  refine (congrArg L hz).trans ?_
  change L (∑ i, D.of (a i _) * D.Dlog (b i _)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => S.term σ x e h (a i) (b i) (hzb i))

end SnPair

namespace Cell

open Geo Analytic

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Deligne.extend Geo.dRforms SFT.extractD Cell.extractD

attribute [local irreducible] Geo.toForm pairExtractD

theorem PairLog.assemblyStep [Geo.Comparison] [Geo.Extraction] : PairLog where
  periods S := by
    intro Y _ _ f σ
    have : IsQuasiProjective S.U.π := by
      have := IsProjective.isQuasiProjective S.bar.π
      have := IsQuasiProjective.of_isImmersion S.j.hom
      rw [← S.j.over]
      infer_instance
    refine ⟨smoothAtAn _ f, ?_⟩
    suffices (pair f).F σ 1 1 ≤ (logPeriods (S.j.an (Sp.pt σ)) (f.an (Sp.pt σ))
        (smoothAtAn _ f)).comap (pairB (Sp.pt σ) ℂ 1 f).toLinearMap from
      fun _ hx => this hx
    rw [F_le_iff]
    intro x hx
    rw [Submodule.mem_comap, Submodule.mem_comap]
    let a := pairExtractD f 1 ⟨x,hx⟩
    have c : PairFormCycle f a 0 := pairFormCycle_pairExtractD σ _
    refine ⟨asForm σ a, asForm_deg σ a, asForm_closed σ c.1, ?_, ?_, ?_⟩
    · rw [c.pull_asForm, map_zero, map_zero]
    · obtain ⟨w,e⟩ := (show S.U.ExtendsLog a from extendsLog_pairExtractD σ _).extend
      rw [← e]
      exact S.analyticLog_restrictΓ σ w
    · have h := relRestrictSmooth_period_pairForm σ c
      rw [map_zero, show pairForm f 1 a 0 = x from pairForm_pairExtractD σ _] at h
      exact h

end Cell

end OAI.NumberTheory.Transcendence
