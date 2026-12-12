module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionVertices
import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtEval

/-!
# Reflection: Eisenstein-symbol identity

This finishes the Reflection input to modular zeta extensions.

We work globally with forms on analytifications. The strategy is to
calculate the normalized Eisenstein form on the coordinate chart.
It transforms by the vertex character. On the arrangement open,
we calculate also the symbol differential and compare via the
analytic formula hypothesis bundled into the cycle model.

We include a few helpers on detecting forms by chart evaluation,
and detecting on a dense open set.
-/

@[expose] public section
noncomputable section

open Filter Topology CategoryTheory AlgebraicGeometry UpperHalfPlane

namespace OAI.NumberTheory.Transcendence

open Analytic Form

/-! ## Evaluation helpers -/

namespace MixedTate.Elliptic.ReflectionEval

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]

lemma lift_chart (j : X → Y) (x : X) (hj : HolIsoAt j x)
    {P : Type*} [TopologicalSpace P] [Plots P] (p : P → Y) (t : P)
    (hp : HolIsoAt p t) (e : p t = j x) :
    ∃ q : P → X, q t = x ∧ HolIsoAt q t ∧ j ∘ q =ᶠ[𝓝 t] p := by
  obtain ⟨r, hr, l, k⟩ := hj.exists_symm
  have l' : r (j x) = x := l.self_of_nhds
  rw [← e] at hr k l'
  exact ⟨r ∘ p, l', hr.comp hp, k.comp_tendsto hp.holAt.continuousAt⟩

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Plots E] [IsSmoothModel E]

lemma chart_ext (α β : Form X) (h : ∀ x, ∃ (p : E → X) (t : E), p t = x ∧ HolIsoAt p t ∧
    α.eval p t = β.eval p t) : α = β := by
  refine Form.ext fun n q y hq => ?_
  obtain ⟨p, t, e, hp, he⟩ := h (q y)
  obtain ⟨r, hr, l, k⟩ := hp.exists_inverse
  have l' : r (p t) = t := l.self_of_nhds
  rw [e] at hr k l'
  subst t
  have h' : Tests ⊤ p ((r ∘ q) y) := ⟨hp.holAt.smoothAt, trivial⟩
  have hc := hr.smoothAt.comp hq.smoothAt
  have eb : p ∘ r ∘ q =ᶠ[𝓝 y] q := k.comp_tendsto hq.smoothAt.continuousAt
  rw [α.eval_of_comp h' hc eb, β.eval_of_comp h' hc eb]
  exact congrArg _ he

lemma pull_injective (j : X → Y) (hi : ∀ x, HolIsoAt j x) (hj : DenseRange j)
    (chart : ∀ y, ∃ (p : E → Y) (t : E), p t = y ∧ HolIsoAt p t) :
    Function.Injective (pullGlobal j fun x => (hi x).holAt.smoothAt) := by
  intro α β e
  apply chart_ext E
  intro y
  obtain ⟨p, t, rfl, hp⟩ := chart y
  refine ⟨p, t, rfl, hp, ?_⟩
  have test : Tests ⊤ p t := ⟨hp.holAt.smoothAt, trivial⟩
  by_contra h
  have ne : ∀ᶠ z in 𝓝 t, α.eval p z ≠ β.eval p z :=
    ((α.contDiffAt_eval test).continuousAt.prodMk
      (β.contDiffAt_eval test).continuousAt).preimage_mem_nhds
       (isClosed_diagonal.isOpen_compl.mem_nhds h)
  have freq : ∃ᶠ z in 𝓝 t, p z ∈ Set.range j := by
    rw [← frequently_map, hp.map_nhds_eq]
    exact mem_closure_iff_frequently.mp (hj _)
  obtain ⟨z, ⟨x, hx⟩, hz, hne⟩ := (freq.and_eventually (hp.eventually.and ne)).exists
  obtain ⟨q, -, hq, eq⟩ := lift_chart j x (hi x) p z hz hx.symm
  apply hne
  have he := congrArg (fun a : Form X => a.eval q z) e
  rw [← α.eval_congr eq, ← β.eval_congr eq]
  simpa only [eval_pullGlobal hq.holAt.smoothAt] using he

variable {E}

lemma eval_tupleProd {p : E → X} {t} (hp : Tests ⊤ p t) {n}
    (a : Fin n → Form X) :
    (tupleProd a).eval p t = tupleProd (fun i => (a i).eval p t) := by
  simpa only [evalHom_apply] using map_tupleProd (evalHom hp) a

omit [Plots E] [IsSmoothModel E] in
lemma tupleProd_ι {n} (v : Fin n → Cov E) :
    tupleProd (fun i => Ext.ι (v i)) = Ext.wedge n v := by
  induction n with
  | zero => rw [tupleProd_zero, Ext.wedge_zero]
  | succ n ih =>
    rw [tupleProd_succ, Ext.wedge_succ]
    exact congrArg (_ * ·) (ih _)

end MixedTate.Elliptic.ReflectionEval

namespace MixedTate.Elliptic.Vertices

open SmFT KCover Kernel ReflectionEval

/-! ## Ordinary coordinate charts -/

variable {M m : ℕ}

def valid (p : CoordV m) := 0 < (p 0).im

def wrap (p : CoordV m) : KCover m := (ofComplex (p 0), fiber p)

def unwrap (w : KCover m) : CoordV m := Fin.cons (w.1 : ℂ) w.2

lemma valid_unwrap (w : KCover m) : valid (unwrap w) := w.1.im_pos

lemma wrap_unwrap (w : KCover m) : wrap (unwrap w) = w := by
  refine Prod.ext (by simp [wrap, unwrap]) (funext fun i => ?_)
  simp [wrap, unwrap, fiber]

variable {p : CoordV m}

lemma valid.eventually (h : valid p) : ∀ᶠ y in 𝓝 p, valid y :=
  (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0))).mem_nhds h

lemma valid.base (h : valid p) : ((wrap p).1 : ℂ) = p 0 :=
  congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos h)

lemma valid.inv (h : valid p) : unwrap (wrap p) = p := by
  funext i
  induction i using Fin.cases with
  | zero => exact h.base
  | succ i => simp [wrap, unwrap, fiber]

lemma valid.iso (h : valid p) : HolIsoAt wrap p := by
  refine ⟨?_, unwrap, ?_, h.eventually.mono (fun _ h => h.inv),
    .of_forall wrap_unwrap⟩
  · unfold wrap fiber
    apply RegAt.prodMk
    · exact (regAt_ofComplex h).comp (x := p) (f := fun p => p 0) (regAt_id.apply 0)
    · exact regAt_pi.mpr fun i => regAt_id.apply i.succ
  refine regAt_pi.mpr ?_
  intro i
  induction i using Fin.cases with
  | zero => exact regAt_upper_coe.comp regAt_fst
  | succ i => simp only [unwrap, Fin.cons_succ]; exact regAt_snd.apply _

lemma valid.test (h : valid p) : Tests ⊤ wrap p :=
  ⟨h.iso.holAt.smoothAt, trivial⟩

def projCov (i : Fin (m+1)) : Cov (CoordV m) :=
  ContinuousLinearMap.proj i

lemma eval_dt (h : valid p) (i : Fin m) :
    (dt i).eval wrap p = Ext.ι (projCov i.succ) := by
  erw [dt, tForm, eval_d_ofFun h.test]
  exact congrArg _ (projCov _).fderiv

lemma eval_dz (h : valid p) :
    (base m dz).eval wrap p = Ext.ι (projCov 0) := by
  have hz := h.test
  have hq : Tests ⊤ (Prod.fst ∘ wrap) p := ⟨regAt_fst.comp hz.smoothAt, trivial⟩
  erw [KCover.base, eval_pullGlobal hz.smoothAt, dz, zForm, eval_d_ofFun hq]
  have e : (fun z : ℍ => (z : ℂ)) ∘ (Prod.fst ∘ wrap) =ᶠ[𝓝 p] projCov 0 :=
    h.eventually.mono fun _ h => h.base
  rw [e.fderiv_eq, ContinuousLinearMap.fderiv]

lemma eval_vol (h : valid p) :
    (vol m).eval wrap p = Ext.wedge (m+1) projCov := by
  rw [vol, eval_mul, eval_dz h, eval_tupleProd h.test,
    show (fun i => (dt i).eval wrap p) = _ from funext (eval_dt h),
    tupleProd_ι (fun i => projCov i.succ), Ext.wedge_succ projCov]

variable (S : Model M)

def coord (p : CoordV m) : (S.K m).cp := S.unif (wrap p)

lemma iso_coord (h : valid p) : HolIsoAt (coord S) p :=
  (S.chart_unif _).givesIso.comp h.iso

lemma surj_coord (x : (S.K m).cp) : ∃ p, valid p ∧ coord S p = x := by
  obtain ⟨w,rfl⟩ := S.surj_unif m x
  exact ⟨_, valid_unwrap w, by rw [coord, wrap_unwrap]⟩

/-! ## The Eisenstein form and its transformation -/

variable [NeZero M] (R : Rows M)

lemma eval_eisen (h : valid p) (v : Fin (m+1) → CoordV m) :
    Ext.eval v ((eisen S m R).eval (coord S) p) =
      Rankin.eis m R.r R.s (p 0) * (Matrix.of fun i j => v j i).det := by
  rw [show (eisen S m R).eval (coord S) p =
        (S.unifPull (eisen S m R)).eval wrap p from
          (eval_pullGlobal h.test.smoothAt).symm,
    unif_eisen, E, eval_mul, eval_vol h,
    (baseDeg (FDeg ..)).eval_deg_zero h.test.smoothAt, value_base, value_F, h.base,
    ← Algebra.smul_def, map_smul, Ext.eval_wedge]
  rfl

omit [NeZero M] in
lemma wrap_lin (h : valid p) (g : G M m) :
    wrap (lin g p) = coverMap g (wrap p) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change lin g p i.succ = affine g (wrap p).1 (fiber p) i
  rw [lin_succ, h.base]

lemma evalQ {X Y : SmFT ℚ} (f : X ⟶ Y) (a : Form Y.cp)
    {q : CoordV m → X.cp} (hq : HolAt q p) :
    (QPull f.base a).eval q p = a.eval (f.cp ∘ q) p :=
  eval_pullGlobal hq.smoothAt

lemma eigen (g : G M m) :
    QPull (act S g).base (eisen S m R) = (χ M m g : ℂ) • eisen S m R := by
  have hd : (eisen S m R).HasDeg ((m+1 : ℕ) : ℤ) := by simpa using eisenDeg S m R
  apply chart_ext (CoordV m)
  intro x
  obtain ⟨p, h, rfl⟩ := surj_coord S x
  refine ⟨_, _, rfl, iso_coord S h, ?_⟩
  rw [evalQ ..] <;> [skip; exact (iso_coord S h).holAt]
  refine (hd.eval ..).ext_eval ((hd.smul _).eval ..) (fun v => ?_)
  let L := (lin g).restrictScalars ℝ
  have hv : valid (L p) := h
  have ht : Tests ⊤ (coord S) (L p) := ⟨(iso_coord S hv).holAt.smoothAt, trivial⟩
  have e : coord S ∘ L =ᶠ[𝓝 p] (act S g).cp ∘ coord S :=
    h.eventually.mono (fun y hy => by
      change S.unif (wrap (lin g y)) = (act S g).cp (S.unif (wrap y))
      rw [act_unif, wrap_lin hy])
  rw [eval_smul, map_smul, eval_eisen S R h,
    eval_of_comp _ ht (smoothAt_clm L) e, L.fderiv, Ext.eval_pull, eval_eisen S R hv]
  change Rankin.eis m R.r R.s (p 0) * (Matrix.of fun i j => lin g (v j) i).det = _
  rw [det_lin, smul_eq_mul, mul_left_comm]

/-! ## The row formula on W -/

open DAgm.Relative.Standard

def dlogCov (f : CoordV m → ℂ) (p : CoordV m) : Cov (CoordV m) :=
  (f p)⁻¹ • (fderiv ℂ f p).restrictScalars ℝ

lemma dlogCov_apply (f : CoordV m → ℂ) (p v) :
    dlogCov f p v = fderiv ℂ f p v / f p := by
  simp [dlogCov, div_eq_inv_mul]

lemma eval_angular {q : CoordV m → T.cp} (hq : HolAt q p)
    {f : CoordV m → ℂ}
    (e : (fun x => (Gm.ptEquiv Qc x : ℂ)) ∘ q =ᶠ[𝓝 p] f) :
    angular.eval q p = tatePeriod⁻¹ • Ext.ι (dlogCov f p) := by
  have h : HolAt f p :=
    (regAt_complexUnits_iff.mp (show HolAt ((Gm.ptEquiv Qc) ∘ q) p from
      (Gm.regAt_ptEquiv _).comp hq)).congr e
  have ht : Tests ⊤ q p := ⟨hq.smoothAt, trivial⟩
  have ef : (Gm.ptEquiv Qc (q p) : ℂ) = f p := e.self_of_nhds
  erw [angular, eval_smul, eval_dlog _ _ ht, e.fderiv_eq,
    ((holAt_iff.mp h).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv,
    ef, ← map_smul]
  rfl

lemma Q_deg {X Y : SchFT ℚ} {a : QForm Y} {n}
    (h : a.HasDeg n) (f : X ⟶ Y) : (QPull f a).HasDeg n :=
  h.pull _ _

variable {S} (D : EdgeData S)

def term (i : CycleIndex M m) : Form (W S m).cp :=
  tupleProd (fun k => QPull (unit D i k).base angular)

lemma term_deg (i : CycleIndex M m) :
    (term D i).HasDeg ((m+1 : ℕ) : ℤ) := by
  unfold term
  rw [← mul_one ((m+1 : ℕ) : ℤ)]
  exact hasDeg_tupleProd fun _ => Q_deg angularDeg _

lemma eval_unit {q : CoordV m → (W S m).cp} (hq : HolAt q p)
    (e : (j S m).cp ∘ q =ᶠ[𝓝 p] coord S)
    (i : CycleIndex M m) (k) :
    (QPull (unit D i k).base angular).eval q p =
      tatePeriod⁻¹ • Ext.ι (dlogCov (D.value i k) p) := by
  rw [evalQ _ _ hq]
  refine eval_angular (((unit D i k).hol_cp _).comp hq) ?_
  filter_upwards [e] with y hy
  refine (unit_eval D i k (q y) (wrap y) hy.symm).trans ?_
  simp only [edgeVal, wrap, vt_fiber, EdgeData.value]
  rfl

lemma eval_term {q : CoordV m → (W S m).cp} (hq : HolAt q p)
    (e : (j S m).cp ∘ q =ᶠ[𝓝 p] coord S)
    (i : CycleIndex M m) (v : Fin (m+1) → CoordV m) :
    Ext.eval v ((term D i).eval q p) =
      (tatePeriod ^ (m+1))⁻¹ * (Matrix.of (fun k l =>
        fderiv ℂ (D.value i k) p (v l) / D.value i k p)).det := by
  rw [term, eval_tupleProd ⟨hq.smoothAt, trivial⟩, funext (eval_unit D hq e i),
    tupleProd_smul (fun _ => tatePeriod⁻¹),
    tupleProd_ι (fun k => dlogCov (D.value i k) p), map_smul, Ext.eval_wedge]
  simp [dlogCov_apply]

def row (D : EdgeData S) (R : Rows M) (m : ℕ) : Form (W S m).cp :=
  ∑ i : CycleIndex M m, (D.coef R.r i - D.coef R.s i) • term D i

lemma row_deg (m) : (row D R m).HasDeg ((m+1 : ℕ) : ℤ) :=
  hasDeg_sum fun _ _ => (term_deg ..).smul _

lemma eval_row (hf : D.Formula)
    {q : CoordV m → (W S m).cp} (hq : HolAt q p)
    (e : (j S m).cp ∘ q =ᶠ[𝓝 p] coord S) (h : valid p)
    (v : Fin (m+1) → CoordV m) :
    Ext.eval v ((row D R m).eval q p) =
      (tatePeriod ^ (m+2))⁻¹ * Rankin.eis m R.r R.s (p 0) *
        (Matrix.of fun i j => v j i).det := by
  have hw : S.unif (wrap p) ∈ Set.range (j S m).cp := ⟨q p, e.self_of_nhds⟩
  have eq := hf R.hr R.hs p h (fun i k hne b => by
    rw [← vt_fiber, ← vt_fiber]
    exact avoids S _ hw i k hne b) v
  rw [row, Form.eval_sum, map_sum]
  refine (Eq.trans ?_ (congrArg ((tatePeriod ^ (m+1))⁻¹ * ·) eq)).trans ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [eval_smul, map_smul, eval_term D hq e, smul_eq_mul, mul_left_comm]
  · rw [pow_succ _ (m+1), mul_inv_rev]
    ring

lemma iso_j (x : (W S m).cp) : HolIsoAt (j S m).cp x :=
  (étAt_iff_holIsoAt ..).mp ((j S m).base.hom.etaleAt _)

lemma j_injective (S : Model M) (m) :
    Function.Injective (QPull (j S m).base) :=
  pull_injective (CoordV m) (j S m).cp iso_j (dense_j S m)
    (fun x => let ⟨p, h, e⟩ := surj_coord S x; ⟨_, p, e, iso_coord S h⟩)

theorem row_formula (hf : D.Formula) (m) :
    row D R m = QPull (j S m).base ((tatePeriod ^ (m+2))⁻¹ • eisen S m R) := by
  have hd : (eisen S m R).HasDeg ((m+1 : ℕ) : ℤ) := by simpa using eisenDeg S m R
  apply chart_ext (CoordV m)
  intro x
  obtain ⟨p, h, hp⟩ := surj_coord S ((j S m).cp x)
  obtain ⟨q, hx, hq, e⟩ := lift_chart _ _ (iso_j x) _ _ (iso_coord S h) hp
  refine ⟨q, p, hx, hq, ?_⟩
  rw [evalQ _ _ hq.holAt, eval_congr _ e]
  refine ((row_deg ..).eval ..).ext_eval ((hd.smul _).eval ..) (fun v => ?_)
  rw [eval_smul, map_smul, eval_eisen S R h, eval_row R D hf hq.holAt e h,
    smul_eq_mul, mul_assoc]

lemma weighted (hf : D.Formula) (g : G M m) :
    (weight S g : ℂ) • QPull (action S g).base (row D R m) =
      (Fintype.card (G M m) : ℂ)⁻¹ • row D R m := by
  have hw : (weight S g : ℂ) * χ M m g = (Fintype.card (G M m) : ℂ)⁻¹ := by
    rw [← Rat.cast_mul, weight_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [row_formula R D hf, ← QPull_comp, ← comp_base, action_j, comp_base, QPull_comp,
    map_smul, eigen, smul_comm ((tatePeriod ^ (m+2))⁻¹), map_smul, smul_smul, hw]

lemma detect (hf : D.Formula) (a : QForm (S.kuga m))
    (h : QPull (j S m).base a =
      ∑ g : G M m, (weight S g : ℂ) • QPull (action S g).base (row D R m)) :
    a = (tatePeriod ^ (m+2))⁻¹ • eisen S m R := by
  apply j_injective S m
  rw [h, ← row_formula R D hf]
  simp only [weighted R D hf, Finset.sum_const, Finset.card_univ]
  have hc : (Fintype.card (G M m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem symbolChart [DAK.FieldFacts] (S : CycleModel M) (m) :
    Nonempty (SymbolChart S m (G M m)) := by
  obtain ⟨r, hr⟩ := extend _ S.kummer m
  exact ⟨⟨W S.toModel m, qp S.toModel m, j S.toModel m, unit S.data, r,
    action S.toModel, weight S.toModel, hr, fun R a h => detect R S.data S.formula a h⟩⟩

end MixedTate.Elliptic.Vertices

namespace MixedTate.Elliptic

theorem Reflection.assemblyStep [DAK.FieldFacts] : Reflection where
  kummer c m := c.split m
  symbol S m := ⟨_, _, Vertices.symbolChart S m⟩

end MixedTate.Elliptic
end OAI.NumberTheory.Transcendence
