module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Adjoint

/-!
# Kodaira vanishing

We use the same wave packet/Fredholm method as for ordinary forms, but for
the Dolbeault Dirac operator with values in a line bundle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler Analytic.Form
open Filter TopologicalSpace
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X]

namespace Setting
open Module Set
open Complex (I)
open scoped ContDiff ComplexOrder

section PDE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E]

def cv : (E →L[ℝ] ℝ) →ₗ[ℝ] Cov E where
  toFun ξ := Complex.ofRealCLM.comp ξ
  map_add' _ _ := ContinuousLinearMap.ext fun _ => Complex.ofReal_add ..
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => map_smul Complex.ofRealCLM _ _

variable (ξ : E →L[ℝ] ℝ)

open Wirtinger

omit [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
lemma cv_apply (x) : cv ξ x = (ξ x : ℂ) := rfl

def lP : (E →L[ℝ] ℝ) →ₗ[ℝ] Ext E := ((Ext.ι ∘ₗ plus).restrictScalars ℝ) ∘ₗ cv
def lM : (E →L[ℝ] ℝ) →ₗ[ℝ] Ext E := ((Ext.ι ∘ₗ minus).restrictScalars ℝ) ∘ₗ cv

def sig (w : Ext E) (ξ : E →L[ℝ] ℝ) : End ℂ (Ext E) where
  toFun a := I • (lM ξ * a - (hstar w).symm (lP ξ * hstar w a))
  map_add' _ _ := by simp [mul_add, add_sub_add_comm, smul_add]
  map_smul' _ _ := by simp; module

lemma sig_smul (w : Ext E) (r : ℝ) :
    sig w (r • ξ) = (r : ℂ) • sig w ξ := by
  apply LinearMap.ext
  intro a
  have hr (v : Ext E) : r • v = (r:ℂ) • v := by simp
  simp only [sig, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
    hr, smul_mul_assoc]
  module

omit [FiniteDimensional ℝ E] in
lemma conj_minus : Cov.bar (minus (cv ξ)) = plus (cv ξ) := by
  ext x
  simp [plus_apply, minus_apply, cv_apply, map_ofNat, sub_eq_add_neg]

lemma sig_inj (w : Ext E) {m : ℕ} (b : Fin m → E)
    (pos : ∀ z, z ≠ 0 → 0 < density w b z z)
    (r : ℝ) (h : (ξ,r) ≠ 0) (a : Ext E)
    (eq : sig w ξ a + (I * r) • a = 0) : a = 0 := by
  let M := LinearMap.mulLeft ℂ (Ext.ι (minus (cv ξ)))
  let N := (hstar w).symm.toLinearMap ∘ₗ
    LinearMap.mulLeft ℂ (Ext.ι (plus (cv ξ))) ∘ₗ (hstar w).toLinearMap
  classical
  have n y : hstar w (N y) = Ext.ι (plus (cv ξ)) * hstar w y :=
    (hstar w).apply_symm_apply _
  have n2 : N (N a) = 0 := (hstar w).injective (by
    rw [n,n, ← mul_assoc, Ext.ι_sq, zero_mul, map_zero])
  have ad x y : density w b (M x) y = density w b x (N y) := by
    unfold M
    rw [density_def, density_def, LinearMap.mulLeft_apply, map_mul Ext.bar, Ext.bar_ι,
      rev_ι_mul, mul_assoc, conj_minus, n]
  change I • (M a - N a) + _ = 0 at eq
  rw [mul_smul, ← smul_add, sub_add_eq_add_sub] at eq
  have e : M a + (r:ℂ) • a = N a :=
    sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left Complex.I_ne_zero)
  have ort : density w b (M a) (N a) = 0 := by rw [ad,n2,map_zero]
  have dn := congrArg (fun x => density w b x (N a)) e
  rw [map_add, LinearMap.add_apply, ort, zero_add, LinearMap.map_smulₛₗ, Complex.conj_ofReal,
    LinearMap.smul_apply, ← ad] at dn
  have dm := congrArg (density w b (M a)) e
  rw [map_add, map_smul, dn, ort] at dm
  have nn z : 0 ≤ density w b z z :=
    if hz : z = 0 then by rw [hz,map_zero] else (pos z hz).le
  obtain ⟨dm,dn⟩ := (add_eq_zero_iff_of_nonneg (nn _) (nn _)).mp dm
  have xm : M a = 0 := by_contra fun ne => (pos _ ne).ne' dm
  have xn : N a = 0 := by_contra fun ne => (pos _ ne).ne' dn
  by_contra ha
  rw [xm,xn,zero_add] at e
  have r0 := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp e).resolve_right ha)
  suffices z : minus (cv ξ) = 0 by
    have p := plus_add_minus (cv ξ)
    rw [← conj_minus, z, map_zero, add_zero] at p
    exact h (Prod.ext (ContinuousLinearMap.ext fun x => Complex.ofReal_eq_zero.mp
      (DFunLike.congr_fun p.symm x)) r0)
  apply ContinuousLinearMap.ext
  intro x
  have mx : M (Ext.contract x a) = minus (cv ξ) x • a := by
    have c := congrArg (Ext.contract x) xm
    rw [show M a = _ from LinearMap.mulLeft_apply .., Ext.contract_ι_mul, map_zero] at c
    exact (sub_eq_zero.mp c).symm
  have z := ad (Ext.contract x a) a
  rw [xn, map_zero, mx, LinearMap.map_smulₛₗ, LinearMap.smul_apply] at z
  exact (map_eq_zero _).mp ((smul_eq_zero.mp z).resolve_right (pos a ha).ne')

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma sig_smooth {w : G → Ext E} {q : G → E →L[ℝ] ℝ} {U : Set G}
    (hw : ContDiffOn ℝ ∞ w U) (p : ∀ x ∈ U, Positive (w x))
    (hq : ContDiffOn ℝ ∞ q U) (a : Ext E) :
    ContDiffOn ℝ ∞ (fun x => sig (w x) (q x) a) U :=
  (contDiffOn_const (c := I)).smul
    (((lM.toContinuousLinearMap.contDiff.comp_contDiffOn hq).mul
      (contDiffOn_const (c := a))).sub
      (hstar_symm_smooth hw p ((lP.toContinuousLinearMap.contDiff.comp_contDiffOn hq).mul
        (hstar_smooth hw p (contDiffOn_const (c := a))))))

variable {U : Set E} {w : E → Ext E} {r : E → ℂ}

def localD (w : E → Ext E) (r : E → ℂ) (a : E → Ext E) (x : E) :=
  Ext.dbar a x - (r x)⁻¹ • (hstar (w x)).symm
    (Ext.del (fun y => r y • hstar (w y) (a y)) x)

variable (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (p : ∀ x ∈ U, Positive (w x))
  (hr : ContDiffOn ℝ ∞ r U) (nr : ∀ x ∈ U, r x ≠ 0)

include ho hw p hr nr in
lemma localD_smooth {s : Set G} (hs : IsOpen s) (a : G → E → Ext E)
    (ha : ContDiffOn ℝ ∞ (fun z => a z.2 z.1) (U ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun z => localD w r (a z.2) z.1) (U ×ˢ s) := by
  have df (b : G → E → Ext E) (hb : ContDiffOn ℝ ∞ (fun z => b z.2 z.1) (U ×ˢ s)) :
      ContDiffOn ℝ ∞ (fun z => fderiv ℝ (b z.2) z.1) (U ×ˢ s) := by
    intro z hz
    refine (ContDiffAt.fderiv (f := fun p : E × G => b p.2) (n := ∞)
      ?_ contDiffAt_fst (by simp)).contDiffWithinAt
    exact (hb.contDiffAt ((ho.prod hs).mem_nhds hz)).comp (z,z.1)
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))

  have ws : ContDiffOn ℝ ∞ (fun z => w z.1) (U ×ˢ s) :=
    hw.comp contDiffOn_fst fun _ h => h.1
  have ps : ∀ z ∈ U ×ˢ s, Positive (w z.1) := fun _ h => p _ h.1
  have rs : ContDiffOn ℝ ∞ (fun z => r z.1) (U ×ˢ s) :=
    hr.comp contDiffOn_fst fun _ h => h.1
  simp only [localD, Ext.del_symbol, Ext.dbar_symbol]
  apply ContDiffOn.sub
  · exact (((Ext.symbol ∘ₗ minus).restrictScalars
      ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn (df a ha))
  refine (rs.inv (fun _ h => nr _ h.1)).smul (hstar_symm_smooth ws ps ?_)
  exact ((Ext.symbol ∘ₗ plus).restrictScalars
    ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn
      (df (fun g y => r y • hstar (w y) (a g y)) (rs.smul (hstar_smooth ws ps ha)))

variable [Plots E] [IsHolModel E] [CManifold E]

include ho in
lemma phase {a b : E → Ext E} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ∀ x ∈ U, b x = wave ξ x • a x) {x} (hx : x ∈ U) :
    Ext.del b x = wave ξ x • (I • (lP ξ * a x) + Ext.del a x) ∧
    Ext.dbar b x = wave ξ x • (I • (lM ξ * a x) + Ext.dbar a x) := by
  let u : Form E ⟨U,ho⟩ :=
    ofFun (wave ξ) ((smoothOn_iff ho).mpr (contDiff_wave ξ).contDiffOn)
  let v : Form E ⟨U,ho⟩ := ofModel a ((smoothOn_iff ho).mpr ha)
  have t : Tests ⟨U,ho⟩ id x := Tests.id hx
  have e : b =ᶠ[𝓝 x] (u*v).eval id := by
    filter_upwards [t.eventually] with y h
    have hy : y ∈ (⟨U,ho⟩ : Opens E) := h.mem
    unfold u v
    rw [eval_mul, eval_ofFun h, eval_id_ofModel hy, ← Algebra.smul_def]
    exact hb _ h.mem
  change x ∈ (⟨U,ho⟩ : Opens E) at hx
  unfold u v at e
  constructor
  · rw [Ext.del_congr e, ← eval_del _ holAt_id t, del_mul, (hasDeg_ofFun _).sign_eq,
      zpow_zero, one_smul, eval_add, eval_mul, eval_mul, eval_del_ofFun holAt_id t,
      eval_id_ofModel hx, eval_ofFun t, id_eq, eval_del_ofModel _ hx, Function.comp_id,
      (wave_hasFDerivAt ..).fderiv, map_smul, map_smul, map_smul, map_smul,
      smul_mul_assoc, smul_mul_assoc, ← Algebra.smul_def, ← smul_add]
    rfl
  · rw [Ext.dbar_congr e, ← eval_dbar _ holAt_id t, dbar_mul, (hasDeg_ofFun _).sign_eq,
      zpow_zero, one_smul, eval_add, eval_mul, eval_mul, eval_dbar_ofFun holAt_id t,
      eval_id_ofModel hx, eval_ofFun t, id_eq, eval_dbar_ofModel _ hx, Function.comp_id,
      (wave_hasFDerivAt ..).fderiv, map_smul, map_smul, map_smul, map_smul,
      smul_mul_assoc, smul_mul_assoc, ← Algebra.smul_def, ← smul_add]
    rfl

include ho hw p hr nr in
lemma localD_phase {a b : E → Ext E} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ∀ x ∈ U, b x = wave ξ x • a x) {x} (hx : x ∈ U) :
    localD w r b x = wave ξ x • (sig (w x) ξ (a x) + localD w r a x) := by
  have hb' x (hx : x ∈ U) :
      r x • hstar (w x) (b x) = wave ξ x • (r x • hstar (w x) (a x)) := by
    rw [hb x hx, map_smul, smul_comm]
  rw [localD, (phase ξ ho ha hb hx).2,
    (phase ξ ho (hr.smul (hstar_smooth hw p ha))
      (a := fun x => r x • hstar (w x) (a x)) (b := fun x => r x • hstar (w x) (b x)) hb' hx).1,
    mul_smul_comm, smul_comm I (r x), map_smul, map_add, map_smul, map_smul,
    smul_comm (r x)⁻¹, smul_add (r x)⁻¹, inv_smul_smul₀ (nr x hx), localD]
  dsimp only [sig, LinearMap.coe_mk, AddHom.coe_mk]
  module

end PDE

/-! ## Partitions subordinate to frames and charts
Adapted from ManifoldIntegral.
-/

variable [CompactSpace X] {L : Frames X}

structure FPatch (L : Frames X) extends Patch X where
  f : X → ℂ
  hf : ∀ x ∈ e.source, L.frame f x

lemma small (L : Frames X) (x : X) :
    ∃ (n : ℕ) (e : Chart X (Cn n)) (m : ℕ) (b : Basis (Fin m) ℝ (Cn n)) (f : X → ℂ),
      Paired b ∧ x ∈ e.source ∧ MapsTo e e.source (cube (coords b)) ∧
      ∀ y ∈ e.source, L.frame f y := by
  obtain ⟨ι, _, P, h⟩ := exists_patches X
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((h x).symm ▸ one_ne_zero)

  obtain ⟨f,hf⟩ := L.cover x
  let p := P i
  have sub : ∀ᶠ y in 𝓝 x, y ∈ p.K :=
    ((p.smooth_q x).continuousAt.eventually_ne hi).mono fun y ne =>
      by_contra fun hn => ne (p.outside y hn).2
  let U := p.K ∩ (L.dom f : Set X)
  have hx : x ∈ interior U := mem_interior_iff_mem_nhds.mpr (sub.and (L.persist hf))
  refine ⟨_, p.e.restr U, _, p.b, f, p.paired, ?_⟩
  rw [RegChart.restr_source]
  refine ⟨⟨p.sub sub.self_of_nhds, hx⟩, ?_, fun _ hy => (interior_subset hy.2).2⟩
  exact fun _ hy => p.side ⟨_, (interior_subset hy.2).1, rfl⟩

lemma patches (L : Frames X) : ∃ (ι : Type) (_ : Fintype ι) (P : ι → FPatch L),
    ∀ x, ∑ i, (P i).q x = 1 := by
  choose n e m b g hb hx side hg using small L
  let U i := (e i).source
  have op i : IsOpen (U i) := (e i).open_source

  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U op (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨f,sm,sub⟩ := exists_partition isClosed_univ (fun i : I => U i) (fun i => op i) (by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩, h⟩)
  have ex (i : I) : ∃ P : FPatch L, P.q = f i := by
    obtain ⟨p,hp,sp,_,eq⟩ := exists_bump_closed (isClosed_tsupport (f i))
      ((op i).mem_nhdsSet.mpr (sub i))
    have pq (x) : p x * f i x = f i x := by
      by_cases h : f i x = 0
      · rw [h, mul_zero]
      · rw [(eventually_nhdsSet_iff_forall.mp eq x (subset_closure h)).self_of_nhds]
        exact one_mul _
    refine ⟨⟨⟨n i,e i,m i,b i,hb i,tsupport p,(isClosed_tsupport _).isCompact,sp,
      image_subset_iff.mpr (fun _ h => side i (sp h)),f i,sm i,f.nonneg i,p,hp,?_,pq⟩,g i,hg i⟩,rfl⟩
    intro x hx
    have : p x = 0 := by_contra fun h => hx (subset_closure h)
    exact ⟨this, by rw [← pq, this, zero_mul]⟩
  choose P hP using ex
  refine ⟨I, inferInstance, P, fun x => ?_⟩
  simp only [hP]
  simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)

def supported (L : Frames X) (K : Set X) : Submodule ℂ L.forms where
  carrier := {A | ∀ s : Spot X, s.pt ∉ K → A.1 s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun h k s hs => by
    rw [Submodule.coe_add, Pi.add_apply, h s hs, k s hs, zero_add]
  smul_mem' := fun _ _ h s hs => by
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, h s hs, smul_zero]

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma zero_model {K : Set X} (hc : IsClosed K) {A : Raw X}
    (h : ∀ s : Spot X, s.pt ∉ K → A s = 0) {x} (hx : x ∉ K) (f) :
    Models x A f 0 := by
  filter_upwards [tendsto_pt.eventually (hc.isOpen_compl.eventually_mem hx)] with s hs
  rw [h s hs, map_zero, smul_zero]

variable (t : Setting L)

omit [CompactSpace X] in
lemma preserve {K : Set X} (hc : IsClosed K) (A : L.forms)
    (h : A ∈ supported L K) : t.dirac A ∈ supported L K := by
  intro s hs
  obtain ⟨_,hf⟩ := L.cover s.pt
  have z := zero_model hc (A := A.1) h hs
  rw [dirac, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, ((z _).db hf).read,
    ((z _).bs t hf).read]
  simp [adj]

namespace FPatch

variable (P : FPatch L)

open Classical in
def loc (y : Cn P.n) : L.forms →ₗ[ℂ] Ext (Cn P.n) :=
  if hy : y ∈ P.e.target then
    { toFun := fun A => (P.f (P.e.symm y))⁻¹ • A.1 ⟨_, _, _, hy⟩
      map_add' := fun _ _ => smul_add ..
      map_smul' := fun _ _ => smul_comm .. }
  else 0

variable {y : Cn P.n} {A : L.forms}

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma frame (hy : y ∈ P.e.target) : L.frame P.f (P.e.symm y) :=
  P.hf _ (P.e.map_target hy)

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma val (hy : y ∈ P.e.target) (A : L.forms) :
    P.f (P.e.symm y) • P.loc y A = A.1 ⟨_, P.e, y, hy⟩ := by
  rw [loc, dite_eq_left hy]
  exact smul_inv_smul₀ (L.ne_zero (P.frame hy)) _

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma loc_eq (hy : y ∈ P.e.target) {a : Form X}
    (ha : Models (P.e.symm y) A.1 P.f a) :
    P.loc y A = a.eval P.e.symm y := by
  apply smul_right_injective _ (L.ne_zero (P.frame hy))
  dsimp only
  rw [P.val hy]
  exact Models.read (s := ⟨_, P.e, y, hy⟩) ha

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma loc_germ (hy : y ∈ P.e.target) {a : Form X}
    (ha : Models (P.e.symm y) A.1 P.f a) :
    (fun z => P.loc z A) =ᶠ[𝓝 y] a.eval P.e.symm := by
  filter_upwards [P.e.open_target.eventually_mem hy,
    (P.e.symm.continuousAt hy).eventually ha.persist] with z hz h
  exact P.loc_eq hz h

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma smooth (A : L.forms) : ContDiffOn ℝ ∞ (fun y => P.loc y A) P.e.target := by
  intro y hy
  obtain ⟨a,ha⟩ := model A (P.frame hy)
  exact (((smooth_chart P.e a).contDiffAt (P.e.open_target.mem_nhds hy)).congr_of_eventuallyEq
    (P.loc_germ hy ha)).contDiffWithinAt

omit [CompactSpace X] in
lemma loc_db (hy : y ∈ P.e.target) (A : L.forms) :
    P.loc y (db L A) = Ext.dbar (fun z => P.loc z A) y := by
  obtain ⟨a,ha⟩ := model A (P.frame hy)
  rw [P.loc_eq hy (ha.db (P.frame hy)), Ext.dbar_congr (P.loc_germ hy ha)]
  exact eval_dbar _ (P.e.symm_regAt hy) (tests_chart P.e hy)

def r (y : Cn P.n) :=
  t.weight (P.e.symm y) * conj (P.f (P.e.symm y)) * P.f (P.e.symm y)

omit [T2Space X] [CompactSpace X] in
lemma anti_r (hy : y ∈ P.e.target) :
    t.anti P.f (P.e.symm y) * P.r t y = P.f (P.e.symm y) :=
  inv_mul_cancel_left₀ (mul_ne_zero t.weight_pos.ne'
    ((map_ne_zero _).mpr (L.ne_zero (P.frame hy)))) _

omit [T2Space X] [CompactSpace X] in
lemma ne_r (y) (hy : y ∈ P.e.target) : P.r t y ≠ 0 :=
  right_ne_zero_of_mul ((P.anti_r t hy).symm ▸ L.ne_zero (P.frame hy))

omit [CompactSpace X] in
lemma smooth_r : ContDiffOn ℝ ∞ (P.r t) P.e.target := by
  refine (smoothOn_iff P.e.open_target).mp (fun y hy => ?_)
  obtain ⟨u,_,h,_⟩ := t.potential (P.frame hy)
  refine (((expForm (-u)).smoothOn_value trivial).comp (P.e.symm.smoothAt hy)).congr ?_
  filter_upwards [P.e.open_target.eventually_mem hy, (P.e.symm.continuousAt hy).eventually h]
    with z hz e
  exact mul_left_cancel₀ (t.anti_ne (P.frame hz)) (e.trans (P.anti_r t hz).symm)

omit [T2Space X] [CompactSpace X] in
lemma loc_anti (hy : y ∈ P.e.target) {a : Form X}
    (ha : Models (P.e.symm y) A.1 (t.anti P.f) a) :
    P.r t y • P.loc y A = a.eval P.e.symm y := by
  apply smul_right_injective _ (t.anti_ne (P.frame hy))
  dsimp only
  rw [smul_smul, P.anti_r t hy, P.val hy]
  exact Models.read (s := ⟨_, P.e, y, hy⟩) ha

abbrev w := t.ω.form.eval P.e.symm

lemma loc_dirac (hy : y ∈ P.e.target) (A : L.forms) :
    P.loc y (t.dirac A) = localD (P.w t) (P.r t) (fun z => P.loc z A) y := by
  obtain ⟨a,ha⟩ := t.model_anti A (P.frame hy)

  have e :
      (fun z => P.r t z • hstar (P.w t z) (P.loc z A)) =ᶠ[𝓝 y] (t.ω.S a).eval P.e.symm := by
    filter_upwards [P.e.open_target.eventually_mem hy,
      (P.e.symm.continuousAt hy).eventually ha.persist] with z hz h
    rw [← map_smul, P.loc_anti t hz h, t.ω.eval_S P.e hz]
  rw [dirac, LinearMap.add_apply, map_add, P.loc_db hy, localD, Ext.del_congr e,
    ← eval_del _ (P.e.symm_regAt hy) (tests_chart P.e hy), del_S, eval_neg,
    t.ω.eval_S P.e hy, map_neg, ← P.loc_anti t hy (ha.bs t (P.frame hy))]
  unfold w
  rw [LinearEquiv.symm_apply_apply, smul_neg, inv_smul_smul₀ (P.ne_r t y hy), sub_neg_eq_add]

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma outside_loc (A : L.forms) (h : A ∈ supported L P.K) (y) (hy : y ∈ P.e.target)
    (hn : y ∉ P.e '' P.K) : P.loc y A = 0 := by
  rw [loc, dite_eq_left hy]
  have z := h ⟨_, P.e, y, hy⟩ (fun hx => hn ⟨_, hx, P.e.right_inv hy⟩)
  exact (congrArg (_ • ·) z).trans (smul_zero _)

omit [CompactSpace X] in
lemma localize (a : Cn P.n → Ext (Cn P.n)) (ha : ContDiffOn ℝ ∞ a P.e.target)
    (hz : ∀ y ∈ P.e.target, y ∉ P.e '' P.K → a y = 0) :
    ∃ A ∈ supported L P.K, ∀ y ∈ P.e.target, P.loc y A = a y := by
  obtain ⟨v,hv,e⟩ := exists_supportedIn_chart P.e P.compact.isClosed P.sub a
    ((smoothOn_iff P.e.open_target).mpr ha) hz
  let A : Raw X := fun s => P.f s.pt • s.read v
  have m x : Models x A P.f v := Eventually.of_forall (fun _ => rfl)
  have k (s : Spot X) (hs : s.pt ∉ P.K) : A s = 0 := by
    change _ • s.read v = 0
    have z : v.EqAt 0 s.pt := hv _ hs
    rw [s.reads_eq.mpr z, map_zero, smul_zero]
  have sm : A ∈ L.forms := by
    refine mem_forms fun x => ?_
    by_cases hx : x ∈ P.K
    · exact ⟨_, P.hf x (P.sub hx), _, m x⟩
    obtain ⟨_,hf⟩ := L.cover x
    exact ⟨_,hf,_,zero_model P.compact.isClosed k hx _⟩
  exact ⟨⟨A,sm⟩, k, fun y hy => (P.loc_eq hy (m _)).trans (e y hy)⟩

def dloc (y : Cn P.n) := P.r t y • density (P.w t y) P.b

lemma pairing (A B : L.forms) (h : A ∈ supported L P.K) :
    t.ip A B = ∫ y in P.e '' P.K,
      P.dloc t y (P.loc y A) (P.loc y B) ∂(coordMeasure (coords P.b)) := by
  have hp : (t.pair A B).SupportedIn P.K := by
    intro x hx
    obtain ⟨s,rfl⟩ := Spot.exists_pt x
    refine s.reads_eq.mp ?_
    rw [t.read_pair, h s hx, map_zero, map_zero, zero_mul, smul_zero, map_zero]
  rw [ip, manifoldIntegral_eq P.e P.paired P.compact P.sub hp]
  refine MeasureTheory.setIntegral_congr_fun (compact_chart _ P.compact P.sub).measurableSet
    (fun y hy => ?_)
  have mem := image_chart _ P.sub hy
  let s : Spot X := ⟨_,P.e,y,mem⟩
  change Ext.eval P.b (s.read (t.pair A B)) = _
  rw [t.read_pair]
  dsimp only [s]
  rw [← P.val mem, ← P.val mem, Ext.bar_smul, map_smul rev, map_smul (hstar _), smul_mul_assoc,
    mul_smul_comm, ← smul_assoc, smul_eq_mul, smul_smul, map_smul, ← density_def,
    dloc, LinearMap.smul_apply, LinearMap.smul_apply]
  rfl

def chart :
    letI := t.normed
    letI := t.ips
    EllipticChart (Ext (Cn P.n)) t.dirac (coords P.b) P.e.target (P.e '' P.K) :=
  letI := t.normed
  letI := t.ips
  have sm := smooth_chart P.e t.ω.form
  have pw y : y ∈ P.e.target → Positive (P.w t y) := t.ω.positive P.e
  have pos y (hy : y ∈ P.e.target) := fun v =>
    t.ω.density_pos P.e hy P.b P.paired (a := v)
  { isOpen := P.e.open_target
    compact := compact_chart _ P.compact P.sub
    sub := image_chart _ P.sub
    side := P.side
    eval := P.loc
    smooth := P.smooth
    S := supported L P.K
    outside := P.outside_loc
    preserve := t.preserve P.compact.isClosed
    localize := P.localize
    H := P.dloc t
    smooth_H := ((P.smooth_r t).comp contDiffOn_fst fun _ h => h.1).smul
      (density_smooth (sm.comp contDiffOn_fst fun _ h => h.1)
        (fun _ h => pw _ h.1) P.b contDiffOn_snd.fst contDiffOn_snd.snd)
    nondeg := fun y hy v h => by_contra fun ne =>
      smul_ne_zero (P.ne_r t y hy) (pos y hy v ne).ne' h
    pairing := P.pairing t

    smooth_D := fun A h => (localD_smooth P.e.open_target sm pw (P.smooth_r t) (P.ne_r t)
      isOpen_ne (fun z y => P.loc y (A z)) h).congr (fun _ hy => P.loc_dirac t hy.1 _)
    σ := fun y => sig (P.w t y)
    homog := fun _ _ _ _ => sig_smul ..
    smooth_sym := fun _ => sig_smooth (sm.comp contDiffOn_fst fun _ h => h.1)
      (fun _ h => pw _ h.1) contDiffOn_snd _
    phase := fun ξ A _ h y hy =>
      (P.loc_dirac t hy _).trans
        ((localD_phase ξ P.e.open_target sm pw (P.smooth_r t) (P.ne_r t)
          (P.smooth A) h hy).trans (by rw [P.loc_dirac t hy]))
    elliptic := fun y hy z hz => sig_inj z.1 _ _ (pos y hy) z.2 hz }

def timesQ (A : L.forms) : L.forms := by
  refine ⟨fun s => (P.q s.pt : ℂ) • A.1 s, ?_⟩
  intro x f hf
  obtain ⟨a,ha⟩ := model A hf
  refine ⟨P.toPatch.cut a, ?_⟩
  filter_upwards [ha] with s h
  rw [h, smul_comm]
  exact congrArg _ (P.toPatch.eval_cut a (s.e.symm.smoothAt s.hy)).symm

lemma detection :
    letI := t.normed
    letI := t.ips
    Detection t.dirac P.timesQ := by
  let := t.normed
  let := t.ips
  have sm (g : X → ℝ) (hg : ∀ x, SmoothAt g x) :
      ContDiffOn ℝ ∞ (fun y => (↑(g (P.e.symm y)) : ℂ)) P.e.target :=
    RegOn.contDiffOn (k := .smooth) (fun _ hy => (hg _).ofReal.comp (P.e.symm.smoothAt hy))
  refine (P.chart t).detection t.ip_dirac _ _ _ (sm P.p P.smooth_p) (sm P.q P.smooth_q) ?_ ?_ ?_
  · intro y hy hn
    obtain ⟨h1,h2⟩ := P.outside _ (fun hx => hn ⟨_,hx,P.e.right_inv hy⟩)
    exact ⟨Complex.ofReal_eq_zero.mpr h1, Complex.ofReal_eq_zero.mpr h2⟩
  · intro A s hs
    change (P.q s.pt : ℂ) • _ = 0
    rw [(P.outside _ hs).2, Complex.ofReal_zero, zero_smul]

  · intro A y hy
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, P.pq]
    change P.loc y (P.timesQ A) = _ • P.loc y A
    rw [loc, dite_eq_left (image_chart _ P.sub hy)]
    exact smul_comm _ (P.q (P.e.symm y) : ℂ) _

end FPatch

lemma split : t.Split := by
  let := t.normed
  let := t.ips
  refine (Detection.splitting ?_ t.ip_dirac).2
  obtain ⟨ι,_,P,h⟩ := patches L
  have e : (fun A => ∑ i, (P i).timesQ A) = id := by
    funext A
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext s
    rw [Finset.sum_apply]
    change ∑ i, ((P i).q s.pt : ℂ) • A.1 s = A.1 s
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, h, Complex.ofReal_one, one_smul]
  rw [← e]
  exact Detection.sum _ _ fun i => (P i).detection t

/-- Kodaira vanishing: above the middle degree, ∂̅-closed implies ∂̅-exact. -/
public theorem solve {q : ℂ} (hq : 0 < q) {A : L.forms} (hw : t.H A = q • A)
    (h : db L A = 0) :
    ∃ B : L.forms, db L B = A ∧ t.H B = (q - 1) • B :=
  t.solve_of_split t.split hq hw h

end Setting
end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
