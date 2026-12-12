module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Thresholds
public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Koszul
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCR

import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalHodge

/-!
# Removing the canonical twist

The canonical line, and conclusion of the generation argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler Analytic.Form
open Filter TopologicalSpace
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X]

namespace Canonical

variable {n : ℕ}

def B (n : ℕ) : Module.Basis (Fin n) ℂ (Cn n) := Pi.basisFun _ _

def topSet (n : ℕ) : Finset (Fin n ×ₗ Bool) :=
  Finset.univ.image (fun i => toLex (i,false))

def vol (n : ℕ) : Ext (Cn n) :=
  Ext.dzBasis (B n) (topSet n)

def coeff (n : ℕ) : Ext (Cn n) →ₗ[ℂ] ℂ :=
  (Ext.dzBasis (B n)).coord (topSet n)

lemma top_mem (i : Fin n ×ₗ Bool) : i ∈ topSet n ↔ (ofLex i).2 = false := by
  obtain ⟨⟨_,_|_⟩,rfl⟩ := toLex.surjective i <;> simp [topSet]

lemma top_card (n : ℕ) : (topSet n).card = n := by
  rw [topSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun _ _ h => congrArg Prod.fst (toLex.injective h)

lemma count_top (s : Finset (Fin n ×ₗ Bool)) :
    ((n : ℤ) = Ext.count s false ∧ (0 : ℤ) = Ext.count s true) ↔ s = topSet n := by
  have add := Ext.count_add_count s
  have c := top_card n
  have f : Ext.count s false = (s ∩ topSet n).card := by
    unfold Ext.count; congr 1; ext; simp [top_mem]
  constructor
  · rintro ⟨a,b⟩
    have e : s ∩ topSet n = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact e.symm.trans (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
  · rintro rfl
    rw [Finset.inter_self] at f
    constructor <;> omega

lemma vol_type (n : ℕ) : (vol n).HasType n 0 := by
  obtain ⟨a,b⟩ := (count_top (topSet n)).mpr rfl
  rw [a,b]
  exact Ext.hasType_basis ..

lemma biproj (v : Ext (Cn n)) :
    Ext.biproj n 0 v = coeff n v • vol n := by
  refine (Ext.dzBasis (B n)).ext_elem fun s => ?_
  rw [Ext.repr_biproj, map_smul, vol, Module.Basis.repr_self]
  by_cases h : s = topSet n
  · subst s
    simp only [count_top, ite_true, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]; rfl
  · simp only [count_top]; simp [h]

lemma coeff_vol (n : ℕ) : coeff n (vol n) = 1 := by
  simp [vol, coeff]

lemma coeff_twist (v : Ext (Cn n)) :
    coeff n (Ext.twist 1 0 v) = coeff n v := by
  have h := ((count_top (topSet n)).mpr rfl).2
  change (Ext.dzBasis (B n)).repr _ _ = _
  rw [Ext.repr_twist, show Ext.count (topSet n) true = 0 by omega,
    pow_zero, one_pow, mul_one, one_mul]
  rfl

variable {U V : Opens X} (e : Chart X (Cn n))

def scan (a : Form X U) (x : X) := coeff n (a.eval e.symm (e x))

omit [T2Space X] in
lemma scan_hol {a : Form X U} {x} (hx : x ∈ e.source) (hu : x ∈ U)
    (h : ∀ᶠ y in 𝓝 x, (dbar a).ZeroAt y) :
    HolAt (scan e a) x := by
  have t := e.tests_symm hx hu
  have db : ∀ᶠ y in 𝓝 (e x), (dbar a).ZeroAt (e.symm y) :=
    t.smoothAt.continuousAt.eventually (by rw [e.left_inv hx]; exact h)
  suffices HolAt ((coeff n) ∘ (a.eval e.symm)) (e x) from this.comp (e.regAt hx)
  rw [holAt_iff]

  rw [analyticAt_iff]
  filter_upwards [t.eventually, db, e.open_target.eventually_mem (e.map_source hx)]
    with y ty z hy
  have eq : Ext.dbar (a.eval e.symm) y = 0 := by
    rw [← eval_dbar _ (e.symm_regAt hy) ty, EqAt.eval z, eval_zero]
  exact ((coeff n).toContinuousLinearMap.differentiableAt.comp y
    (Ext.differentiableAt_holo (a.differentiableAt_eval ty) eq)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (coeff_twist _).symm)

omit [T2Space X] in
lemma scan_eq_iff {x} (hx : x ∈ e.source) (a : Form X U) (b : Form X V) :
    scan e a x = scan e b x ↔
      (Form.biproj (cdim x) 0 a).EqAt (Form.biproj (cdim x) 0 b) x := by
  have d : cdim x = n := hasDim_iff.mp ⟨e,hx⟩
  have h := e.symm_regAt (e.map_source hx)
  rw [d, eqAt_chart e hx, eval_biproj _ _ _ h, eval_biproj _ _ _ h, biproj, biproj]
  refine ⟨fun z => congrArg (· • vol n) z, fun z => ?_⟩
  have t := congrArg (coeff n) z
  simpa only [map_smul, coeff_vol, smul_eq_mul, mul_one, scan] using t

def volume : Form X e.openSource :=
  pull e (fun _ hx => e.smoothAt hx) (fun _ _ => Set.mem_univ _)
    (constModel ⊤ (vol n))

omit [T2Space X] in
lemma db_volume : dbar (volume e) = 0 := by
  erw [volume, dbar_pull (fun _ hx => e.regAt hx), dbar_constModel, map_zero]

omit [CManifold X] [T2Space X] in
lemma eval_volume {y} (hy : y ∈ e.target) : (volume e).eval e.symm y = vol n := by
  have t : Tests e.openSource e.symm y := ⟨e.symm.smoothAt hy, e.map_target hy⟩
  have eq : e ∘ e.symm =ᶠ[𝓝 y] id := e.eventually_right_inv hy
  erw [volume, eval_pull t, eval_congr _ eq, eval_id_constModel _ (show y ∈ (⊤ : Opens _) from trivial)]

omit [CManifold X] [T2Space X] in
lemma scan_volume {x} (hx : x ∈ e.source) : scan e (volume e) x = 1 := by
  rw [scan, eval_volume _ (e.map_source hx), coeff_vol]

omit [T2Space X] in
lemma type_volume : (volume e).HasType n 0 := by
  refine Form.biproj_eq_self_iff.mp (ext_of_eqAt fun x hx => ?_)
  change x ∈ e.source at hx
  have hy := e.map_source hx
  rw [eqAt_chart e hx, eval_biproj _ _ _ (e.symm_regAt hy), eval_volume e hy]
  exact (vol_type n).biproj_self

def base (x : X) : Chart X (Cn (cdim x)) :=
  (show ∃ e : Chart X (Cn (cdim x)), x ∈ e.source from hasDim_iff.mpr rfl).choose

omit [T2Space X] in
lemma based (x : X) : x ∈ (base x).source :=
  (show ∃ e : Chart X (Cn (cdim x)), x ∈ e.source from hasDim_iff.mpr rfl).choose_spec

def click (a : Form X U) (x : X) := scan (base x) a x

def localFrame := click (volume e)

omit [CManifold X] [T2Space X] in
lemma scan_smul (c : ℂ) (a : Form X U) (x) : scan e (c • a) x = c * scan e a x := by
  rw [scan, scan, eval_smul, map_smul, smul_eq_mul]

omit [T2Space X] in
lemma click_eq {x} (hx : x ∈ e.source) (a : Form X U) :
    click a x = scan e a x * localFrame e x := by
  rw [localFrame, click, click, ← scan_smul,
    scan_eq_iff _ (based x), ← scan_eq_iff e hx, scan_smul, scan_volume _ hx, mul_one]

omit [T2Space X] in
lemma localFrame_ne {x} (hx : x ∈ e.source) : localFrame e x ≠ 0 := by
  have h := click_eq e hx (volume (base x))
  rw [click, scan_volume _ (based x)] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

def line (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X] : Frames X where
  frame f x := ∃ (n : ℕ) (e : Chart X (Cn n)), x ∈ e.source ∧ f = localFrame e
  cover x := ⟨_, _, base x, based x, rfl⟩
  ne_zero := by rintro _ _ ⟨_,_,h,rfl⟩; exact localFrame_ne _ h
  persist := by
    rintro _ _ ⟨_,d,h,rfl⟩
    exact (d.open_source.eventually_mem h).mono fun _ g => ⟨_, d, g, rfl⟩
  ratio := by
    rintro _ _ x ⟨_,d,h,rfl⟩ ⟨_,e,k,rfl⟩
    refine (scan_hol e (a := volume d) k h ?_).congr ?_
    · rw [db_volume]; exact Eventually.of_forall fun _ => EqAt.refl _ _

    · exact (e.open_source.eventually_mem k).mono fun _ hy =>
        (eq_div_iff (localFrame_ne e hy)).mpr (click_eq e hy _).symm

lemma frame {x} (hx : x ∈ e.source) : (line X).frame (localFrame e) x :=
  ⟨_, e, hx, rfl⟩

def ref (x : X) : Spot X := ⟨_, base x, base x x, (base x).map_source (based x)⟩

omit [T2Space X] in
lemma ref_pt (x : X) : (ref x).pt = x := (base x).left_inv (based x)

variable {L : Frames X} {x : X} {f : X → ℂ}

def asSection (A : L.forms) (x : X) := coeff _ (A.1 (ref x))

omit [T2Space X] in
lemma as_section_eq {A : L.forms} {a} (h : Models x A.1 f a) :
    asSection A x = f x * click a x := by
  have hv := around_iff.mp h |>.self_of_nhds (ref x) (ref_pt x)
  rw [asSection, hv, map_smul, ref_pt]
  rfl

lemma hol_section (A : L.forms) (d : db L A = 0) :
    (L.tensor (line X)).IsSection (asSection A) := by
  rintro x _ ⟨f,_,hf,⟨_,g,hg,rfl⟩,rfl⟩
  obtain ⟨a,ha⟩ := model A hf
  have v := ha.db hf
  rw [d] at v
  have z := v.unique Models.zero (L.ne hf)
  refine (scan_hol g hg (by trivial) z).congr ?_
  filter_upwards [ha.persist, L.ne hf, g.open_source.eventually_mem hg] with y h k l
  rw [Pi.div_apply, Pi.mul_apply, as_section_eq h, click_eq g l,
    eq_div_iff (mul_ne_zero k (localFrame_ne g l)), mul_left_comm]

variable [CompactSpace X]

omit [CompactSpace X] in
lemma seed (L : Frames X) (x : X) :
    ∃ A : L.forms, Weight A 0 ∧ Vanishes (db _ A) x ∧ asSection A x ≠ 0 := by
  let d := base x
  obtain ⟨f,hf⟩ := L.cover x
  have hx : x ∈ d.openSource := based x
  obtain ⟨b,hb,ts,_,_,nb⟩ := exists_bump_compact (s := {x})
    (t := (d.openSource : Set X) ∩ L.dom f) isCompact_singleton (by
      rw [nhdsSet_singleton]
      exact inter_mem (d.openSource.isOpen.mem_nhds hx) (L.persist hf))
  rw [nhdsSet_singleton] at nb
  let u := ofFun (U := d.openSource) (fun y => (b y : ℂ)) (fun y _ => (hb y).ofReal)
  have chart y (hy : y ∈ d.openSource) :
      (u * volume d).eval d.symm (d y) = (b y : ℂ) • (volume d).eval d.symm (d y) := by
    erw [eval_mul, eval_ofFun (d.tests_symm hy hy), d.left_inv hy, Algebra.smul_def]
  have supp : (u * volume d).SupportedIn (tsupport b) := by
    intro y hy
    by_cases h : y ∈ d.openSource
    · refine (eqAt_chart d h).mpr ?_
      have z : b y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
      rw [chart _ h, z, Complex.ofReal_zero, zero_smul, eval_zero]
    exact zeroAt_of_notMem h
  obtain ⟨a,sa,ea⟩ := supp.exists_extend (isClosed_tsupport _) (fun _ h => (ts h).1)

  have za (s : Spot X) (hs : s.pt ∉ tsupport b) : s.read a = 0 := by
    rw [s.reads_eq.mpr (sa _ hs), map_zero]
  let A : L.forms := by
    refine ⟨fun s => f s.pt • s.read a, mem_forms fun y => ?_⟩
    by_cases h : y ∈ tsupport b
    · exact ⟨f, (ts h).2, a, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨g,hg⟩ := L.cover y
    refine ⟨g,hg,0,?_⟩
    filter_upwards [tendsto_pt.eventually
      ((isClosed_tsupport b).isOpen_compl.eventually_mem h)] with s hs
    simp [za s hs]
  have m : Models x A.1 f a := Eventually.of_forall fun _ => rfl
  have src := d.openSource.isOpen.eventually_mem hx
  have near : ∀ᶠ y in 𝓝 x, a.EqAt (volume d) y := by
    filter_upwards [src, nb] with y hy e
    refine (ea y).trans ((eqAt_chart d hy).mpr ?_)
    simp [chart y hy,e]
  refine ⟨A, ?_, vanishes_of_model ((m.db hf).congr ?_), ?_⟩
  · intro s
    change extWeight (f s.pt • s.read a) = _
    rw [Nat.cast_zero, zero_smul, map_smul]
    by_cases h : s.pt ∈ tsupport b
    · have du : u.HasDeg 0 := hasDeg_ofFun _
      have deg := du.mul (type_volume d).deg
      have n : s.n = cdim x := by
        have e : cdim s.pt = s.n := hasDim_iff.mp ⟨_,s.e.map_target s.hy⟩
        exact e.symm.trans (hasDim_iff.mp ⟨d,(ts h).1⟩)

      have hd : (s.read a).HasDeg s.n := by
        rw [zero_add,add_zero] at deg
        rw [s.reads_eq.mpr (ea _)]
        exact (show (s.n : ℤ) = (cdim x : ℤ) by omega).symm ▸ deg.eval ..
      rw [extWeight_eq hd]
      simp
    · rw [za s h, map_zero, smul_zero]
  · filter_upwards [near.eventually_nhds, src] with y hy hd
    have e := eqAt_dbar hy trivial hd
    rw [db_volume] at e
    exact e.trans eqAt_zero
  · have eq : click a x = scan d (volume d) x :=
      congrArg _ ((eqAt_chart d hx).mp near.self_of_nhds)
    rw [as_section_eq m, eq, scan_volume _ hx, mul_one]
    exact L.ne_zero hf

theorem generate (L H : Frames X) (k : ℤ) (m : ℕ)
    (iso : H.Isolates) (dim : ∀ x : X, cdim x ≤ m)
    (pos : ∀ j ≤ m, Nonempty (Setting
      (Kodaira.twist (L.tensor ((line X).zpow (-1))) H k j))) :
    GeneratedTwist L H k := by
  intro x
  obtain ⟨A,w,z,h⟩ := seed (Kodaira.twist (L.tensor ((line X).zpow (-1))) H k 0) x
  obtain ⟨B,d,v⟩ := correction _ _ _ m iso dim pos _ _ w z
  refine ⟨asSection B, ?_, fun y f g hf hg => ?_⟩
  · rwa [asSection, v _ (ref_pt x), ← asSection]
  obtain ⟨t,ht⟩ := (line X).cover y
  refine (hol_section B d y _
    ⟨_,t,⟨_,_,⟨f,_,hf,⟨t,ht,rfl⟩,rfl⟩,⟨g,hg,rfl⟩,rfl⟩,ht,rfl⟩).congr ?_
  filter_upwards [(line X).ne ht] with y hy
  simp only [Pi.div_apply, Pi.mul_apply, zpow_neg, zpow_one, Nat.cast_zero, sub_zero]
  rw [mul_right_comm _ (g y ^ k), mul_assoc (f y) _ (t y), inv_mul_cancel₀ hy, mul_one]

end Canonical

/-! ## Domination thresholds -/

section
variable {n : ℕ} {α : Ext (Cn n)}

def PosCone (α : Ext (Cn n)) : Prop :=
  ∀ v, v ≠ 0 → 0 < (flat α v v).re

lemma posCone_of (h : Positive α) : PosCone α :=
  fun v hv => (h.flat_pos v hv).1

lemma cone_nhds (h : PosCone α) : ∀ᶠ β in 𝓝 α, PosCone β := by
  let F : Ext (Cn n) →ₗ[ℝ] (Cn n →L[ℝ] Cov (Cn n)) :=
    { toFun β := (flat β).toContinuousLinearMap
      map_add' _ _ := ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
        by simp [flat_apply]
      map_smul' r β := ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
        by simp [flat_apply] }
  have ct : Continuous (fun z : Ext (Cn n) × Cn n => (flat z.1 z.2 z.2).re) :=
    Complex.continuous_re.comp
      (((F.toContinuousLinearMap.continuous.comp continuous_fst).clm_apply
        continuous_snd).clm_apply continuous_snd)
  have e : ∀ᶠ β in 𝓝 α, ∀ v ∈ Metric.sphere 0 1, 0 < (flat β v v).re := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    have ne : v ≠ 0 := by rintro rfl; simp at hv
    exact ct.continuousAt.eventually (lt_mem_nhds (h v ne))
  filter_upwards [e] with β g
  intro v hv
  have pos := norm_pos_iff.mpr hv
  have m : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg pos.le,
      inv_mul_cancel₀ pos.ne']
  have p := g _ m
  rw [map_smul (flat β), smul_apply, map_smul, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at p
  exact (pos_of_mul_pos_right (pos_of_mul_pos_right p (by positivity)) (by positivity))

end

variable {η ζ : Form X}

omit [T2Space X] in
lemma Curvature.add (h : Curvature η) (g : Curvature ζ) : Curvature (η+ζ) :=
  ⟨by rw [map_add,h.closed,g.closed,add_zero], h.type.add g.type, by rw [map_add,h.real,g.real]⟩

omit [T2Space X] in
lemma Curvature.sub (h : Curvature η) (g : Curvature ζ) : Curvature (η-ζ) :=
  ⟨by rw [map_sub,h.closed,g.closed,sub_self], h.type.sub g.type, by rw [map_sub,h.real,g.real]⟩

omit [T2Space X] in
lemma Curvature.smul (h : Curvature η) (r : ℝ) : Curvature ((r:ℂ) • η) :=
  ⟨by rw [map_smul,h.closed,smul_zero], h.type.smul _, by rw [bar_smul,h.real,Complex.conj_ofReal]⟩

omit [T2Space X] in
lemma curvature_kform (ω : KForm X) : Curvature ω.form := ⟨ω.closed, ω.type, ω.real⟩

def Strict (η : Form X) :=
  ∀ ⦃n⦄ (e : Chart X (Cn n)) y, y ∈ e.target → Positive (η.eval e.symm y)

omit [CManifold X] [T2Space X] in
lemma strict_kform (ω : KForm X) : Strict ω.form := fun _ e _ => ω.positive e

open scoped ComplexOrder

omit [CManifold X] [T2Space X] in
lemma Strict.add (h : Strict η) (g : Strict ζ) : Strict (η+ζ) := by
  intro n e y hy
  rw [eval_add]
  have a := h e y hy
  have b := g e y hy
  exact ⟨a.deg.add b.deg, by rw [map_add,a.real,b.real], by rw [map_add,a.weil_eq,b.weil_eq],
    fun v ne => by rw [map_add]; exact add_pos (a.pos v ne) (b.pos v ne)⟩

omit [CManifold X] [T2Space X] in
lemma Strict.smul (h : Strict η) {r : ℝ} (hr : 0 < r) : Strict ((r:ℂ) • η) :=
  fun _ e y hy => by rw [eval_smul]; exact (h e y hy).smul _ ⟨hr,rfl⟩

omit [T2Space X] in
lemma strict_of_cover (cur : Curvature η)
    (cover : ∀ x : X, ∃ (n : ℕ) (e : Chart X (Cn n)),
      x ∈ e.source ∧ PosCone (η.eval e.symm (e x))) :
    Strict η := by
  intro n g y hy
  obtain ⟨_,e,h,p⟩ := cover (g.symm y)
  have r : Ext.bar (η.eval e.symm (e (g.symm y))) = _ := (eval_bar ..).symm
  rw [cur.real] at r
  have t := cur.type.eval (e.symm_regAt (e.map_source h))
  refine positive_of_chart (g.symm.holIsoAt hy).holImmersionAt e h ⟨t.deg, r, ?_, ?_⟩
  · rw [weil_def, ← Ext.weil_eq_pull J_apply, t.weil_eq, sub_self, zpow_zero, one_smul]
  · intro v ne
    rw [← flat_apply]
    refine ⟨p v ne, ?_⟩
    rw [flat_apply]
    exact (Complex.conj_eq_iff_im.mp (by rw [← Ext.eval_bar, r])).symm

variable [CompactSpace X]

omit [T2Space X] in
lemma strict_large (ω : KForm X) (cur : Curvature η) :
    ∃ r : ℝ, Strict (η + (r : ℂ) • ω.form) := by
  let family (r : ℝ) := (r : ℂ) • η + ω.form
  have e : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (Set.univ : Set X),
      ∃ (n : ℕ) (g : Chart X (Cn n)), x ∈ g.source ∧
        PosCone ((family r).eval g.symm (g x)) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨n,g,h⟩ := CManifold.exists_dim x
    have ct (a : Form X) :
        ContinuousAt (fun z : ℝ × X => a.eval g.symm (g z.2)) (0,x) :=
      (a.smoothAt_eval (tests_chart g (g.map_source h))).continuousAt.comp (x := (0,x)) (f := fun z => g z.2)
        ((g.continuousAt h).comp (f := Prod.snd) continuousAt_snd)
    have c : ContinuousAt (fun z : ℝ × X => (family z.1).eval g.symm (g z.2)) (0,x) := by
      simp only [family, eval_add, eval_smul]
      exact ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.smul (ct η)).add (ct _)
    have p : PosCone ((family 0).eval g.symm (g x)) := by
      simpa only [family, Complex.ofReal_zero, zero_smul, zero_add]
        using posCone_of (ω.positive g (g.map_source h))
    filter_upwards [c.eventually (cone_nhds p), continuousAt_snd.eventually
      (g.open_source.eventually_mem h)] with z hz hx
    exact ⟨n,g,hx,hz⟩
  obtain ⟨u,hu,h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (e.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < u at hu
  have g := (strict_of_cover ((cur.smul u).add (curvature_kform ω))
    (fun x => h x trivial)).smul (inv_pos.mpr hu)
  rw [smul_add, Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hu.ne')] at g
  exact ⟨_, by simpa only [← Complex.ofReal_inv] using g⟩

omit [T2Space X] [CompactSpace X] in
lemma Frames.HasMetric.setting {L : Frames X} (h : L.HasMetric η) (p : Strict η) :
    Nonempty (Setting L) := by
  obtain ⟨φ,r⟩ := h
  exact ⟨⟨⟨η,r.curvature.closed, fun e _ hy => p e _ hy⟩, φ, r⟩⟩

lemma generation (ω : KForm X) (L H : Frames X) (k : ℤ) (m : ℕ)
    (dim : ∀ x : X, cdim x ≤ m) (i : H.Isolates) (h : H.HasMetric ω.form)
    (g : (L.tensor ((Canonical.line X).zpow (-1))).HasMetric η)
    (r : ℝ) (hr : Strict (η + (r:ℂ) • ω.form)) (large : r + m < k) :
    GeneratedTwist L H k := by
  apply Canonical.generate L H k m i dim
  intro j hj
  apply (g.tensor (h.zpow (k-j))).setting
  have s : 0 < (k:ℝ) - j - r := by
    have b : (j:ℝ) ≤ m := by exact_mod_cast hj
    linarith
  have p := hr.add ((strict_kform ω).smul s)
  push_cast at p ⊢
  rwa [add_assoc, ← add_smul, add_sub_cancel] at p

/-- High twists are globally generated. -/
theorem high (ω : KForm X) (L H : Frames X) (i : H.Isolates) (h : H.HasMetric ω.form) :
    ∀ᶠ k : ℕ in atTop, GeneratedTwist L H k := by
  obtain ⟨η,c,g⟩ := (L.tensor ((Canonical.line X).zpow (-1))).metric
  obtain ⟨r,hr⟩ := strict_large ω c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r + dimBound X))]
    with k hk
  exact generation ω L H k _ cdim_le i h g r hr (by simpa using hk)

/-- Quantitative criterion in terms of lower curvature of
the anticanonical line. -/
theorem generationBound (ω : KForm X) (m : ℕ) (r : ℝ)
    (dim : ∀ x : X, cdim x ≤ m)
    (g : ((Canonical.line X).zpow (-1)).HasMetric ζ)
    (hr : Strict (ζ + (r:ℂ) • ω.form)) :
    GenerationBound ω (r + m + 2) := by
  intro L H i h η _ hl p
  apply generation ω L H (-1) m dim i h (hl.tensor g) (- (m:ℝ) - 2)
  · have a : Strict (η - ((r + m + 2 : ℝ) : ℂ) • ω.form) := @p
    convert a.add hr using 1
    push_cast; module
  · push_cast; linarith

theorem exists_bound (ω : KForm X) : ∃ C, GenerationBound ω C := by
  obtain ⟨_,c,g⟩ := ((Canonical.line X).zpow (-1)).metric
  obtain ⟨_,h⟩ := strict_large ω c
  exact ⟨_, generationBound ω _ _ cdim_le g h⟩

omit [T2Space X] [CompactSpace X] in
lemma ddbar_smul (c : ℂ) (u : Form X) : ddbar (c • u) = c • ddbar u := by
  rw [ddbar, ddbar, map_smul, map_smul, smul_comm]

open Complex (I)

lemma ddbar_exact (ω : KForm X) (c : Curvature η) (h : ∃ β : Form X, d β = η) :
    ∃ u : Form X, u.HasDeg 0 ∧ bar u = u ∧ ddbar u = η := by
  obtain ⟨β,e⟩ := h
  let a := ω.G η
  have t : a.HasType 1 1 := ⟨ω.G_deg c.type.deg, ω.G_hdeg c.type.hdeg⟩
  have dc : d a = 0 := by unfold a; rw [← ω.G_d, c.closed, map_zero]
  have p : ω.P η = 0 := by rw [← e, ω.P_d]
  have g : d (ω.η a) = η := by rw [show ω.η a = ω.K η from (ω.K_apply _).symm,
    ω.d_K_closed c.closed, p, sub_zero]
  rw [ω.η_apply, (t.hdeg.d_eq_zero.mp dc).1, map_zero, zero_sub, map_smul, map_neg,
    ← del_add_dbar, del_del, zero_add, dbar_del, neg_neg] at g
  let v := (-4 * Real.pi : ℂ) • ω.Λ a
  have d0 : v.HasDeg 0 := (ω.Λ_deg t.deg).smul _
  have r : ddbar v = η := by
    refine Eq.trans ?_ g
    rw [ddbar_smul, ddbar, smul_smul]
    congr 1
    field_simp
    ring
  refine ⟨(2:ℂ)⁻¹ • (v + bar v), (d0.add d0.bar).smul _, ?_, ?_⟩
  · rw [bar_smul, map_add, bar_bar, map_inv₀, map_ofNat, add_comm]
  · rw [ddbar_smul, ddbar_add, ddbar_bar, r, c.real]
    module

theorem Existence.of_hypotheses : Existence := by
  intro _ _ _ _ _ _ ω
  exact exists_bound ω

theorem Results.of_hypotheses (detect : IntegralClassDetects) : Results where
  reference _ := FS.reference
  high ω L H := Kodaira.high ω L H
  metric L := L.metric
  prescribe ω L a b ca h cb eq := by
    have c := cb.sub ca
    have z : integralClass 2 (b-a) = 0 := by
      apply add_right_cancel (b := integralClass 2 a)
      rw [← integralClass_add 2 c.closed ca.closed, sub_add_cancel, zero_add, eq]
    obtain ⟨u,d,r,e⟩ := ddbar_exact ω c (detect _ 2 _ c.type.deg c.closed z)
    simpa only [e, add_sub_cancel] using h.shift d r

end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
