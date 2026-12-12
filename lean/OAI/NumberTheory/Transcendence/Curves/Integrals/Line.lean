module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Pole

/-!
# Comparison for punctured lines

We bridge dlog holonomy on the punctured plane with algebraic path comparisons
on the corresponding affine curve. The dlog forms around the punctures give a
basis of de Rham cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic KaehlerDifferential Polynomial

variable {α k : Type} [Field k] (p : α ↪ k)

/-- Map punctures through an embedding. -/
def poleMap {K : Type} [Field K] (ι : k →+* K) : α ↪ K :=
  p.trans ⟨ι, ι.injective⟩

@[simp] theorem poleMap_apply {K : Type} [Field K] (ι : k →+* K) (i) :
    poleMap p ι i = ι (p i) := rfl

variable [Finite α]

/-- Algebraic line punctured at specified rational points. -/
def poleLine : Line k := .punctured (Set.finite_range p).toFinset

theorem poleLine_eval {M : Type*} [CommRing M] (ι : k →+* M) (z : M) :
    IsUnit ((poleLine p).d.eval₂ ι z) ↔ ∀ i, IsUnit (z - ι (p i)) := by
  simp [poleLine, Line.punctured, eval₂_finsetProd]

/-- Point of the punctured line. -/
def polePt {M : Type*} [CommRing M] (ι : k →+* M) (z : M)
    (hz : ∀ i, IsUnit (z - ι (p i))) : Sol ι (poleLine p).R :=
  (poleLine p).eval ι z ((poleLine_eval ..).mpr hz)

@[simp] theorem polePt_t {M : Type*} [CommRing M] (ι : k →+* M) (z : M) (hz) :
    polePt p ι z hz (poleLine p).t = z :=
  Line.eval_t ..

theorem isUnit_t_sub {M : Type*} [CommRing M] {ι : k →+* M}
    (x : Sol ι (poleLine p).R) (i : α) : IsUnit (x (poleLine p).t - ι (p i)) :=
  (poleLine_eval ..).mp (Line.eval_isUnit _ x) i

/-- The unit vanishing at the puncture in the ambient affine line. -/
def poleUnit (i : α) : (poleLine p).Rˣ :=
  (isUnit_t_sub p (ι := algebraMap k (poleLine p).R)
    ⟨RingHom.id _, fun _ => rfl⟩ i).unit

theorem poleUnit_val (i : α) :
    (poleUnit p i : (poleLine p).R) = (poleLine p).t - algebraMap _ _ (p i) := rfl

/-- The dlog letters. -/
def poleDlog (i : α) : Ω[(poleLine p).R⁄k] :=
  (poleUnit p i)⁻¹.val • D k _ (poleLine p).t

theorem poleDlog_eq (i : α) :
    poleDlog p i = ((poleUnit p i)⁻¹).val • D k _ (poleUnit p i).val := by
  simp [poleUnit_val, poleDlog]

variable (ι : k →+* ℂ)

theorem U_poleLine :
    U ((poleLine p).poles ι) = poleDomain (poleMap p ι) := by
  ext
  simp only [U, Set.mem_compl_iff, Finset.mem_coe, Line.mem_poles,
    mem_poleDomain, poleMap_apply]
  simpa only [isUnit_iff_ne_zero, sub_ne_zero] using poleLine_eval p ι _

/-- Homeomorphism on points. -/
def poleEquiv : Sol ι (poleLine p).R ≃ₜ poleDomain (poleMap p ι) where
  toFun x := ⟨x (poleLine p).t, (mem_poleDomain ..).mpr fun i =>
    sub_ne_zero.mp (isUnit_t_sub p x i).ne_zero⟩
  invFun z := polePt p ι z (fun i => (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  left_inv _ := Line.sol_ext _ (polePt_t ..)
  right_inv _ := Subtype.ext (polePt_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := by
    have : Topology.IsOpenEmbedding (fun x : Sol ι (poleLine p).R => x (poleLine p).t) :=
      (Sol.polynomialHomeo ι).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ (poleLine p).d)
    rw [this.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : poleDomain (poleMap p ι) → ℂ)).congr
      (fun z => (polePt_t p ι z.val _).symm)

theorem poleEquiv_apply (x) :
    (poleEquiv p ι x : ℂ) = x (poleLine p).t := rfl

@[simp] theorem poleEquiv_symm_t (z) :
    (poleEquiv p ι).symm z (poleLine p).t = z :=
  congrArg Subtype.val ((poleEquiv p ι).apply_symm_apply _)

theorem hol_poleEquiv (x) : HolAt (poleEquiv p ι) x :=
  (Sol.regAt_apply _ _).subtype_mk _

theorem pathConnected_poleLine : PathConnectedSpace (Sol ι (poleLine p).R) :=
  (poleEquiv p ι).symm.surjective.pathConnectedSpace (poleEquiv p ι).symm.continuous

variable {ι}

theorem oneForm_poleDlog (i) :
    oneForm ι (poleDlog p i) =
      OneForm.pull _ (hol_poleEquiv p ι) (poleForm (poleMap p ι) i) := by
  ext f z hf
  have := (hol_poleEquiv p ι _).comp hf
  have hi : f z ((poleUnit p i)⁻¹).val = (f z (poleLine p).t - ι (p i))⁻¹ := by
    rw [← show f z (poleUnit p i).val = f z (poleLine p).t - ι (p i) from by simp [poleUnit_val]]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ this, div_eq_inv_mul, poleDlog,
    oneForm_eval_smul, oneForm_eval_D _ hf, hi]
  rfl

section

variable [CurveTopo]

attribute [local instance] analyticCurve

theorem poleHolonomy_map {x y : Sol ι (poleLine p).R} (γ : πpath x y) (b : Bound) :
    poleHolonomy (poleMap p ι) b (γ.map (poleEquiv p ι)) =
      regularHolonomy (poleDlog p) b γ := by
  rw [poleHolonomy, holonomy_map _ _ _ _ (hol_poleEquiv p ι)]
  unfold regularHolonomy
  congr 1
  exact funext fun _ => (oneForm_poleDlog p _).symm

theorem ordinaryRat_poleEquiv (x y : Sol ι (poleLine p).R) (n : ℕ) :
    ordinaryRat (poleMap p ι) (poleEquiv p ι x) (poleEquiv p ι y) n =
      Submodule.span ℚ (Set.range (fun γ : πpath x y =>
        regularHolonomy (poleDlog p) (.fin n) γ)) := by
  rw [ordinaryRat, ← (PathBasis.viaHomeo (poleEquiv p ι) x y).surjective.range_comp]
  simp_rw [← poleHolonomy_map]
  rfl

variable [DecidableEq α] [FreeLine] (ι)

theorem poleLine_normal :
    ∃ b : PathBasis (Sol ι (poleLine p).R) α, ∀ x i j,
      b.firstPeriod (poleDlog p) x i j = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := exists_normal_pole_basis (poleMap p ι)
  refine ⟨b.comapHomeo (poleEquiv p ι), fun x i j => ?_⟩
  have := poleHolonomy_map p ((b.comapHomeo (poleEquiv p ι)).gen x j) .top
  rw [b.map_comapHomeo_gen] at this
  rw [← h (poleEquiv p ι x)]
  replace this := congrArg (fun s => s [i]) this.symm
  have t : Bound.top.Allows [i].length := trivial
  rw [regularHolonomy_apply _ _ t, poleHolonomy, holonomy_apply _ _ t] at this
  exact this

omit [DecidableEq α] in
include ι in
theorem poleDlog_basis [Perfect] : IsFormBasis (poleDlog p) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨b, h⟩ := poleLine_normal p ι
  have := pathConnected_poleLine p ι
  obtain ⟨_, hh⟩ := b.exists_isFormBasis
  have := Module.Finite.of_basis hh.basis
  let x : Sol ι (poleLine p).R := Classical.ofNonempty
  have hi : LinearIndependent k (fun i => classOf k _ (poleDlog p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    let g := (LoopChar.eval (b.gen x j)).comp (HdR.integral x)
    have hg (i) : g (classOf k _ (poleDlog p i)) = if i = j then tatePeriod else 0 :=
      h x i j
    replace hf := congrArg g hf
    simp only [map_sum, map_smulₛₗ, hg, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hf
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hf).resolve_right tatePeriod_ne_zero)
  exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by rw [b.finrank_hdR, Nat.card_eq_fintype_card])⟩

end

theorem exists_polePt {z : poleDomain (poleMap p ι)} (hz : (z : ℂ) ∈ Set.range ι) :
    ∃ x : Sol (RingHom.id k) (poleLine p).R, poleEquiv p ι (x.map ι) = z := by
  obtain ⟨a, ha⟩ := hz
  have h (i) : IsUnit (a - p i) := by
    refine (sub_ne_zero.mpr ?_).isUnit
    rintro rfl
    exact ne_pole _ z i ha.symm
  refine ⟨polePt p (RingHom.id k) a h, Subtype.ext ?_⟩
  exact (congrArg ι (polePt_t ..)).trans ha

section

variable {p : α ↪ ℂ} {x y : poleDomain p} [CurveTopo] [IteratedComparison]

theorem ordinaryRat_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    {n : ℕ} {v : TWords ℂ α n} (hv : v ∈ ordinaryRat p x y n)
    (w : Word α n) :
    v w ∈ periodField := by
  obtain ⟨p, rfl⟩ : ∃ q : α ↪ qbar, poleMap q (algebraMap qbar ℂ) = p :=
    ⟨⟨fun i => ⟨_, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_polePt p (z := x) ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨y, rfl⟩ := exists_polePt p (z := y) ⟨⟨_, hy⟩, rfl⟩
  rw [ordinaryRat_poleEquiv] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨γ, rfl⟩ := h
    rw [regularHolonomy_apply _ _ w.2]
    exact regularWord.mem_periodField γ _ (fun a => (x a).property) (fun a => (y a).property)
  | zero => simp
  | add _ _ _ _ hv hu => rw [Series.add_apply]; exact periodField.add_mem hv hu
  | smul a _ _ hv =>
    rw [Series.smul_apply, Rat.smul_def]
    exact periodField.mul_mem (by simp) hv

theorem IsPathMatrix.period [DecidableEq α] {n P} (h : IsPathMatrix p x y n P)
    (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar) (i j) :
    P.P i j ∈ periodField := by
  rw [← wordColumn_coeff]
  exact ordinaryRat_period hp hx hy (h.column_mem j) i

theorem poleHolonomy_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    (γ : πpath x y) (l) :
    poleHolonomy p .top γ l ∈ periodField := by
  have := ordinaryRat_period hp hx hy (poleHolonomy_mem p l.length γ) ⟨l, le_rfl⟩
  simpa [poleHolonomy, holonomy_apply] using this

end

end OAI.NumberTheory.Transcendence.Curves
