module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.FunctionField

/-!
# Divisors

For curve geometry (Paper 5) and Abel calculation.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Filter Analytic Topology

/-! ## Generic divisors -/

section
variable {α : Type}

/-- Degree. -/
def deg : (α →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id _

lemma deg_eq_sum (D : α →₀ ℤ) :
    deg D = ∑ x ∈ D.support, D x := rfl

@[simp] lemma deg_single (x : α) (n : ℤ) :
    deg (Finsupp.single x n) = n := by simp [deg]

lemma deg_eq_of_support_subset (D : α →₀ ℤ) (s : Finset α)
    (h : D.support ⊆ s) : deg D = ∑ x ∈ s, D x :=
  Finset.sum_subset h fun _ _ h => Finsupp.notMem_support_iff.mp h

lemma deg_nonneg {D : α →₀ ℤ} (h : 0 ≤ D) : 0 ≤ deg D :=
  Finset.sum_nonneg fun x _ => h x

lemma deg_pos {D : α →₀ ℤ} (h : 0 < D) : 0 < deg D :=
  Finset.sum_pos (fun x hx => (h.le x).lt_of_ne (Finsupp.mem_support_iff.mp hx).symm)
    (Finsupp.support_nonempty_iff.mpr h.ne')

lemma deg_strictMono : StrictMono (deg (α := α)) :=
  fun _ _ h => by simpa only [map_sub,sub_pos] using deg_pos (sub_pos.mpr h)

lemma eq_of_le_of_deg_eq {D E : α →₀ ℤ} (h : D ≤ E) (he : deg D = deg E) : D = E :=
  by_contra fun hn => (deg_strictMono (h.lt_of_ne hn)).ne he

variable {k : Type} [Field k]

/-- Multiplicative evaluation at divisor. -/
def prodD (f : α → k) (D : α →₀ ℤ) : k :=
  D.prod fun x n => f x ^ n

variable {D E : α →₀ ℤ} {f g : α → k}

lemma prodD_ne_zero : prodD f D ≠ 0 ↔ ∀ x ∈ D.support, f x ≠ 0 := by
  rw [prodD,Finsupp.prod,Finset.prod_ne_zero_iff]
  exact forall₂_congr fun x hx => zpow_ne_zero_iff (Finsupp.mem_support_iff.mp hx)

lemma prodD_eq_prod (f : α → k) (D : α →₀ ℤ) (s : Finset α) (h : D.support ⊆ s) :
    prodD f D = ∏ x ∈ s, f x ^ D x :=
  Finset.prod_subset h fun _ _ hx => by simp only [Finsupp.notMem_support_iff.mp hx, zpow_zero]

lemma prodD_congr (h : ∀ x ∈ D.support, f x = g x) :
    prodD f D = prodD g D :=
  Finset.prod_congr rfl fun x hx => by simp only [h x hx]

@[simp] lemma prodD_zero (f : α → k) : prodD f 0 = 1 := by simp [prodD]

@[simp] lemma prodD_single (f : α → k) (x : α) (n : ℤ) :
    prodD f (Finsupp.single x n) = f x ^ n := by
  simp [prodD]

@[simp] lemma prodD_neg (f : α → k) (D : α →₀ ℤ) : prodD f (-D) = (prodD f D)⁻¹ := by
  simp [prodD,Finsupp.prod]

lemma prodD_add_of_left (E : α →₀ ℤ) (h : prodD f D ≠ 0) :
    prodD f (D + E) = prodD f D * prodD f E := by
  classical
  rw [prodD_eq_prod _ _ _ Finsupp.support_add,
    prodD_eq_prod f D _ Finset.subset_union_left,
    prodD_eq_prod f E _ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  rw [Finsupp.add_apply]
  by_cases hx : D x = 0
  · rw [hx,zero_add,zpow_zero,one_mul]
  · exact zpow_add₀ (prodD_ne_zero.mp h x (Finsupp.mem_support_iff.mpr hx)) _ _

lemma prodD_add_of_right (D : α →₀ ℤ) (h : prodD f E ≠ 0) :
    prodD f (D + E) = prodD f D * prodD f E := by
  rw [add_comm,prodD_add_of_left D h,mul_comm]

lemma prodD_mul (f g : α → k) (D : α →₀ ℤ) :
    prodD (fun x => f x * g x) D = prodD f D * prodD g D := by
  simp only [prodD,Finsupp.prod,mul_zpow, Finset.prod_mul_distrib]

lemma prodD_zpow (f : α → k) (D : α →₀ ℤ) (n : ℤ) :
    prodD (fun x => f x ^ n) D = (prodD f D) ^ n := by
  simp only [prodD,Finsupp.prod, ← Finset.prod_zpow, ← zpow_mul, mul_comm n]

lemma prodD_pow (f : α → k) (D : α →₀ ℤ) (n : ℕ) :
    prodD (fun x => f x ^ n) D = (prodD f D) ^ n := by
  simpa only [zpow_natCast] using prodD_zpow f D n

lemma prodD_const (D : α →₀ ℤ) {c : k} (hc : c ≠ 0) :
    prodD (fun _ => c) D = c ^ deg D := by
  classical
  rw [deg_eq_sum, prodD_eq_prod _ _ D.support (by rfl)]
  generalize D.support = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ hc]

lemma prodD_zsmul (f : α → k) (D : α →₀ ℤ) (n : ℤ) :
    prodD f (n • D) = (prodD f D) ^ n := by
  rw [prodD_eq_prod _ _ D.support, prodD_eq_prod f D D.support (by rfl),
    ← Finset.prod_zpow]
  · simp only [Finsupp.smul_apply, smul_eq_mul,mul_comm n,zpow_mul]
  · exact Finsupp.support_smul

lemma prodD_nsmul (f : α → k) (D : α →₀ ℤ) (n : ℕ) :
    prodD f (n • D) = (prodD f D) ^ n := by
  simpa only [natCast_zsmul,zpow_natCast] using prodD_zsmul f D n

lemma prodD_add_nonneg (f : α → k) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    prodD f (D + E) = prodD f D * prodD f E := by
  classical
  rw [prodD_eq_prod _ _ _ Finsupp.support_add,
    prodD_eq_prod f D _ Finset.subset_union_left,
    prodD_eq_prod f E _ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le (hD x)
  obtain ⟨b,hb⟩ := Int.eq_ofNat_of_zero_le (hE x)
  rw [Finsupp.add_apply, ha,hb, ← Nat.cast_add,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]

lemma prodD_sum_nonneg {ι : Type} (f : α → k) {s : Finset ι} {d : ι → α →₀ ℤ}
    (h : ∀ i ∈ s, 0 ≤ d i) :
    prodD f (∑ i ∈ s, d i) = ∏ i ∈ s, prodD f (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hn ih =>
      rw [Finset.forall_mem_insert] at h
      rw [Finset.sum_insert hn, Finset.prod_insert hn,
        prodD_add_nonneg _ h.1 (Finset.sum_nonneg h.2), ih h.2]

end

/-! ## Divisors over algebraic numbers -/

variable {X Y : Curve}

abbrev Divs (X : Curve) := X.P →₀ ℤ

open Classical in
/-- Multiplicity-weighted fiber, zeroed on constant maps. -/
def fiberD (p : X.X ⟶ Y.X) (y : Y.P) : X.Divs :=
  if Nonconstant p then
    ∑ᶠ x : X.P, if p.pt x = y then Finsupp.single x (mult p.pt (X.atC x) : ℤ) else 0
  else 0

/-- Principal divisor of rational function; for zero function
set to zero. -/
def divf (f : X.Fr) : X.Divs :=
  fiberD (pen f) P1.pt0 - fiberD (pen f) P1.ptInfty

/-- Ramification divisor (only used on nonconstant maps). -/
def ramD (p : X.X ⟶ Y.X) : X.Divs :=
  ∑ᶠ x : X.P, Finsupp.single x ((mult p.pt (X.atC x) : ℤ) - 1)

/-- Log-canonical divisor belonging to rational function:
ramification minus zero and infinity fibers (divisor of dlog). -/
def logDiv (t : X.Fr) : X.Divs :=
  ramD (pen t) - fiberD (pen t) P1.pt0 - fiberD (pen t) P1.ptInfty

section
variable [Points]

namespace Nonconstant

variable {p : X.X ⟶ Y.X} (hp : Nonconstant p)

lemma fiberD_sum (y : Y.P) :
    fiberD p y = ∑ x ∈ (hp.finite_fiber y).toFinset,
      Finsupp.single x (mult p.pt (X.atC x) : ℤ) := by
  classical
  rw [fiberD, ite_eq_left hp,
    finsum_eq_sum_of_support_subset _ (s := (hp.finite_fiber y).toFinset)]
  · exact Finset.sum_congr rfl fun _ hx => ite_eq_left ((Set.Finite.mem_toFinset _).mp hx)
  · rw [Set.Finite.coe_toFinset]
    intro _ h
    exact of_not_not fun h' => h (ite_eq_right h')

lemma sum_mult (y : Y.P) :
    ∑ x ∈ (hp.finite_fiber y).toFinset, mult p.pt (X.atC x) = degree p.pt := by
  rw [← hp.branched.sum_mult (Y.atC y)]
  apply Finset.sum_bij (fun x _ => X.atC x)
  · intro x
    simp only [Set.Finite.mem_toFinset,Set.mem_preimage,Set.mem_singleton_iff,pt_atC]
    exact congrArg Y.atC
  · exact fun _ _ _ _ e => X.atC_injective e
  · intro x hx
    replace hx : p.pt x = Y.atC y := by simpa using hx
    obtain ⟨x,rfl⟩ := hp.algebraic hx
    rw [pt_atC] at hx
    exact ⟨x,(Set.Finite.mem_toFinset _).mpr (Y.atC_injective hx),rfl⟩
  · intros; rfl

include hp

open Classical in
lemma fiberD_apply (y : Y.P) (x : X.P) :
    fiberD p y x = if p.pt x = y then (mult p.pt (X.atC x) : ℤ) else 0 := by
  simp [hp.fiberD_sum, Finsupp.single_apply]

lemma deg_fiberD (y : Y.P) : deg (fiberD p y) = degree p.pt := by
  rw [hp.fiberD_sum,map_sum, ← hp.sum_mult y]
  simp

lemma ramD_apply (x : X.P) :
    ramD p x = (mult p.pt (X.atC x) : ℤ) - 1 := by
  classical
  let h := hp.branched.finite_branch.preimage X.atC_injective.injOn
  rw [ramD, finsum_eq_sum_of_support_subset _ (s := insert x h.toFinset)]
  · simp [Finsupp.single_apply]
  · intro y hy
    apply Finset.mem_insert_of_mem
    rw [Set.Finite.mem_toFinset]
    intro e
    exact hy (by simp [e])

lemma ramD_nonneg : 0 ≤ ramD p := fun x => by
  rw [hp.ramD_apply]
  change (0 : ℤ) ≤ _
  simpa using sub_nonneg.mpr (Int.ofNat_le.mpr (hp.branched.mult_pos (X.atC x)))

end Nonconstant

end

lemma fiberD_of_const {p : X.X ⟶ Y.X} (hp : ¬Nonconstant p) (y : Y.P) :
    fiberD p y = 0 := by rw [fiberD, ite_eq_right hp]

lemma divf_of_const {f : X.Fr} (hf : ¬Nonconstant (pen f)) :
    divf f = 0 := by rw [divf, fiberD_of_const hf, fiberD_of_const hf, sub_self]

@[simp] lemma divf_algebraMap (z : qbar) :
    divf (algebraMap qbar X.Fr z) = 0 :=
  divf_of_const ((not_nonconstant_pen _).mpr ⟨z,rfl⟩)

@[simp] lemma divf_zero : divf (0 : X.Fr) = 0 := by
  simpa only [map_zero] using divf_algebraMap (X := X) 0

@[simp] lemma divf_one : divf (1 : X.Fr) = 0 := by
  simpa only [map_one] using divf_algebraMap (X := X) 1

section
variable [Points] {f g : X.Fr} {x : X.P}

@[simp] lemma deg_divf (f : X.Fr) : deg (divf f) = 0 := by
  by_cases h : Nonconstant (pen f)
  · rw [divf,map_sub,h.deg_fiberD,h.deg_fiberD,sub_self]
  · rw [divf_of_const h,map_zero]

omit [Points] in
private lemma distinct : P1.pt0 ≠ P1.ptInfty := P1.aff_ne_ptInfty 0

lemma divf_neg_iff : divf f x < 0 ↔ (pen f).pt x = P1.ptInfty := by
  by_cases h : Nonconstant (pen f)
  · rw [divf,Finsupp.sub_apply,h.fiberD_apply,h.fiberD_apply]
    by_cases hx : (pen f).pt x = P1.ptInfty
    · rw [ite_eq_left hx, ite_eq_right (hx ▸ distinct.symm)]
      have := h.branched.mult_pos (X.atC x)
      exact iff_of_true (by omega) hx
    · rw [ite_eq_right hx]
      exact iff_of_false (by split <;> omega) hx
  · rw [divf_of_const h,Finsupp.zero_apply]
    obtain ⟨z,rfl⟩ := (not_nonconstant_pen f).mp h
    rw [pen_algebraMap,constPt_pt]
    exact iff_of_false (lt_irrefl _) (P1.aff_ne_ptInfty z)

lemma divf_nonneg_iff : 0 ≤ divf f x ↔ (pen f).pt x ≠ P1.ptInfty :=
  not_lt.symm.trans (not_congr divf_neg_iff)

lemma divf_pos_iff (hf : f ≠ 0) : 0 < divf f x ↔ (pen f).pt x = P1.pt0 := by
  by_cases h : Nonconstant (pen f)
  · rw [divf,Finsupp.sub_apply,h.fiberD_apply,h.fiberD_apply]
    by_cases hx : (pen f).pt x = P1.pt0
    · rw [ite_eq_left hx, ite_eq_right (hx ▸ distinct)]
      have := h.branched.mult_pos (X.atC x)
      exact iff_of_true (by omega) hx
    · rw [ite_eq_right hx]
      exact iff_of_false (by split <;> omega) hx
  · rw [divf_of_const h,Finsupp.zero_apply]
    obtain ⟨z,rfl⟩ := (not_nonconstant_pen f).mp h
    rw [pen_algebraMap,constPt_pt,P1.pt0,P1.aff_injective.eq_iff]
    exact iff_of_false (lt_irrefl _) (fun e => hf (by rw [e,map_zero]))

lemma pen_pt (h : 0 ≤ divf f x) : (pen f).pt x = P1.aff (evalf f x) :=
  pen_evalf (divf_nonneg_iff.mp h)

lemma pen_pt_iff {z : qbar} :
    (pen f).pt x = P1.aff z ↔ 0 ≤ divf f x ∧ evalf f x = z := by
  constructor
  · intro e
    exact ⟨divf_nonneg_iff.mpr (e ▸ P1.aff_ne_ptInfty z),evalf_eq e⟩
  · rintro ⟨h,rfl⟩; exact pen_pt h

lemma evalf_ne_zero_iff (hf : f ≠ 0) : evalf f x ≠ 0 ↔ divf f x = 0 := by
  have e := (divf_pos_iff (x := x) hf).trans pen_pt_iff
  by_cases h : divf f x < 0
  · rw [evalf_of_pole (divf_neg_iff.mp h)]
    exact iff_of_false (not_not.mpr rfl) h.ne
  · rw [and_iff_right (not_lt.mp h)] at e
    rw [Ne, ← e]
    omega

lemma nonneg_divf_iff : 0 ≤ divf f ↔ f ∈ Set.range (algebraMap qbar X.Fr) := by
  rw [← not_nonconstant_pen]
  refine ⟨fun h hf => ?_,fun hf => by rw [divf_of_const hf]⟩
  obtain ⟨x,hx⟩ := hf.surjective P1.ptInfty
  exact divf_nonneg_iff.mp (h x) hx

lemma divf_eq_zero_iff : divf f = 0 ↔ f ∈ Set.range (algebraMap qbar X.Fr) := by
  refine ⟨fun e => nonneg_divf_iff.mp e.ge,?_⟩
  rintro ⟨z,rfl⟩
  exact divf_algebraMap z

lemma evalf_add (hf : 0 ≤ divf f x) (hg : 0 ≤ divf g x) :
    evalf (f + g) x = evalf f x + evalf g x :=
  evalf_eq (pen_add (pen_pt hf) (pen_pt hg))

lemma evalf_mul (hf : 0 ≤ divf f x) (hg : 0 ≤ divf g x) :
    evalf (f * g) x = evalf f x * evalf g x :=
  evalf_eq (pen_mul (pen_pt hf) (pen_pt hg))

lemma evalf_sub (hf : 0 ≤ divf f x) (hg : 0 ≤ divf g x) :
    evalf (f - g) x = evalf f x - evalf g x :=
  evalf_eq (pen_sub (pen_pt hf) (pen_pt hg))

lemma divf_add_nonneg (hf : 0 ≤ divf f x) (hg : 0 ≤ divf g x) :
    0 ≤ divf (f + g) x :=
  (pen_pt_iff.mp (pen_add (pen_pt hf) (pen_pt hg))).1

namespace Nonconstant
variable {t : X.Fr}

lemma logDiv_eq (ht : Nonconstant (pen t)) (hx : divf t x ≠ 0) :
    logDiv t x = -1 := by
  rw [logDiv,Finsupp.sub_apply,Finsupp.sub_apply,ht.ramD_apply,
    ht.fiberD_apply,ht.fiberD_apply]
  rcases hx.lt_or_gt with h|h
  · rw [divf_neg_iff.mp h,ite_eq_right distinct.symm,ite_eq_left rfl]
    omega
  · rw [(divf_pos_iff ht.ne_zero).mp h,ite_eq_left rfl,ite_eq_right distinct]
    omega

lemma logDiv_eq_ramD (ht : Nonconstant (pen t)) (hx : divf t x = 0) :
    logDiv t x = ramD (pen t) x := by
  rw [logDiv,Finsupp.sub_apply,Finsupp.sub_apply,ht.fiberD_apply,ht.fiberD_apply,
    ite_eq_right (mt (divf_pos_iff ht.ne_zero).mpr (by omega)),
    ite_eq_right (mt divf_neg_iff.mpr (by omega)), sub_zero, sub_zero]

lemma logDiv_nonneg (ht : Nonconstant (pen t)) (hx : divf t x = 0) :
    0 ≤ logDiv t x := (ht.logDiv_eq_ramD hx).symm ▸ ht.ramD_nonneg x

end Nonconstant

end

/-- Riemann–Roch space (span superfluous: `mem_systemD`). -/
def systemD (D : X.Divs) : Submodule qbar X.Fr :=
  Submodule.span qbar {f | f = 0 ∨ 0 ≤ divf f + D}

/-- Dimension l(D). -/
def len (D : X.Divs) : ℕ := Module.finrank qbar (systemD D)

/-! ## Divisor results -/

/-- Basic order facts. -/
class DivOrder : Prop extends Points where
  divf_local {X : Curve} {f : X.Fr} (hf : f ≠ 0)
      (x : X.P) (e : Chart X.C ℂ)
      (he : X.atC x ∈ e.source) (hz : e (X.atC x) = 0) :
    ∃ u : X.C → ℂ, u (X.atC x) ≠ 0 ∧ HolAt u (X.atC x) ∧
      ∀ᶠ z in 𝓝[≠] X.atC x, (pen f).pt z = P1.affC (e z ^ divf f x * u z)
  divf_mul {X : Curve} {f g : X.Fr} :
    f ≠ 0 → g ≠ 0 → divf (f * g) = divf f + divf g
  divf_pull {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) (f : Y.Fr) (x : X.P) :
    divf (hp.pull f) x = (mult p.pt (X.atC x) : ℤ) * divf f (p.pt x)

export DivOrder (divf_local divf_mul divf_pull)

/-- Weil reciprocity. -/
class Reciprocity : Prop where
  weil {X : Curve} {f g : X.Fr} :
    f ≠ 0 → g ≠ 0 → Disjoint (divf f).support (divf g).support →
    prodD (evalf f) (divf g) = prodD (evalf g) (divf f)

export Reciprocity (weil)

/-- Algebraic Riemann–Roch, Hurwitz, residue calculation. -/
class RiemannRoch : Prop extends DivOrder where
  finite_systemD {X : Curve} (D : X.Divs) : Module.Finite qbar (systemD D)
  exists_nonconstant_pen (X : Curve) : ∃ t : X.Fr, Nonconstant (pen t)
  rr {X : Curve} {t : X.Fr} (ht : Nonconstant (pen t)) (D : X.Divs) :
    (len D : ℤ) - len (logDiv t - D) = deg D + 1 - X.genus
  deg_logDiv {X : Curve} {t : X.Fr} (ht : Nonconstant (pen t)) :
    deg (logDiv t) = 2 * (X.genus : ℤ) - 2
  hurwitz {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) :
    2 * (X.genus : ℤ) - 2 =
      (degree p.pt : ℤ) * (2 * (Y.genus : ℤ) - 2) + deg (ramD p)
  algebraic_ram {X Y : Curve} {p : X.X ⟶ Y.X} (hp : Nonconstant p) (x : X.C) :
    mult p.pt x ≠ 1 → x ∈ Set.range X.atC
  log_sum {X : Curve} {t : X.Fr} (ht : Nonconstant (pen t)) (g : X.Fr)
      (h₁ : ∀ x, divf t x ≠ 0 → 0 ≤ divf g x)
      (h₂ : ∀ x, divf t x = 0 → 0 ≤ divf g x + logDiv t x) :
    ∑ x ∈ (divf t).support, (divf t x : qbar) * evalf g x = 0

attribute [instance] RiemannRoch.finite_systemD

export RiemannRoch (exists_nonconstant_pen rr deg_logDiv hurwitz algebraic_ram log_sum)

/-- Umbrella. -/
class Divisors : Prop extends RiemannRoch, Reciprocity, Descends

theorem Divisors.of_hypotheses [RiemannRoch] [Reciprocity] [Descends] : Divisors := {}

/-! ## Principal divisor API -/

section
variable [DivOrder] {f g : X.Fr} {x : X.P}

lemma divf_inv (f : X.Fr) : divf f⁻¹ = -divf f := by
  by_cases hf : f = 0
  · simp [hf]
  apply eq_neg_of_add_eq_zero_left
  rw [← divf_mul (inv_ne_zero hf) hf,inv_mul_cancel₀ hf,divf_one]

lemma divf_div (hf : f ≠ 0) (hg : g ≠ 0) : divf (f / g) = divf f - divf g := by
  rw [div_eq_mul_inv,divf_mul hf (inv_ne_zero hg),divf_inv,sub_eq_add_neg]

lemma divf_smul {z : qbar} (hz : z ≠ 0) (f : X.Fr) :
    divf (z • f) = divf f := by
  by_cases h : f = 0
  · rw [h,smul_zero]
  rw [Algebra.smul_def,divf_mul ((map_ne_zero _).mpr hz) h, divf_algebraMap, zero_add]

lemma divf_neg (f : X.Fr) : divf (-f) = divf f := by
  simpa only [neg_smul,one_smul] using divf_smul (neg_ne_zero.mpr one_ne_zero) f

lemma divf_pow (f : X.Fr) (n : ℕ) : divf (f ^ n) = n • divf f := by
  by_cases hf : f = 0
  · cases n <;> simp [hf]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,divf_mul (pow_ne_zero _ hf) hf,ih,succ_nsmul]

lemma divf_zpow (f : X.Fr) (n : ℤ) : divf (f ^ n) = n • divf f := by
  cases n using Int.rec with
  | ofNat n => simpa using divf_pow f n
  | negSucc n =>
      rw [show Int.negSucc n = -(n.succ : ℤ) from rfl, zpow_neg, divf_inv, neg_smul,
        zpow_natCast, divf_pow, natCast_zsmul]

lemma divf_prod {ι : Type} {s : Finset ι} {u : ι → X.Fr} (h : ∀ i ∈ s, u i ≠ 0) :
    divf (∏ i ∈ s, u i) = ∑ i ∈ s, divf (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hn ih =>
      rw [Finset.forall_mem_insert] at h
      rw [Finset.prod_insert hn, Finset.sum_insert hn,
        divf_mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ih h.2]

private lemma le_divf_add_aux (hf : f ≠ 0) (hg : g ≠ 0) (hs : f + g ≠ 0)
    (h : divf f x ≤ divf g x) : divf f x ≤ divf (f + g) x := by
  have h₁ : 0 ≤ divf (g/f) x := by
    rw [divf_div hg hf,Finsupp.sub_apply]; exact sub_nonneg.mpr h
  have h₂ : 0 ≤ divf ((f + g)/f) x := by
    rw [add_div,div_self hf]
    exact divf_add_nonneg (by simp) h₁
  rw [divf_div hs hf,Finsupp.sub_apply] at h₂
  exact sub_nonneg.mp h₂

lemma min_le_divf_add (hs : f + g ≠ 0) (x : X.P) :
    min (divf f x) (divf g x) ≤ divf (f + g) x := by
  by_cases hf : f = 0
  · rw [hf,zero_add]; exact min_le_right ..
  by_cases hg : g = 0
  · rw [hg,add_zero]; exact min_le_left ..
  rcases le_total (divf f x) (divf g x) with h|h
  · exact (min_le_left ..).trans (le_divf_add_aux hf hg hs h)
  · rw [add_comm] at hs ⊢
    exact (min_le_right ..).trans (le_divf_add_aux hg hf hs h)

/-! ## Regularity and evaluation -/

lemma divf_mul_nonneg (hf : 0 ≤ divf f x) (hg : 0 ≤ divf g x) :
    0 ≤ divf (f * g) x :=
  (pen_pt_iff.mp (pen_mul (pen_pt hf) (pen_pt hg))).1

/-- Local subalgebra of rational functions. -/
def regAlg (x : X.P) : Subalgebra qbar X.Fr where
  carrier := {f | 0 ≤ divf f x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := divf_add_nonneg
  mul_mem' := divf_mul_nonneg
  algebraMap_mem' _ := by simp

theorem mem_regAlg : f ∈ regAlg x ↔ 0 ≤ divf f x := Iff.rfl

/-- Evaluation homomorphism on regular functions. -/
def evalReg (x : X.P) : regAlg x →ₐ[qbar] qbar where
  toFun f := evalf f.val x
  map_zero' := evalf_zero _
  map_one' := evalf_one _
  map_add' f g := evalf_add f.property g.property
  map_mul' f g := evalf_mul f.property g.property
  commutes' z := evalf_algebraMap z _

lemma evalf_sum {ι : Type} {s : Finset ι} {u : ι → X.Fr}
    (h : ∀ i ∈ s, 0 ≤ divf (u i) x) :
    evalf (∑ i ∈ s, u i) x = ∑ i ∈ s, evalf (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih =>
      rw [Finset.forall_mem_insert] at h
      have hm : (∑ i ∈ s, u i) ∈ regAlg x := (regAlg x).sum_mem h.2
      rw [Finset.sum_insert hn, Finset.sum_insert hn, evalf_add h.1 hm, ih h.2]

lemma evalf_prod {ι : Type} {s : Finset ι} {u : ι → X.Fr}
    (h : ∀ i ∈ s, 0 ≤ divf (u i) x) :
    evalf (∏ i ∈ s, u i) x = ∏ i ∈ s, evalf (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih =>
      rw [Finset.forall_mem_insert] at h
      have hm : (∏ i ∈ s, u i) ∈ regAlg x := (regAlg x).prod_mem h.2
      rw [Finset.prod_insert hn, Finset.prod_insert hn, evalf_mul h.1 hm, ih h.2]

lemma evalf_zero_of_divf_ne (h : divf f x ≠ 0) : evalf f x = 0 := by
  by_cases hf : f = 0
  · rw [hf,evalf_zero]
  exact of_not_not (mt (evalf_ne_zero_iff hf).mp h)

lemma evalf_mul_of_left (hf : divf f x = 0) (g : X.Fr) :
    evalf (f * g) x = evalf f x * evalf g x := by
  by_cases hf' : f = 0
  · simp [hf']
  by_cases hg' : g = 0
  · simp [hg']
  by_cases hg : divf g x = 0
  · exact evalf_mul hf.ge hg.ge
  rw [evalf_zero_of_divf_ne hg,mul_zero]
  apply evalf_zero_of_divf_ne
  rw [divf_mul hf' hg', Finsupp.add_apply,hf,zero_add]
  exact hg

lemma evalf_mul_of_right (f : X.Fr) (hg : divf g x = 0) :
    evalf (f * g) x = evalf f x * evalf g x := by
  rw [mul_comm,evalf_mul_of_left hg,mul_comm]

lemma evalf_smul (z : qbar) (f : X.Fr) (x : X.P) :
    evalf (z • f) x = z * evalf f x := by
  rw [Algebra.smul_def,evalf_mul_of_left (by simp),evalf_algebraMap]

lemma evalf_neg (f : X.Fr) (x : X.P) : evalf (-f) x = -evalf f x := by
  simpa using evalf_smul (-1) f x

lemma evalf_inv (f : X.Fr) (x : X.P) : evalf f⁻¹ x = (evalf f x)⁻¹ := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases h : divf f x = 0
  · apply eq_inv_of_mul_eq_one_left
    rw [← evalf_mul_of_right _ h,inv_mul_cancel₀ hf,evalf_one]
  rw [evalf_zero_of_divf_ne h,inv_zero]
  exact evalf_zero_of_divf_ne (by simpa [divf_inv])

lemma evalf_pow (f : X.Fr) (n : ℕ) (x : X.P) :
    evalf (f ^ n) x = evalf f x ^ n := by
  by_cases h : divf f x = 0
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,evalf_mul_of_right _ h,ih,pow_succ]
  by_cases hn : n = 0
  · simp [hn]
  rw [evalf_zero_of_divf_ne h,zero_pow hn]
  apply evalf_zero_of_divf_ne
  rw [divf_pow,Finsupp.smul_apply,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) h

lemma evalf_zpow (f : X.Fr) (n : ℤ) (x : X.P) :
    evalf (f ^ n) x = evalf f x ^ n := by
  cases n using Int.rec <;> simp [evalf_pow,evalf_inv]

lemma evalf_div (hf : 0 ≤ divf f x) (hg : divf g x ≤ 0) :
    evalf (f / g) x = evalf f x / evalf g x := by
  rw [div_eq_mul_inv, evalf_mul hf (by simpa [divf_inv]), evalf_inv,div_eq_mul_inv]

lemma prodD_evalf_ne_zero (hf : f ≠ 0) (D : X.Divs) :
    prodD (evalf f) D ≠ 0 ↔ Disjoint (divf f).support D.support := by
  rw [prodD_ne_zero,disjoint_comm,Finset.disjoint_left]
  exact forall₂_congr fun x _ =>
    (evalf_ne_zero_iff hf).trans Finsupp.notMem_support_iff.symm

/-! ## Membership in Riemann–Roch space -/

lemma mem_systemD {D : X.Divs} :
    f ∈ systemD D ↔ f = 0 ∨ 0 ≤ divf f + D := by
  refine ⟨fun h => ?_,fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact .inl rfl
  | add f g _ _ hf hg =>
      rcases hf with rfl|hf
      · rw [zero_add]; exact hg
      rcases hg with rfl|hg
      · rw [add_zero]; exact .inr hf
      by_cases h : f + g = 0
      · exact .inl h
      right
      intro x
      have a : 0 ≤ divf f x + D x := hf x
      have b : 0 ≤ divf g x + D x := hg x
      change 0 ≤ divf (f + g) x + D x
      have := min_le_divf_add h x
      omega
  | smul c f _ h =>
      rcases h with rfl|h
      · exact .inl (smul_zero _)
      by_cases hc : c = 0
      · subst c; exact .inl (zero_smul _ _)
      rw [divf_smul hc]
      exact .inr h

lemma mem_systemD_iff (hf : f ≠ 0) (D : X.Divs) :
    f ∈ systemD D ↔ 0 ≤ divf f + D :=
  mem_systemD.trans (or_iff_right hf)

lemma systemD_mono : Monotone (systemD (X := X)) := by
  intro D E h f hf
  rw [mem_systemD] at hf ⊢
  exact hf.imp_right fun hp => hp.trans (by gcongr)

lemma divf_nonneg_of_mem {D : X.Divs} (hx : D x ≤ 0) (hf : f ∈ systemD D) :
    0 ≤ divf f x := by
  rcases mem_systemD.mp hf with rfl|h
  · simp
  have : 0 ≤ divf f x + D x := h x
  omega

/-- Evaluation at a point outside the allowed pole set. -/
def evalSystem {D : X.Divs} (hx : D x ≤ 0) : systemD D →ₗ[qbar] qbar where
  toFun f := evalf f.val x
  map_add' f g := evalf_add (divf_nonneg_of_mem hx f.property) (divf_nonneg_of_mem hx g.property)
  map_smul' c f := evalf_smul c f.val x

@[simp] lemma evalSystem_apply {D : X.Divs} (hx : D x ≤ 0) (f : systemD D) :
    evalSystem hx f = evalf f.val x := rfl

end

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
