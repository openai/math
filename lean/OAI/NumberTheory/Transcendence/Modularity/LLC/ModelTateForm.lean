module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso

/-!
# Tate normal form

An elliptic curve with point of fiberwise order >3 has a unique
Tate normal form. This file gives explicit formulas, in preparation
for the elementary charts for levels 4 and 5.

This is qualitative background for the geometry of modular curves.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.TNF
open WeierstrassCurve

variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]
variable {E F : EC R} {P Q : E.Pt}

/-- The point avoids orders ≤3 on all fibers. -/
structure Big (P : E.Pt) : Prop where
  one : P.IsAff
  two : (2 • P).IsAff
  three : (3 • P).IsAff

lemma Big.iso (h : Big P) (e : E.Iso F) : Big (e.pt P) :=
  ⟨e.isAff h.one,
    by rw [← map_nsmul]; exact e.isAff h.two,
    by rw [← map_nsmul]; exact e.isAff h.three⟩

lemma Big.map (h : Big P) (f : R →+* S) : Big (P.map f) :=
  ⟨h.one.map f,
    by rw [← EC.Pt.map_nsmul]; exact h.two.map f,
    by rw [← EC.Pt.map_nsmul]; exact h.three.map f⟩

lemma big_of_order {E : EC K} {P : E.Pt} (h : 3 < addOrderOf P) : Big P :=
  have ha (n : ℕ) (h₁ : 0 < n) (h₂ : n ≤ 3) : (n • P).IsAff :=
    EC.Pt.isAff_iff.mpr fun hz => h.not_ge
      ((Nat.le_of_dvd h₁ (addOrderOf_dvd_of_nsmul_eq_zero hz)).trans h₂)
  ⟨by simpa using ha 1 (by decide) (by decide),
    ha 2 (by decide) (by decide),
    ha 3 (by decide) le_rfl⟩

/-! ### Coordinates -/

/-- Ordinary affine coordinates. -/
structure Coords (P : E.Pt) (x y : R) : Prop where
  aff : P.IsAff
  fst : P.x = x
  snd : P.y = y

namespace Coords

variable {x y : R} (h : Coords P x y)
include h

lemma eqn : E.toAffine.Equation x y := h.fst ▸ h.snd ▸ h.aff.eqn

lemma eq_iff {z w : R} (h' : Coords Q z w) : P = Q ↔ x = z ∧ y = w := by
  rw [← h.fst, ← h.snd, ← h'.fst, ← h'.snd]
  exact ⟨by rintro rfl; exact ⟨rfl,rfl⟩, fun hh => h.aff.ext h'.aff hh.1 hh.2⟩

lemma ext (h' : Coords Q x y) : P = Q := (h.eq_iff h').mpr ⟨rfl,rfl⟩

lemma neg : Coords (-P) x (-y - E.a₁ * x - E.a₃) :=
  ⟨h.aff.neg, h.aff.x_neg.trans h.fst, by rw [h.aff.y_neg, h.fst, h.snd]; rfl⟩

lemma iso (e : E.Iso F) :
    Coords (e.pt P) (e.c.u^2 * x + e.c.r)
      (e.c.u^3 * y + e.c.s * e.c.u^2 * x + e.c.t) :=
  ⟨e.isAff h.aff,
    by rw [e.x_pt h.aff, h.fst],
    by rw [e.y_pt h.aff, h.fst, h.snd]⟩

lemma map (f : R →+* S) : Coords (P.map f) (f x) (f y) :=
  ⟨h.aff.map f, by rw [h.aff.x_map, h.fst], by rw [h.aff.y_map, h.snd]⟩

omit h

lemma mk_aff (he : E.toAffine.Equation x y) : Coords (E.aff x y he) x y := by
  constructor <;> simp

lemma of_map {f : R →+* S} (hf : Function.Injective f)
    (h : Coords (P.map f) (f x) (f y)) : Coords P x y := by
  have he : E.toAffine.Equation x y := by
    apply (Affine.equation_iff ..).mpr
    apply hf
    simp only [map_add, map_mul, map_pow]
    exact (Affine.equation_iff ..).mp h.eqn
  rw [EC.Pt.map_injective hf (h.ext ((mk_aff he).map f))]
  exact mk_aff he


lemma add [DecidableEq K] {E : EC K} {P Q : E.Pt} {x y z w : K}
    (h : Coords P x y) (h' : Coords Q z w)
    (hn : ¬(x = z ∧ y = E.toAffine.negY z w)) :
    Coords (P + Q)
      (E.toAffine.addX x z (E.toAffine.slope x z y w))
      (E.toAffine.addY x z y (E.toAffine.slope x z y w)) := by
  have hc := mk_aff (E := E) (Affine.equation_add h.eqn h'.eqn hn)
  refine (show P + Q = _ from E.affineEquiv.injective ?_) ▸ hc
  simp only [map_add, h.ext (mk_aff h.eqn), h'.ext (mk_aff h'.eqn), EC.affineEquiv_aff]
  exact Affine.Point.add_some hn

lemma a₆ (h : Coords P 0 0) : E.a₆ = 0 := by
  simpa [toAffine] using ((Affine.equation_iff ..).mp h.eqn).symm

lemma dbl_field {E : EC K} {P : E.Pt} (h : Coords P 0 0) (h₃ : E.a₃ ≠ 0) (h₄ : E.a₄ = 0) :
    Coords (-(2 • P)) (-E.a₂) 0 := by
  classical
  have hn : 0 ≠ E.toAffine.negY 0 0 := by simpa [Affine.negY,toAffine,eq_comm] using h₃
  have hd := h.add h (mt And.right hn)
  rw [Affine.slope_of_Y_ne rfl hn] at hd
  simpa [two_smul, Affine.addX, Affine.addY,toAffine,h₄] using hd.neg

end Coords

lemma unit_of_field {x : R} (h : ∀ {K : Type} [Field K] (f : R →+* K), f x ≠ 0) : IsUnit x := by
  by_contra hx
  obtain ⟨I,hI,hx⟩ := exists_max_ideal_of_mem_nonunits hx
  let := Ideal.Quotient.field I
  exact h (Ideal.Quotient.mk I) (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

lemma Big.a₃ (h : Big P) (hc : Coords P 0 0) : IsUnit E.a₃ := by
  apply unit_of_field
  intro K _ f hz
  have hc' : Coords (P.map f) 0 0 := by simpa using hc.map f
  apply (h.map f).two.ne_zero
  rw [two_smul, add_eq_zero_iff_eq_neg, hc'.eq_iff hc'.neg]
  simp [hz]

lemma Big.a₂ (h : Big P) (hc : Coords P 0 0) (h₄ : E.a₄ = 0) : IsUnit E.a₂ := by
  apply unit_of_field
  intro K _ f hz
  have hc' : Coords (P.map f) 0 0 := by simpa using hc.map f
  have hd := hc'.dbl_field ((h.a₃ hc).map f).ne_zero (by simp [h₄])
  apply (h.map f).three.ne_zero
  rw [show (3:ℕ) = 1+2 from rfl, add_smul, one_smul, add_eq_zero_iff_eq_neg, hc'.eq_iff hd]
  simp [hz]

/-! ### Normalizing -/

/-- Tate normal form with parameters b,c. -/
structure Form (P : E.Pt) (b c : R) : Prop where
  pt : Coords P 0 0
  one : E.a₁ = 1-c
  two : E.a₂ = -b
  three : E.a₃ = -b
  four : E.a₄ = 0

private def shift (E : EC R) (c : VariableChange R) : E.Iso (c • E) :=
  EC.Iso.symm ⟨c,rfl⟩

private lemma shift_coords (c : VariableChange R) (h : Coords P c.r c.t) :
    Coords ((shift E c).pt P) 0 0 := by
  have := h.iso (shift E c)
  simp [shift, VariableChange.inv_def] at this
  ring_nf at this
  exact this

private lemma normalize_last (h : Big P) (hc : Coords P 0 0) (h₄ : E.a₄ = 0) :
    ∃ F : EC R, ∃ e : E.Iso F, ∃ b c, Form (e.pt P) b c := by
  let u : Rˣ := (h.a₃ hc).unit / (h.a₂ hc h₄).unit
  have eq : (↑u⁻¹ : R) * E.a₃ = E.a₂ := by
    have h' : u⁻¹ * (h.a₃ hc).unit = (h.a₂ hc h₄).unit := by simp [u]
    exact congrArg Units.val h'
  let c : VariableChange R := ⟨u,0,0,0⟩
  refine ⟨c • E, shift E c, -(c • E).a₂, 1-(c • E).a₁, shift_coords c hc,
    by simp, by simp, ?_, ?_⟩
  · simp [variableChange_def, c,  pow_succ _ 2, mul_assoc, eq]
  · simp [variableChange_def, c,  h₄]


private lemma normalize_mid (h : Big P) (hc : Coords P 0 0) :
    ∃ F : EC R, ∃ e : E.Iso F, ∃ b c, Form (e.pt P) b c := by
  let s := E.a₄ * ↑((h.a₃ hc).unit⁻¹)
  have eq : s * E.a₃ = E.a₄ := by
    dsimp only [s]
    have : _ * E.a₃ = 1 := (h.a₃ hc).unit.inv_mul
    rw [mul_assoc, this, mul_one]
  let c : VariableChange R := ⟨1,0,s,0⟩
  have h₄ : (c • E).a₄ = 0 := by
    simp [c, variableChange_a₄, eq]
  obtain ⟨F,e,b,d,he⟩ := normalize_last (h.iso (shift E c)) (shift_coords c hc) h₄
  exact ⟨F, (shift E c).trans e, b, d, by rwa [EC.Iso.trans_pt]⟩

lemma Big.normalize (h : Big P) :
    ∃ F : EC R, ∃ e : E.Iso F, ∃ b c, Form (e.pt P) b c := by
  let c : VariableChange R := ⟨1,P.x,0,P.y⟩
  obtain ⟨F,e,b,d,he⟩ := normalize_mid (h.iso (shift E c))
    (shift_coords c ⟨h.one,rfl,rfl⟩)
  exact ⟨F, (shift E c).trans e, b, d, by rwa [EC.Iso.trans_pt]⟩


variable {b c : R}

/-- The Weierstrass equation of the normal form. -/
def curve (b c : R) : WeierstrassCurve R :=
  ⟨1-c,-b,-b,0,0⟩

@[simp] lemma curve_map (b c : R) (f : R →+* S) :
    (curve b c).map f = curve (f b) (f c) := by
  ext <;> simp [curve]

lemma map_delta (f : R →+* S) (b c : R) :
    f (curve b c).Δ = (curve (f b) (f c)).Δ := by
  rw [← curve_map, map_Δ]

lemma delta_dvd (b c : R) : b ∣ (curve b c).Δ := by
  let f := Ideal.Quotient.mk (Ideal.span {b})
  have hz : f b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change f _ = 0
  rw [map_delta, hz]
  simp [curve,Δ,b₂,b₄,b₆,b₈]

def ec (b c : R) (h : IsUnit (curve b c).Δ) : EC R := @EC.mk R _ (curve b c) ⟨h⟩

def point (b c : R) (h : IsUnit (curve b c).Δ) : (ec b c h).Pt :=
  (ec b c h).aff 0 0 (by rw [Affine.equation_iff]; simp [ec,toAffine,curve])

lemma form (b c : R) (h : IsUnit (curve b c).Δ) : Form (point b c h) b c :=
  ⟨Coords.mk_aff _,rfl,rfl,rfl,rfl⟩


namespace Form

variable (h : Form P b c)
include h

lemma six : E.a₆ = 0 := h.pt.a₆

lemma curve_eq : E.toWeierstrassCurve = curve b c :=
  WeierstrassCurve.ext h.one h.two h.three h.four h.six

lemma delta : IsUnit (curve b c).Δ := by
  rw [← h.curve_eq]
  exact E.elliptic.isUnit

lemma unit : IsUnit b := isUnit_of_dvd_unit (delta_dvd ..) h.delta

lemma map (f : R →+* S) : Form (P.map f) (f b) (f c) :=
  ⟨by simpa using h.pt.map f, by simp [h.one], by simp [h.two],
    by simp [h.three], by simp [h.four]⟩

lemma ext {Q : F.Pt} (h' : Form Q b c) : E = F :=
  EC.coe_injective (h.curve_eq.trans h'.curve_eq.symm)

lemma rigid (e : E.Iso F) {b' c'} (h' : Form (e.pt P) b' c') :
    e.c = 1 := by
  obtain ⟨hr,ht⟩ : e.c.r = 0 ∧ e.c.t = 0 := by
    simpa using ((h.pt.iso e).eq_iff h'.pt).mp rfl
  have h₄ := congrArg a₄ e.equation
  rw [variableChange_a₄,hr,ht,h.four,h'.four,h'.three] at h₄
  have hs : e.c.s = 0 := by
    replace h₄ := ((e.c.u⁻¹.isUnit.pow _).mul_right_eq_zero).mp h₄
    simp at h₄
    exact h'.unit.mul_left_eq_zero.mp h₄
  have h₂ := congrArg a₂ e.equation
  have h₃ := congrArg a₃ e.equation
  rw [variableChange_a₂,hs,hr,h'.two,h.two] at h₂
  rw [variableChange_a₃,hr,ht,h'.three,h.three] at h₃
  simp at h₂ h₃
  rw [pow_succ' _ 2, mul_assoc, h₂] at h₃
  have hu : e.c.u⁻¹ = 1 := Units.ext (h.unit.mul_left_inj.mp (by simpa using h₃))
  exact VariableChange.ext (inv_eq_one.mp hu) hr hs ht

lemma unique (e : E.Iso F) {b' c'} (h' : Form (e.pt P) b' c') :
    b = b' ∧ c = c' := by
  have he := e.equation
  rw [h.rigid e h', one_smul, h.curve_eq, h'.curve_eq] at he
  exact ⟨neg_inj.mp (congrArg a₂ he.symm),
    sub_right_injective (congrArg a₁ he.symm)⟩

end Form

/-! ### Low multiples -/

private def Formulas (P : E.Pt) (b c : R) : Prop :=
  Coords (2 • P) b (b * c) ∧ Coords (-(3 • P)) c (c ^ 2)

private lemma formulas_field {E : EC K} {P : E.Pt} {b c} (h : Form P b c) : Formulas P b c := by
  classical
  have hd := h.pt.dbl_field (by rw [h.three]; exact (h.unit.neg).ne_zero) h.four
  rw [h.two, neg_neg] at hd
  have hd' := hd.neg
  rw [neg_neg,h.one,h.three, show -0 - (1-c) * b - -b = b*c from by ring] at hd'
  have ht := hd'.add h.pt (mt And.left h.unit.ne_zero)
  rw [Affine.slope_of_X_ne h.unit.ne_zero] at ht
  simp [h.unit.ne_zero] at ht
  refine ⟨hd', ?_⟩
  rw [show 3 • P = 2 • P + P from by abel]
  convert ht.neg using 1 <;>
    simp [Affine.addY,toAffine,h.one,h.two] <;> ring

private lemma formulas_domain [IsDomain R] (h : Form P b c) : Formulas P b c := by
  have ht := formulas_field (h.map (algebraMap R (FractionRing R)))
  constructor
  · apply Coords.of_map (IsFractionRing.injective R (FractionRing R))
    rw [EC.Pt.map_nsmul, map_mul]; exact ht.1
  · apply Coords.of_map (IsFractionRing.injective R (FractionRing R))
    rw [EC.Pt.map_neg, EC.Pt.map_nsmul, map_pow]; exact ht.2

private lemma Formulas.map (h : Formulas P b c) (f : R →+* S) :
    Formulas (P.map f) (f b) (f c) :=
  ⟨by simpa using h.1.map f, by simpa using h.2.map f⟩

open MvPolynomial in
private lemma domain_lift (hu : IsUnit (curve b c).Δ) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (f : A →+* R) (x y : A),
      f x = b ∧ f y = c ∧ IsUnit (curve x y).Δ := by
  let B := MvPolynomial Bool ℤ
  let x : B := X false
  let y : B := X true
  let g : B →+* R := eval₂Hom (Int.castRingHom R) (fun t => if t then c else b)
  have hx : g x = b := by simp [g,B,x]
  have hy : g y = c := by simp [g,B,y]
  let d := (curve x y).Δ
  have hg : IsUnit (g d) := by rwa [map_delta,hx,hy]
  have hd : d ≠ 0 := by
    let i : B →+* ℤ := eval (fun t => if t then 0 else 1)
    suffices i d ≠ 0 from fun h => this (by rw [h,map_zero])
    rw [map_delta]
    norm_num [i,B,x,y,curve,Δ,b₂,b₄,b₆,b₈]
  refine ⟨Localization.Away d, inferInstance,
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd)),
    IsLocalization.Away.lift d hg, algebraMap B _ x, algebraMap B _ y,
    (IsLocalization.Away.lift_eq ..).trans hx,
    (IsLocalization.Away.lift_eq ..).trans hy, ?_⟩
  rw [← map_delta]
  exact IsLocalization.Away.algebraMap_isUnit d

namespace Form

variable (h : Form P b c)
include h

private lemma formulas : Formulas P b c := by
  obtain ⟨A,_,_,f,x,y,rfl,rfl,hu⟩ := domain_lift h.delta
  have h' := form x y hu
  obtain rfl := h.ext (h'.map f)
  obtain rfl := h.pt.ext (h'.map f).pt
  exact (formulas_domain h').map f

lemma dbl : Coords (2 • P) b (b*c) := h.formulas.1

lemma triple_neg : Coords (-(3 • P)) c (c^2) := h.formulas.2

lemma big : Big P :=
  ⟨h.pt.aff,h.dbl.aff,by simpa using h.triple_neg.aff.neg⟩

lemma four_iff : 4 • P = 0 ↔ c = 0 := by
  rw [show (4:ℕ) = 1+3 from rfl, add_smul, one_smul,
    add_eq_zero_iff_eq_neg, h.pt.eq_iff h.triple_neg]
  exact ⟨fun h => h.1.symm, by rintro rfl; simp⟩

lemma five_iff : 5 • P = 0 ↔ c = b := by
  rw [show (5:ℕ) = 2+3 from rfl, add_smul,
    add_eq_zero_iff_eq_neg, h.dbl.eq_iff h.triple_neg]
  exact ⟨fun h => h.1.symm, by rintro rfl; simp [pow_two]⟩

end Form

/-! ### Parameters at levels 4 and 5 -/

/-- Indexing the two Tate normal families. -/
inductive Aux
| four | five
deriving DecidableEq

namespace Aux

def n : Aux → ℕ
  | four => 4
  | five => 5

lemma lt (d : Aux) : 3 < d.n := by cases d <;> decide

def coeff (d : Aux) (b : R) : R :=
  match d with
  | four => 0
  | five => b

@[simp] lemma map_coeff (d : Aux) (f : R →+* S) (b) : f (d.coeff b) = d.coeff (f b) := by
  cases d <;> simp [coeff]

lemma torsion_iff (d : Aux) (h : Form P b c) : d.n • P = 0 ↔ c = d.coeff b := by
  cases d
  · exact h.four_iff
  · exact h.five_iff

/-- Weight-clearing exponent for c₄. -/
def wt : Aux → ℕ
  | four => 2
  | five => 4

def num (d : Aux) (t : R) : R :=
  match d with
  | four => t ^ 2 + (16*t + 16)
  | five => t ^ 4 + (12*t^3 + 14*t^2 - 12*t + 1)

def den (d : Aux) (t : R) : R :=
  match d with
  | four => t * (t+16)
  | five => t ^ 5 * (1 - 11*t - t^2)

def eqn (d : Aux) (j t : R) : R :=
  d.num t ^ 3 - j * d.den t

variable (d : Aux)

@[simp] lemma map_num (f : R →+* S) (t) : f (d.num t) = d.num (f t) := by
  cases d <;> simp [num,map_ofNat]

@[simp] lemma map_den (f : R →+* S) (t) : f (d.den t) = d.den (f t) := by
  cases d <;> simp [den,map_ofNat]

@[simp] lemma map_eqn (f : R →+* S) (j t) :
    f (d.eqn j t) = d.eqn (f j) (f t) := by simp [eqn]

lemma num_eq {t} (h : b*t=1) :
    d.num t = (curve b (d.coeff b)).c₄ * t ^ d.wt := by
  cases d <;> simp [num,wt,curve,coeff,c₄,b₂,b₄] <;> grind only

lemma den_eq {t} (h : b*t=1) :
    d.den t = (curve b (d.coeff b)).Δ * (t ^ d.wt)^3 := by
  cases d <;> simp [den,wt,curve,coeff,Δ,b₂,b₄,b₆,b₈] <;> grind only

private lemma num_den_field (hd : (d.n : K) ≠ 0) (t : K) (hz : d.den t = 0) :
    d.num t ≠ 0 := by
  intro hn
  cases d
  · simp only [num,den,n,Nat.cast_ofNat] at *
    apply (pow_ne_zero 2 hd)
    linear_combination hn - hz
  · simp [num,den,n] at *
    have ht : t ≠ 0 := by rintro rfl; simp at hn
    apply mul_ne_zero hd (pow_ne_zero 2 ht)
    linear_combination hn + (t^2+t-1) * hz.resolve_left ht

lemma den_unit (hd : IsUnit (d.n : R)) {j t : R} (he : d.eqn j t = 0) :
    IsUnit (d.den t) := by
  apply unit_of_field
  intro K _ f hz
  rw [map_den] at hz
  have he := congrArg f he
  rw [map_eqn, map_zero, eqn, hz, mul_zero, sub_zero] at he
  exact pow_ne_zero _ (d.num_den_field (by simpa using (hd.map f).ne_zero) _ hz) he

lemma of_den_unit {t : R} (hu : IsUnit (d.den t)) : IsUnit t := by
  cases d
  · exact isUnit_of_dvd_unit (dvd_mul_right ..) hu
  · exact isUnit_of_dvd_unit
      ((dvd_pow_self _ (by decide : (5:ℕ) ≠ 0)).trans (dvd_mul_right ..)) hu

open Polynomial

lemma num_monic : (d.num (X : R[X])).Monic := by
  cases d <;> apply monic_X_pow_add <;> compute_degree!

lemma degree_num [Nontrivial R] : (d.num (X : R[X])).natDegree = d.wt := by
  cases d <;> simp only [num,wt] <;> compute_degree!

lemma monic (j : R) : (d.eqn (C j) X).Monic := by
  nontriviality R
  apply (d.num_monic.pow 3).sub_of_left
  rw [degree_eq_natDegree (d.num_monic.pow 3).ne_zero, d.num_monic.natDegree_pow, degree_num]
  cases d <;> simp only [wt,den] <;> compute_degree!


lemma j_delta (E : EC R) : E.j * E.Δ = E.c₄ ^ 3 := by
  rw [j, ← coe_Δ' E.toWeierstrassCurve]
  rw [mul_right_comm, Units.inv_mul, one_mul]

lemma eqn_form (h : Form P b (d.coeff b)) {t} (ht : b*t=1) :
    d.eqn E.j t = 0 := by
  rw [eqn, d.num_eq ht, d.den_eq ht, ← h.curve_eq,
    mul_pow, ← mul_assoc, j_delta, sub_self]


lemma eqn_unique {t j k : R} (hu : IsUnit (d.den t))
    (hj : d.eqn j t = 0) (hk : d.eqn k t = 0) : j = k :=
  hu.mul_left_inj.mp ((sub_eq_zero.mp hj).symm.trans (sub_eq_zero.mp hk))

end Aux

/-! ### Y₁ parameters -/

/-- Parameter on the smooth d-level chart (without inverting d here). -/
@[ext]
structure Param (d : Aux) (R : Type) [CommRing R] where
  t : R
  unit : IsUnit (d.den t)

namespace Param
variable {d : Aux} (x : Param d R)

def coeff : R := ↑((d.of_den_unit x.unit).unit⁻¹)

lemma coeff_mul : x.coeff * x.t = 1 := (d.of_den_unit x.unit).unit.inv_mul

lemma delta : IsUnit (curve x.coeff (d.coeff x.coeff)).Δ := by
  have := x.unit
  rw [d.den_eq x.coeff_mul] at this
  exact isUnit_of_dvd_unit (dvd_mul_right ..) this

def ec : EC R := TNF.ec _ _ x.delta

def point : x.ec.Pt := TNF.point _ _ x.delta

lemma form : Form x.point x.coeff (d.coeff x.coeff) := TNF.form ..

lemma big : Big x.point := x.form.big

lemma torsion : d.n • x.point = 0 := (d.torsion_iff x.form).mpr rfl

lemma eqn : d.eqn x.ec.j x.t = 0 := d.eqn_form x.form x.coeff_mul

lemma coeff_eq {b : R} (h : b*x.t = 1) : x.coeff = b :=
  (d.of_den_unit x.unit).mul_left_inj.mp (x.coeff_mul.trans h.symm)

lemma ext_coeff {y} (h : x.coeff = coeff y) : x = y :=
  Param.ext (x.form.unit.mul_right_inj.mp (by rw [x.coeff_mul,h,y.coeff_mul]))

lemma unique {y} (e : x.ec.Iso (ec y)) (h : e.pt x.point = y.point) :
    x = y ∧ e.c = 1 :=
  have h' : Form (e.pt x.point) y.coeff (d.coeff y.coeff) := h ▸ y.form
  ⟨x.ext_coeff (x.form.unique e h').1,x.form.rigid e h'⟩

def map (f : R →+* S) : Param d S :=
  ⟨f x.t, by simpa using x.unit.map f⟩

@[simp] lemma t_map (f : R →+* S) : (x.map f).t = f x.t := rfl

@[simp] lemma coeff_map (f : R →+* S) : (x.map f).coeff = f x.coeff := by
  apply coeff_eq
  simpa using congrArg f x.coeff_mul

lemma map_ec (f : R →+* S) : x.ec.map f = (x.map f).ec := by
  have := x.form.map f
  rw [Aux.map_coeff, ← coeff_map] at this
  exact this.ext (x.map f).form

lemma map_point (f : R →+* S) :
    x.point.mapTo f (x.map_ec f) = (x.map f).point :=
  Coords.ext
    ⟨(x.form.map f).pt.aff, (x.form.map f).pt.fst, (x.form.map f).pt.snd⟩ (x.map f).form.pt

lemma map_j (f : R →+* S) : f x.ec.j = (x.map f).ec.j := by
  rw [← x.map_ec]
  exact (WeierstrassCurve.map_j ..).symm


lemma exists_of_form (h : Form P b (d.coeff b)) :
    ∃ x : Param d R, x.coeff = b := by
  let t : R := ↑(h.unit.unit⁻¹)
  have ht : b*t=1 := h.unit.unit.mul_inv
  have hu : IsUnit (d.den t) := by
    rw [d.den_eq ht]
    exact h.delta.mul ((h.unit.unit⁻¹.isUnit.pow _).pow _)
  exact ⟨⟨t,hu⟩, coeff_eq _ ht⟩

lemma normalize (h : Big P) (ht : d.n • P = 0) :
    ∃ (x : Param d R) (e : E.Iso x.ec), e.pt P = x.point := by
  obtain ⟨F,e,b,c,hf⟩ := h.normalize
  obtain rfl := (d.torsion_iff hf).mp (by rw [← map_nsmul,ht,map_zero])
  obtain ⟨x,rfl⟩ := exists_of_form hf
  obtain rfl := hf.ext x.form
  exact ⟨x,e,hf.pt.ext x.form.pt⟩

lemma normalize_field {E : EC K} {P : E.Pt} (h : addOrderOf P = d.n) :
    ∃ (x : Param d K) (e : E.Iso x.ec), e.pt P = x.point :=
  normalize (big_of_order (h.symm ▸ d.lt)) (h ▸ addOrderOf_nsmul_eq_zero _)

open Polynomial

lemma integral (f : S →+* R) {j : S} (hj : f j = x.ec.j) :
    RingHom.IsIntegralElem f x.t := by
  refine ⟨_, d.monic j, ?_⟩
  change eval₂RingHom f x.t (d.eqn (C j) X) = 0
  rw [Aux.map_eqn]
  simpa [hj] using x.eqn

lemma descend_fraction (x : Param d S)
    [Algebra R S] [IsFractionRing R S] [IsIntegrallyClosed R]
    (hu : IsUnit (d.n : R)) {j : R} (hj : algebraMap R S j = x.ec.j) :
    ∃ y : Param d R, y.map (algebraMap R S) = x := by
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (x.integral _ hj)
  have he : d.eqn j t = 0 := by
    apply IsFractionRing.injective R S
    rw [Aux.map_eqn, ht, hj, x.eqn, map_zero]
  exact ⟨⟨t,d.den_unit hu he⟩,Param.ext ht⟩

end Param

/-- Good reduction for unit-level 4 or 5 torsion with integral j. -/
theorem good_reduction [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
    {n : ℕ} (hn : n = 4 ∨ n = 5) (hu : IsUnit (n:R))
    (E : EC K) (P : E.Pt) (h : addOrderOf P = n)
    (hj : ∃ j:R, algebraMap R K j = E.j) :
    ∃ F : EC R, Nonempty (E.Iso (F.map (algebraMap R K))) := by
  obtain ⟨d,rfl⟩ : ∃ d : Aux, n = d.n :=
    hn.elim (fun h => ⟨.four,h⟩) (fun h => ⟨.five,h⟩)
  obtain ⟨x,e,_⟩ := Param.normalize_field h
  obtain ⟨j,hj⟩ := hj
  obtain ⟨y,rfl⟩ := x.descend_fraction hu (hj.trans e.j)
  exact ⟨y.ec, by rw [Param.map_ec]; exact ⟨e⟩⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.TNF
