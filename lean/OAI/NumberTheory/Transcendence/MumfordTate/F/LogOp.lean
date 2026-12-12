module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.FAppend
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-!
# Finite log operations on the base

Interface for crystalline Frobenius matrices before passage to limits (§F).
The argument `u` records the ratio of divisor equations under a change of lift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Arith.Local L
open scoped LaurentSeries PowerSeries Polynomial

/-- Integers of Cp. -/
abbrev Integers (p : ℕ) [Fact p.Prime] : Type := integers ℂ_[p]

section Frobenius
variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S]

/-- Frobenius mod p, including the case of the zero ring. -/
def frob (h : (p : S) = 0) : S →+* S where
  toFun x := x ^ p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_one' := one_pow _
  map_mul' _ _ := mul_pow ..
  map_add' x y := by
    nontriviality S
    have := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h
    exact add_pow_char _ _ _

lemma frob_apply (h : (p : S) = 0) (x : S) : frob p h x = x ^ p := rfl

abbrev modBy (m : S) := Ideal.Quotient.mk (Ideal.span {m})

lemma dvd_sub_iff_mod {m x y : S} : m ∣ x - y ↔ modBy m x = modBy m y := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

omit [Fact p.Prime] in
lemma cast_quot_eq_zero {m : S} (hm : m ∣ (p : S)) : (p : S ⧸ Ideal.span {m}) = 0 := by
  rw [← map_natCast (modBy m), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hm

omit [Fact p.Prime] in
lemma unit_lift {m x : S} (hm : IsNilpotent m)
    (h : IsUnit (modBy m x)) : IsUnit x := by
  apply (IsNilpotent.isUnit_quotient_mk_iff _).mp h
  obtain ⟨n, hn⟩ := hm
  exact ⟨n, by rw [Ideal.span_singleton_pow, hn]; simp⟩

lemma modBy_self (m : S) : modBy m m = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end Frobenius

end OAI.NumberTheory.Transcendence.MumfordTate.F

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Base

open F Polynomial
open scoped LaurentSeries PowerSeries

variable (B : Base) {S T : Type*} [CommRing S] [CommRing T]

def qval (x : S) := (B.QOver S).eval x
def dval (x : S) := (B.dOver S).eval x

lemma dval_eq (x : S) : B.dval x = x * B.qval x := by
  rw [dval, dOver, eval_mul, eval_X, qval]

lemma qval_zero : B.qval (0 : S) = 1 := by
  rw [qval, ← coeff_zero_eq_eval_zero, coeff_zero_QOver]

lemma map_qval (f : S →+* T) (x : S) : f (B.qval x) = B.qval (f x) := by
  rw [qval, qval, ← eval_map_apply, map_QOver]

lemma map_dval (f : S →+* T) (x : S) : f (B.dval x) = B.dval (f x) := by
  rw [dval, dval, ← eval_map_apply, map_dOver]

lemma ordinary_iff_dval (x : S) : B.Ordinary x ↔ IsUnit (B.dval x) := Iff.rfl

variable {B} in
lemma Ordinary.qval {x : S} (h : B.Ordinary x) : IsUnit (B.qval x) :=
  ((B.ordinary_iff x).mp h).2

lemma isUnit_qval {x : S} (hx : IsNilpotent x) : IsUnit (B.qval x) :=
  unit_lift hx (by rw [map_qval, modBy_self, qval_zero]; exact isUnit_one)

lemma isUnit_qval_X : IsUnit (B.qval (PowerSeries.X : S⟦X⟧)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_qval, PowerSeries.constantCoeff_X,
      qval_zero]
  exact isUnit_one

open HahnSeries in
lemma ordinary_X : B.Ordinary (single 1 (1 : S) : S⸨X⸩) := by
  rw [ordinary_iff_dval, dval_eq]
  apply IsUnit.mul (LaurentSeries.isUnit_single_one _)
  rw [← ofPowerSeries_X, ← map_qval]
  exact B.isUnit_qval_X.map _

variable (p : ℕ)

/-- Canonical log ratio for the power lift. -/
def powerRatio (x : S) : S :=
  Ring.inverse (B.qval x ^ p) * B.qval (x ^ p)

lemma powerRatio_eq {x : S} (hx : IsUnit (B.qval x)) :
    B.qval x ^ p * B.powerRatio p x = B.qval (x ^ p) := by
  rw [powerRatio, ← mul_assoc, Ring.mul_inverse_cancel _ (hx.pow p), one_mul]

lemma isUnit_qval_map {x : S} (hx : IsUnit (B.qval x)) (f : S →+* T) :
    IsUnit (B.qval (f x)) := by
  rw [← map_qval]; exact hx.map _

lemma map_powerRatio (f : S →+* T) {x : S} (hx : IsUnit (B.qval x)) :
    f (B.powerRatio p x) = B.powerRatio p (f x) := by
  have h := B.isUnit_qval_map hx f
  apply (h.pow p).mul_right_inj.mp
  rw [powerRatio_eq _ _ h, ← map_qval, ← map_pow, ← map_mul,
      powerRatio_eq _ _ hx, map_qval, map_pow]

variable [Fact p.Prime]

lemma dvd_powerRatio_sub {x : S} (hx : IsUnit (B.qval x)) :
    (p : S) ∣ B.powerRatio p x - 1 := by
  rw [dvd_sub_iff_mod]
  apply ((hx.pow p).map (modBy (p : S))).mul_right_inj.mp
  rw [← map_mul, powerRatio_eq _ _ hx, map_one, mul_one, map_pow, map_qval, map_pow, map_qval]
  exact (B.map_qval (frob p (cast_quot_eq_zero p dvd_rfl)) _).symm

variable {B} in
lemma Ordinary.pow_nil {x : S} (h : B.Ordinary x) (hn : IsNilpotent (p : S)) :
    B.Ordinary (x ^ p) := by
  rw [ordinary_iff_dval]
  apply unit_lift hn
  rw [map_dval, map_pow, ← frob_apply p (cast_quot_eq_zero p dvd_rfl), ← map_dval, ← map_dval]
  exact IsUnit.map _ (IsUnit.map _ h)

end OAI.NumberTheory.Transcendence.MumfordTate.L.Base

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open L
open scoped LaurentSeries PowerSeries

variable (B : Base) {p : ℕ} [Fact p.Prime]

/-- Coordinates of a matched pair, including their log relation. -/
structure Matches (π : Integers p) {S : Type*} [CommRing S] (g : Integers p →+* S)
    (x y u : S) : Prop where
  nil : IsNilpotent (p : S)
  congr : g π ∣ y - x ^ p
  ratio : B.dval y = B.dval x ^ p * u
  congrD : g π ∣ u - 1

section
variable {B} {π : Integers p} {S T : Type*} [CommRing S] [CommRing T]
    {g : Integers p →+* S} {x y u : S}

lemma Matches.map (h : Matches B π g x y u) (f : S →+* T) :
    Matches B π (f.comp g) (f x) (f y) (f u) where
  nil := by simpa using h.nil.map f
  congr := by simpa only [RingHom.comp_apply, map_sub, map_pow] using map_dvd f h.congr
  ratio := by rw [← B.map_dval, ← B.map_dval, h.ratio, map_mul, map_pow]
  congrD := by simpa only [RingHom.comp_apply, map_sub, map_one] using map_dvd f h.congrD

lemma sq_map (hπ : π ^ 2 = p) (g : Integers p →+* S) : (g π)^2 = p := by
  rw [← map_pow, hπ, map_natCast]

lemma dvd_p (hπ : π ^ 2 = p) (g : Integers p →+* S) : g π ∣ (p : S) := by
  rw [← sq_map hπ g, sq]; exact dvd_mul_right ..

lemma Matches.isUnit (h : Matches B π g x y u) (hπ : π ^ 2 = p) : IsUnit u := by
  apply unit_lift (m := g π)
  · apply IsNilpotent.of_pow (m := 2); rw [sq_map hπ]; exact h.nil
  · rw [dvd_sub_iff_mod.mp h.congrD, map_one]; exact isUnit_one

lemma Matches.unique (h : Matches B π g x y u) {v : S} (h' : Matches B π g x y v)
    (hx : B.Ordinary x) : u = v := by
  rw [B.ordinary_iff_dval] at hx
  exact (hx.pow p).mul_right_inj.mp (h.ratio.symm.trans h'.ratio)

lemma matches_power (hπ : π ^ 2 = p) (g : Integers p →+* S)
    (x : S) (hx : IsUnit (B.qval x)) (hn : IsNilpotent (p : S)) :
    Matches B π g x (x ^ p) (B.powerRatio p x) where
  nil := hn
  congr := by simp
  ratio := by rw [B.dval_eq, B.dval_eq, mul_pow, mul_assoc, B.powerRatio_eq p hx]
  congrD := (dvd_p hπ g).trans (B.dvd_powerRatio_sub p hx)
end

/-- A scalar operation on matched log points (e.g. an entry of a Frobenius matrix). -/
structure LogOp (π : Integers p) where
  sq : π ^ 2 = p
  val {S : Type} [CommRing S] (g : Integers p →+* S) (x y u : S) (h : Matches B π g x y u) : S
  natural {S T : Type} [CommRing S] [CommRing T] g x y u h (f : S →+* T) :
    f (val g x y u h) = val (f.comp g) (f x) (f y) (f u) (h.map f)

namespace LogOp
variable {B} {π : Integers p} (L : LogOp B π)
    {S T : Type} [CommRing S] [CommRing T]

lemma val_congr {g g' : Integers p →+* S} {x x' y y' u u' : S} {h h'}
    (hg : g = g') (hx : x = x') (hy : y = y') (hu : u = u') :
    L.val g x y u h = L.val g' x' y' u' h' := by
  subst_vars; rfl

/-- Use the power lift, including the canonical ratio. -/
def power (g : Integers p →+* S) (x : S)
    (hx : IsUnit (B.qval x)) (hn : IsNilpotent (p : S)) : S :=
  L.val g x _ _ (matches_power L.sq g x hx hn)

lemma power_congr {g g' : Integers p →+* S} {x x' : S} {hx hx' hn}
    (hg : g = g') (h : x = x') :
    L.power g x hx hn = L.power g' x' hx' hn := by
  subst_vars; rfl

lemma map_power (f : S →+* T) (g : Integers p →+* S) (x : S)
    (hx : IsUnit (B.qval x)) (hn : IsNilpotent (p : S)) :
    f (L.power g x hx hn) = L.power (f.comp g) (f x)
      (B.isUnit_qval_map hx f) (by simpa using hn.map f) := by
  unfold power
  rw [L.natural]
  exact L.val_congr rfl rfl (map_pow ..) (B.map_powerRatio p f hx)

end LogOp

open LaurentSeries

/-- Laurent monomial X⁻¹ in the chart at infinity. -/
def infinity (S : Type*) [CommRing S] : S⸨X⸩ := HahnSeries.single (-1) 1

lemma isUnit_infinity (S : Type*) [CommRing S] : IsUnit (infinity S) :=
  isUnit_single_one _

omit [Fact p.Prime] in
lemma isNilpotent_laurent {S : Type*} [CommRing S] (h : IsNilpotent (p : S)) :
    IsNilpotent (p : S⸨X⸩) := by
  simpa using h.map (algebraMap S S⸨X⸩)

namespace LogOp

variable {B} {π : Integers p} (L : LogOp B π)

/-- A power-lift specialization at infinity. -/
def atInfinity {S : Type} [CommRing S] (g : Integers p →+* S)
    (hx : B.Ordinary (infinity S)) (hn : IsNilpotent (p : S)) : S⸨X⸩ :=
  L.power ((algebraMap S _).comp g) (infinity S) hx.qval (isNilpotent_laurent hn)

/-- Uniform finite pole bound at infinity. -/
def FinitePole : Prop :=
  ∃ c : ℤ, ∀ (S : Type) [CommRing S] (g : Integers p →+* S) hx hn,
    HasOrder (L.atInfinity g hx hn) c

theorem finitePole_of_transition {R : Type*} [CommRing R] (i : R →+* Integers p)
    {I J V : Type*} [Fintype V] (a : I) (b : J)
    (A : Matrix I V R⸨X⸩) (D : Matrix V J R⸨X⸩)
    (h : ∀ (S : Type) [CommRing S] (g : Integers p →+* S) hx hn,
      ∃ M : Matrix V V S⟦X⟧, L.atInfinity g hx hn =
        (A.map (mapHom (g.comp i)) * M.map (HahnSeries.ofPowerSeries ℤ S) *
          D.map (mapHom (g.comp i))) a b) :
    L.FinitePole := by
  obtain ⟨r, hr⟩ := exists_forall_hasOrder (A a)
  obtain ⟨s, hs⟩ := exists_forall_hasOrder (fun v => D v b)
  refine ⟨r+0+s, fun S _ g hx hn => ?_⟩
  obtain ⟨M, hM⟩ := h S g hx hn
  rw [hM, Matrix.mul_apply]
  refine hasOrder_sum (fun v _ => HasOrder.mul ?_ ((hs v).mapHom _))
  rw [Matrix.mul_apply]
  exact hasOrder_sum (fun w _ => ((hr w).mapHom _).mul (hasOrder_coe _))

end LogOp

/-! ## Interface after taking limits -/

open Arith.Local Deep

/-- Prime-to-p root of unity. -/
def IsTeich (a : Integers p) : Prop :=
  ∃ n : ℕ, p.Coprime n ∧ a ^ n = 1

/-- Laurent series of controlled pole slope. -/
abbrev SlopeRing (p : ℕ) [Fact p.Prime] : Type :=
  slopeAlgebra (B.QOver ℂ_[p])

/-- Embedding power series over integers into Laurent series over Cp. -/
def cuspIntegral (p : ℕ) [Fact p.Prime] : (Integers p)⟦X⟧ →+* ℂ_[p]⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ _).comp (PowerSeries.map (algebraMap (Integers p) _))

variable {B}

/-- Canonical finite-power test point at the cusp is legitimate.
Used with arbitrary morphisms into rings with p nilpotent, to detect
identities in power series over integers. -/
lemma cusp_test_ok {S : Type} [CommRing S] (g : (Integers p)⟦X⟧ →+* S) :
    IsUnit (B.qval (g PowerSeries.X)) :=
  B.isUnit_qval_map B.isUnit_qval_X g

/-- Interface to integrating finite log operations as elements of the slope ring. -/
structure SlopeKit (B : Base) (p : ℕ) [Fact p.Prime] where
  here : B.line.R →+* SlopeRing B p
  there : B.line.R →+* SlopeRing B p
  coe_here_t : (here B.line.t).1 = HahnSeries.single 1 1
  coe_there_t : (there B.line.t).1 = (here B.line.t).1 ^ p
  point (a : Integers p) (ha : B.Ordinary a) : SlopeRing B p →ₐ[ℂ_[p]] ℂ_[p]
  point_here_t (a ha) : point a ha (here B.line.t) = a
  detect (x y : SlopeRing B p) :
    (∀ (a : Integers p), IsTeich a → ∀ ha, point a ha x = point a ha y) → x = y
  cusp {π : Integers p} (L : LogOp B π) : (Integers p)⟦X⟧
  map_cusp {π : Integers p} (L : LogOp B π) {S : Type} [CommRing S] (g : (Integers p)⟦X⟧ →+* S) hn :
    g (cusp L) = L.power (g.comp PowerSeries.C) (g PowerSeries.X) (cusp_test_ok g) hn
  specialize {π : Integers p} (L : LogOp B π) (a : Integers p) (ha : B.Ordinary a) : Integers p
  map_specialize {π : Integers p} (L : LogOp B π) (a : Integers p) (ha : B.Ordinary a)
      {S : Type} [CommRing S] (g : Integers p →+* S) hn :
    g (specialize L a ha) = L.power g (g a) ((ha.map g).qval) hn
  realize {π : Integers p} (L : LogOp B π) (h : L.FinitePole) : SlopeRing B p
  coe_realize {π : Integers p} (L : LogOp B π) (h) :
    (realize L h).1 = cuspIntegral p (cusp L)
  point_realize {π : Integers p} (L : LogOp B π) (h a ha) :
    point a ha (realize L h) = specialize L a ha

open Filter in
def KitClaim : Prop :=
  ∀ B : Base, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Nonempty (SlopeKit B p)

lemma line_ext (L : Curves.Line ℚ) {S : Type*} [CommRing S] (f g : L.R →+* S)
    (h : f L.t = g L.t) (x : L.R) : f x = g x := by
  let i := f.comp (algebraMap ℚ L.R)
  let f' : Sol i L.R := ⟨f, fun _ => rfl⟩
  let g' : Sol i L.R :=
    ⟨g, fun y => DFunLike.congr_fun (Subsingleton.elim (g.comp (algebraMap ℚ L.R)) i) y⟩
  have : f' = g' := L.sol_ext h
  exact DFunLike.congr_fun this x

def laurentCp (p : ℕ) [Fact p.Prime] : ℚ⸨X⸩ →+* ℂ_[p]⸨X⸩ :=
  mapHom (algebraMap ℚ _)

/-- The two embeddings of power series agree. -/
lemma laurentCp_coe (x : ℚ⟦X⟧) :
    laurentCp p (x : ℚ⸨X⸩) = cuspCp p x :=
  mapHom_coe ..

namespace SlopeKit
variable (K : SlopeKit B p)

lemma coe_here (x : B.line.R) :
    (K.here x).1 = laurentCp p (algebraMap B.line.R _ x) := by
  refine line_ext B.line ((slopeAlgebra _).val.toRingHom.comp K.here)
    ((laurentCp p).comp (algebraMap B.line.R _)) ?_ x
  change (K.here B.line.t).1 = _
  rw [K.coe_here_t, RingHom.comp_apply, B.line.cusp_t, laurentCp, mapHom_single,
      map_one (algebraMap ..)]

lemma coe_there (x : B.line.R) :
    (K.there x).1 = phi p (K.here x).1 := by
  let i := (slopeAlgebra (B.QOver ℂ_[p])).val.toRingHom
  refine line_ext B.line (i.comp K.there) ((phi p).toRingHom.comp (i.comp K.here)) ?_ x
  change (K.there B.line.t).1 = phi p (K.here B.line.t).1
  erw [K.coe_there_t, K.coe_here_t, phi, expand_single, HahnSeries.single_pow]
  simp

lemma point_there_t (a : Integers p) (ha : B.Ordinary a) :
    K.point a ha (K.there B.line.t) = (a : ℂ_[p]) ^ p := by
  have h : K.there B.line.t = K.here B.line.t ^ p := Subtype.ext K.coe_there_t
  rw [h, map_pow, K.point_here_t]

lemma point_here (a : Integers p) (ha : B.Ordinary a)
    (q : B.line.R →+* ℂ_[p]) (hq : q B.line.t = a) (x : B.line.R) :
    K.point a ha (K.here x) = q x :=
  line_ext B.line ((K.point a ha).toRingHom.comp K.here) q
    ((K.point_here_t a ha).trans hq.symm) x

lemma point_there (a : Integers p) (ha : B.Ordinary a)
    (q : B.line.R →+* ℂ_[p]) (hq : q B.line.t = (a : ℂ_[p]) ^ p) (x : B.line.R) :
    K.point a ha (K.there x) = q x :=
  line_ext B.line ((K.point a ha).toRingHom.comp K.there) q
    ((K.point_there_t a ha).trans hq.symm) x

end SlopeKit

end OAI.NumberTheory.Transcendence.MumfordTate.F
