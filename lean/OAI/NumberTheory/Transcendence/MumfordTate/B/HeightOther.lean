module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightUltra
public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightShort
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
import OAI.NumberTheory.Transcendence.MumfordTate.L.Denom
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Packet estimates finite away from p

Work at a Laurent Gauss fiber to bound all cusp coefficients at once.
The slopes-dependent cost is allowed to grow with packet degree;
it comes from a fixed finite set of primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves RCost L Deep
open scoped Matrix Kronecker Polynomial PowerSeries

variable {T F U Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh]
  {C : Core T F} {p m l : ℕ} [Fact p.Prime] {s t : Shape}

open Rat.AbsoluteValue
open scoped LaurentSeries

namespace OtherProbe

variable {q : ℕ} [Fact q.Prime]

def data (C : Core T F) (W : Warp T U) : (F ⊕ T) ⊕ F ⊕ (T × U) → ℚ⸨X⸩
  | .inl i => C.rd i
  | .inr (.inl i) => C.wd i
  | .inr (.inr (i,j)) => HahnSeries.C (W.slopes i j)

structure Den (C : Core T F) (W : Warp T U) (d : ℕ) : Prop where
  ne : d ≠ 0
  integral (i j) : IsIntegral ℤ ((d:ℚ) * (data C W i).coeff j)

omit [DecidableEq U] in
lemma exists_den (C : Core T F) (W : Warp T U) : ∃ d, Den C W d := by
  have h (i) : (data C W i).HasDenom := by
    rcases i with (_|(_|⟨_,_⟩))
    · exact (C.rd_denom _).hasDenom
    · exact (C.wd_denom _).hasDenom
    · exact LaurentSeries.HasDenom.C _
  obtain ⟨d,ne,hd⟩ := LaurentSeries.HasDenom.common h
  exact ⟨d,ne,hd⟩

lemma cp_norm (q : ℕ) [Fact q.Prime] (x : ℚ) :
    ‖algebraMap ℚ ℂ_[q] x‖ = padic q x := by
  rw [Subsingleton.elim (algebraMap ℚ ℂ_[q]) ((algebraMap ℚ_[q] _).comp (algebraMap ℚ _)),
    RingHom.comp_apply, norm_algebraMap, PX.padic_apply]
  simp

lemma int_le (q : ℕ) [Fact q.Prime] (z : ℤ) : padic q (z : ℚ) ≤ 1 := by
  rw [PX.padic_apply, Rat.cast_intCast]
  exact Padic.norm_int_le_one z

lemma nat_le (q : ℕ) [Fact q.Prime] (n : ℕ) : padic q (n : ℚ) ≤ 1 := by
  simpa using int_le q n

lemma powden_le (hq : q ≠ p) {x : ℚ} (h : ∃ z : ℤ, (p:ℚ)^m * x = z) :
    padic q x ≤ 1 := by
  obtain ⟨z,h⟩ := h
  have hp : padic q p = 1 := by
    rw [PX.padic_apply, Rat.cast_natCast, Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Fact.out).mpr hq
  simpa [← h, hp] using int_le q z

lemma lvl_le (hq : q ≠ p) (r : ZMod (p^m)) :
    padic q (lvl r) ≤ 1 := by
  refine powden_le (m := m) hq ⟨r.val, ?_⟩
  rw [lvl, QZ.rep_ofZMod, ← Nat.cast_pow, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne _)]
  simp

omit [Fact p.Prime] in
lemma pair_bound [Cover.SpectralKit] {L : Line ℚ} {A : Cover L} {P : Type} [Fintype P]
    {u v : P → A} {H : ℝ} (hv : Short p H v) (hu : Short p H u)
    (hq : q ≠ p) (i : ℕ) :
    padic q ((pair v u).coeff i) ≤ 1 := by
  rw [pair_eq, ← cp_norm, Polynomial.finsetSum_coeff, map_sum]
  let h := Cover.SpectralKit.finite A (algebraMap ℚ ℂ_[q])
  refine ultra_sum zero_le_one fun j =>
    (h.trace (A.reg.mul_mem (hv.regular j) (hu.regular j)) i).trans ?_
  rw [one_mul]
  refine (Cover.spectral_mul_le _ (hv.regular j) (hu.regular j)).trans ?_
  simpa using mul_le_mul (hv.other q hq j) (hu.other q hq j)
    (A.spectral_nonneg ..) zero_le_one

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] (σ : ℚ⸨X⸩ →+* K)

def graph : AlgRel ℚ ℚ⟦X⟧ K where
  rel a x := LaurentSeries.HasDenom (a : ℚ⸨X⸩) ∧ σ a = x
  add := fun f g => by rw [map_add]; exact ⟨f.1.add g.1, by rw [map_add, f.2, g.2]⟩
  mul := fun f g => by rw [map_mul]; exact ⟨f.1.mul g.1, by rw [map_mul, f.2, g.2]⟩
  algebraMap r := by
    rw [PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    exact ⟨LaurentSeries.HasDenom.C r, DFunLike.congr_fun (Subsingleton.elim
      (σ.comp HahnSeries.C) (algebraMap ℚ K)) r⟩

def z := σ (HahnSeries.single 1 1)

abbrev fiber {L : Line ℚ} (A : Cover L) := A.Fiber (algebraMap ℚ K) (z σ)

abbrev poly := Polynomial.eval₂RingHom (algebraMap ℚ K) (z σ)

lemma graph_poly (a : ℚ[X]) : (graph σ).rel a (poly σ a) := by
  refine ⟨LaurentSeries.HasDenom.polynomial a, ?_⟩
  have e := Gauss.map_laurent_poly σ a
  rw [Subsingleton.elim (σ.comp _) (algebraMap ℚ K)] at e
  exact e

section
variable {L : Line ℚ} {A : Cover L} (x : fiber σ A)

def atSheet : A.Cusp →+* K :=
  Cover.Cusp.eval σ x.1.toRingHom
    (fun a => (x.1.commutes a).trans (DFunLike.congr_fun
      (Subsingleton.elim (algebraMap ℚ K) (σ.comp HahnSeries.C)) a)) x.2

lemma sheet_act (fr : A.Frame Sh) (y : A.Cusp) (j : Sh) :
    ∑ i, x.1 (fr i) * σ (Cover.Cusp.mulMat fr.toBasis y i j) =
      atSheet σ x y * x.1 (fr j) := by
  have e := congrArg (atSheet σ x) (Cover.Cusp.sum_tmul_coord (y * A.cusp (fr j)) fr.toBasis)
  have ht (s : _) (v : A) : atSheet σ x (s ⊗ₜ[L.R] v) = σ s * x.1 v :=
    Cover.Cusp.eval_tmul σ x.1.toRingHom _ _ s v
  have hc (v : A) : atSheet σ x (A.cusp v) = x.1 v := by
    change atSheet σ x (1 ⊗ₜ[L.R] v) = x.1 v
    rw [ht, map_one, one_mul]
  rw [map_mul, map_sum, hc] at e
  simpa only [Cover.Cusp.mulMat_apply, ht, mul_comm] using e

end

variable {σ} (h : IsLaurentGauss (padic q) σ)
include h

lemma coeff_bound {a x} (hx : (graph σ).rel a x) (i : ℕ) :
    padic q (PowerSeries.coeff i a) ≤ ‖x‖ := by
  rw [← hx.2]
  simpa using h.coeff_le (hx.1.bounded_padic q) (i : ℤ)

lemma gauss : IsGauss (algebraMap ℚ K) (z σ) := by
  rw [Subsingleton.elim (algebraMap ℚ K) (σ.comp (algebraMap ℚ _))]
  exact h.isGauss

lemma gauss_norm (x : ℚ) : ‖algebraMap ℚ K x‖ = padic q x := by
  rw [Subsingleton.elim (algebraMap ℚ K) (σ.comp (algebraMap ℚ _))]
  exact h.norm_algebraMap x

omit [Fact p.Prime] in
lemma short_sheet [Cover.SpectralKit] [IsUltrametricDist K] [IsAlgClosed K]
    {L : Line ℚ} {A : Cover L} {P : Type}
    (hq : q ≠ p) {H : ℝ} {u : P → A} (hu : Short p H u) (x : fiber σ A) (i) :
    ‖x.val (u i)‖ ≤ 1 := by
  apply (Cover.SpectralKit.gauss (gauss h) (hu.regular i) zero_le_one).mp _ x
  rw [(Cover.SpectralKit.finite A _).congr (Cover.SpectralKit.finite A (algebraMap ℚ ℂ_[q]))
    (fun a => by rw [gauss_norm h, cp_norm]) (hu.regular i)]
  exact hu.other q hq i

variable [MatricesTheorem] [Cover.SpectralKit] [IsUltrametricDist K] [IsAlgClosed K]

omit [DecidableEq U] in
lemma answer (W : Warp T U) (M : Panel T F s t)
    (n : ℕ) (tag : Tag C p m) (fr : tag.A.Frame Sh)
    {v : t.pack F U l → tag.A} {u : s.pack F U l → tag.A} (r : ZMod (p^m))
    (hq : q ≠ p) {d : ℕ} (den : Den C W d)
    {G H : ℝ} (fair : tag.Fair G)
    (hv : Short p H v) (hu : Short p H u) (i : ℕ) :
    padic q (PowerSeries.coeff i (response W M n tag fr v u r)) ≤
      ((padic q d)⁻¹)^(4*s.d*2) := by
  let D := (Cover.Cusp.mulMat fr.toBasis (tag.mark.J r)).map σ
  have hd (a b) : (graph σ).rel (tag.mark.D fr r a b) (D a b) := by
    have ht := MatricesTheorem.regular tag.mark fr
    refine ⟨(ht.denom r a b).hasDenom, ?_⟩
    exact congrArg σ (congrFun (congrFun (ht.coe_D r) a) b)
  apply (coeff_bound h (response_rel W M n tag fr v u r (graph σ) (graph_poly σ) hd
    (rd := fun i => σ (C.rd i)) (fun i => ⟨(C.rd_denom i).hasDenom, rfl⟩)
    (wd := fun i => σ (C.wd i)) (fun i => ⟨(C.wd_denom i).hasDenom, rfl⟩)) i).trans

  have hx := tag.A.isSplitting (PX.good C.line (gauss h).transcendental).ne_zero
  rw [poly, probe_split _ _ _ D _ hx hv.regular hu.regular
    (fun x => atSheet σ x (tag.mark.J r))
    (fun x j => sheet_act σ x fr (tag.mark.J r) j)]
  have hp : 0 < padic q d := (padic q).pos (by exact_mod_cast den.ne)
  have hB := (one_le_inv₀ hp).mpr (nat_le q d)
  have h0 := pow_nonneg (zero_le_one.trans hB) (4*s.d*2)
  have hdta (j) : ‖σ (data C W j)‖ ≤ (padic q d)⁻¹ := by
    apply h.norm_le
    intro k
    rw [← one_div, le_div_iff₀' hp, ← map_mul]
    exact Arith.abv_le_one_of_isIntegral (PX.padic_nonarch q) (den.integral j k)
  refine ultra_sum h0 fun x => ultra_sum h0 fun a => unit_left (short_sheet h hq hv x a)
    (ultra_sum h0 fun b => unit_right (unit_left ?_
      (ultra_tile hB W M _ _
        (fun i => hdta (.inl i)) (fun i => hdta (.inr (.inl i))) ?_ ?_ ?_ a b))
      (short_sheet h hq hu x b))
  · rcases IsIdempotentElem.iff_eq_zero_or_one.mp
      ((tag.mark.J_idem r).map (atSheet σ x)) with g|g <;> simp [g]
  · rw [Subsingleton.elim (algebraMap ℚ K) (σ.comp HahnSeries.C)]
    exact fun j k => hdta (.inr (.inr (j,k)))

  · intro j
    rw [gauss_norm h]
    exact (powden_le hq (fair.den j)).trans hB
  · rw [gauss_norm h]
    exact (lvl_le hq r).trans hB

end

variable [MatricesTheorem] [Cover.SpectralKit]

omit [DecidableEq U] in
lemma response_bound (W : Warp T U) (M : Panel T F s t)
    (n : ℕ) (tag : Tag C p m) (fr : tag.A.Frame Sh)
    {v : t.pack F U l → tag.A} {u : s.pack F U l → tag.A} (r : ZMod (p^m))
    (hq : q ≠ p) {d : ℕ} (den : Den C W d)
    {G H : ℝ} (fair : tag.Fair G)
    (hv : Short p H v) (hu : Short p H u) (i : ℕ) :
    padic q (PowerSeries.coeff i (response W M n tag fr v u r)) ≤
      ((padic q d)⁻¹)^(4*s.d*2) := by
  obtain ⟨K,_,_,_,_,σ,h⟩ := Gauss.exists_laurent (padic q) (PX.padic_nonarch q)
  let : CharZero K := (RingHom.charZero_iff σ.injective).mp inferInstance
  exact answer h W M n tag fr r hq den fair hv hu i

end OtherProbe

end OAI.NumberTheory.Transcendence.MumfordTate.B
