module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
public import OAI.NumberTheory.Transcendence.Curves.Cover.Branch
import OAI.NumberTheory.Transcendence.Curves.Taylor.Growth
import OAI.NumberTheory.Transcendence.MumfordTate.F.Tame

/-!
# Puiseux integrality

The key for prime-to-p specialization: recover **all** coefficients by Euler
filters (= logarithmic Hasse derivatives).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open Polynomial LaurentSeries
open IsUltrametricDist

variable {k : Type} [Field k] {L : Line k} {Y : Cover L}
variable {Ω : Type} [NontriviallyNormedField Ω] {ι : k →+* Ω}

@[expose] public section

structure Clean (L : Line k) (ι : k →+* Ω) (z : Option k) : Prop where
  small : ‖ι (z.getD 0)‖ ≤ 1
  unit (e : ℕ+) : ‖ι (L.subst (.id k) z e
    (algebraMap k[X] L.R L.d)).leadingCoeff‖ = 1

structure Good (L : Line k) (ι : k →+* Ω) : Prop where
  coeff (n) : ‖ι (L.d.coeff n)‖ ≤ 1
  leading : ‖ι L.d.leadingCoeff‖ = 1
  trailing (y) (hy : L.d.IsRoot y) : ‖ι (taylor y L.d).trailingCoeff‖ = 1

structure Ordinary (L : Line k) (ι : k →+* Ω) (a : k) : Prop where
  small : ‖ι a‖ ≤ 1
  unit : ‖ι (L.d.eval a)‖ = 1


variable {a : k}

lemma Good.clean_none (h : Good L ι) : Clean L ι none :=
  ⟨by simp, fun e => by
    rw [HahnSeries.leadingCoeff_eq, L.order_subst_none, L.coeff_subst_none]
    exact h.leading⟩

lemma Ordinary.ne (h : Ordinary L ι a) : L.d.eval a ≠ 0 := by
  intro e
  simpa [e] using h.unit

lemma Ordinary.clean (h : Ordinary L ι a) : Clean L ι (some a) :=
  ⟨h.small, fun e => by
    rw [HahnSeries.leadingCoeff_eq, L.order_subst_some, map_id,
      rootMultiplicity_eq_zero h.ne, Nat.cast_zero, zero_mul, L.coeff_subst_zero]
    exact h.unit⟩

lemma Good.clean_root (h : Good L ι) (ha : L.d.IsRoot a) (hle : ‖ι a‖ ≤ 1) :
    Clean L ι (some a) :=
  ⟨hle, fun e => by
    rw [HahnSeries.leadingCoeff_eq, L.order_subst_some, L.coeff_subst_some,
      map_id, rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
    exact h.trailing a ha⟩

variable [IsUltrametricDist Ω]

lemma norm_sub_le_max (x y : Ω) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max x (-y)

lemma ultra_disk {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y-x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  simpa using (norm_add_le_max (y-x) x).trans (max_le hy hx)

lemma Good.disk (h : Good L ι) {x : Ω} (hx : ‖x‖ ≤ 1)
    (hd : ‖L.d.eval₂ ι x‖ = 1) (y : Ω) (hy : ‖y - x‖ < 1) :
    L.d.eval₂ ι y ≠ 0 := by
  have hy' := ultra_disk hx hy.le
  have pow (n : ℕ) : ‖y^n - x^n‖ ≤ ‖y-x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show _ - x^(n+1) = y^n*(y-x) + (y^n-x^n)*x by ring]
      refine (norm_add_le_max ..).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy')
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans ih
  have : ‖L.d.eval₂ ι y - L.d.eval₂ ι x‖ ≤ ‖y-x‖ := by
    rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i _ => ?_)
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.coeff i)).trans (pow i)
  intro e
  rw [e, zero_sub, norm_neg, hd] at this
  exact hy.not_ge this

lemma Good.clean_close [IsAlgClosed k] (h : Good L ι) (ha : ‖ι a‖ ≤ 1) :
    ∃ b, Clean L ι (some b) ∧ ‖ι (a-b)‖ < 1 := by
  by_cases e : ‖ι (L.d.eval a)‖ = 1
  · exact ⟨a, Ordinary.clean ⟨ha,e⟩, by simp⟩
  have hle : ‖ι (L.d.eval a)‖ < 1 := by
    apply lt_of_le_of_ne _ e
    rw [← eval₂_at_apply]
    exact Gauss.norm_eval_le ha _ h.coeff
  suffices ∃ b ∈ L.d.roots, ‖ι (a-b)‖ < 1 by
    obtain ⟨b,hb,h'⟩ := this
    exact ⟨b, h.clean_root ((mem_roots L.ne).mp hb)
      (ultra_disk ha (by rw [norm_sub_rev, ← map_sub]; exact h'.le)), h'⟩
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, map_mul, norm_mul, h.leading, one_mul] at hle
  contrapose! hle
  generalize L.d.roots = m at *
  induction m using Multiset.induction with
  | empty => simp
  | cons b m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (hle b (by simp)) (ih fun x hx => hle x (by simp [hx]))

/-- The prime-to-p criterion. -/
def Tame (Y : Cover L) (ι : k →+* Ω) : Prop :=
  ∃ g : ℕ, Y.SplittingBudget g ∧ ‖ι g‖ = 1

end

variable [IsUltrametricDist Ω]

namespace Euler

open MumfordTate.F.LogHasse
open PowerSeries (constantCoeff)
local notation "C'" => PowerSeries.C
local notation "π" => PowerSeries.coeff

def β (R : Type) [CommRing R] (i : ℤ) : PowerSeries R := (binomialUnit R ^ i).val

lemma map_beta {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i) :
    PowerSeries.map f (β R i) = β S i := by
  let u := Units.map (PowerSeries.map f).toMonoidHom
  have hu : u (binomialUnit R) = binomialUnit S := Units.ext (by
    change PowerSeries.map f (binomialUnit R).val = _
    simp [val_binomialUnit])
  change (u _).val = _
  rw [map_zpow, hu]
  rfl

lemma const_beta {R : Type} [CommRing R] (i) : constantCoeff (β R i) = 1 := by
  let u := Units.map (PowerSeries.constantCoeff (R := R)).toMonoidHom
  have hu : u (binomialUnit R) = 1 := Units.ext (by
    change constantCoeff (binomialUnit R).val = _
    simp [val_binomialUnit])
  change (u _).val = _
  rw [map_zpow, hu, one_zpow]
  rfl

lemma coeff_int {R : Type} [CommRing R] (q : R →+* Ω) (f : PowerSeries ℤ) (j) :
    ‖q (π j (PowerSeries.map (Int.castRingHom R) f))‖ ≤ 1 := by
  rw [PowerSeries.coeff_map, Int.coe_castRingHom, map_intCast]
  exact norm_intCast_le_one _ _

variable (Y) (z : Option k) (e : ℕ+)

def s : ℤ := z.elim (-(e:ℤ)) (fun _ => e)

def input : PowerSeries Y :=
  (β Y (s z e) - 1) * C' (Y.t - algebraMap k Y (z.getD 0))

lemma const_input : constantCoeff (input Y z e) = 0 := by simp [input, const_beta]

lemma subst : PowerSeries.HasSubst (input Y z e) := by
  change IsNilpotent (PowerSeries.constantCoeff _)
  simp [const_input]

def subHom : PowerSeries Y →+* PowerSeries Y :=
  (PowerSeries.substAlgHom (subst Y z e)).toRingHom

lemma sub_C (x) : subHom Y z e (C' x) = C' x :=
  (PowerSeries.substAlgHom (R := Y) (subst Y z e)).commutes _

lemma sub_X : subHom Y z e PowerSeries.X = input Y z e :=
  PowerSeries.substAlgHom_X _

lemma sub_eq (f) : subHom Y z e f = PowerSeries.subst (input Y z e) f :=
  congrFun (PowerSeries.coe_substAlgHom _) f

def shift : Y →+* PowerSeries Y := (subHom Y z e).comp Y.τ.toRingHom

lemma const_shift (x) : constantCoeff (shift Y z e x) = x := by
  have h : constantCoeff (subHom Y z e (Y.τ x - C' x)) = 0 := by
    rw [sub_eq]
    exact PowerSeries.constantCoeff_subst_eq_zero (const_input ..) _ (by simp)
  rwa [map_sub, sub_C, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h

variable {Y z e}

local notation "βt" => MumfordTate.F.LogHasse.taylor

lemma shift_branch (p : Y.Branch (.id k) z e) :
    (PowerSeries.map p.val.toRingHom).comp (shift Y z e) =
      (βt k).comp p.val.toRingHom := by
  refine Curves.Taylor.ext L.R (fun r => ?_) (fun x => ?_)
  · simp only [← RingHom.comp_apply]
    apply DFunLike.congr_fun
    apply L.hom_ext
    · intro c
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, shift,
        Sol.coe_toRingHom, Sol.commutes, RingHom.id_apply, sub_C, PowerSeries.map_C]
      exact (scale_C ..).symm
    · have h : p.val Y.t = HahnSeries.C (z.getD 0) + HahnSeries.single (s z e) 1 := by
        rw [Cover.Branch.t]
        cases z <;> simp [s]
      have m : PowerSeries.map (HahnSeries.C : k →+* k⸨X⸩)
          (binomialUnit k ^ s z e).val = β k⸨X⸩ (s z e) :=
        map_beta _ _
      simp only [RingHom.comp_apply, show algebraMap L.R Y _ = Y.t from rfl,
        shift, Sol.coe_toRingHom, Y.τ_t, map_add, sub_C, sub_X, PowerSeries.map_C,
        input, map_mul, map_sub, map_beta, map_one, h, Sol.commutes, RingHom.id_apply,
        MumfordTate.F.LogHasse.taylor, scale_single, scale_C, m]
      ring
  · simp only [RingHom.comp_apply, MumfordTate.F.constant_map, const_shift, constant_taylor]

def filter (z : Option k) (e : ℕ+) (i : ℤ) (n : ℕ) (x : Y) : Y :=
  π n (β Y (-i) * shift Y z e x)

lemma filtered (p : Y.Branch (.id k) z e) {x : Y} {i : ℤ}
    (h : HasOrder (p.val x) i) (n : ℕ) :
    HasOrder (p.val (filter z e i n x)) (n+i) ∧
    (p.val (filter z e i n x)).coeff (n+i) = (p.val x).coeff (n+i) := by
  let a := p.val (filter z e i n x)
  have ea : a = π n (β k⸨X⸩ (-i) * βt k (p.val x)) := by
    change p.val.toRingHom (π n _) = _
    have eq : PowerSeries.map p.val.toRingHom (shift Y z e x) = βt k (p.val x) :=
      DFunLike.congr_fun (shift_branch p) _
    rw [← PowerSeries.coeff_map, map_mul, map_beta, eq]
  let b := HahnSeries.single (-i) 1 * p.val x
  have ho : HasOrder b 0 := ((hasOrder_single ..).mul h).mono (by omega)
  have eb : π n (βt k b) = HahnSeries.single (-i) 1 * a := by
    have eq : βt k (HahnSeries.single (-i) 1) =
        C' (HahnSeries.single (-i) 1) * β k⸨X⸩ (-i) := by
      rw [MumfordTate.F.LogHasse.taylor, scale_single, mul_comm]
      congr 1
      exact map_beta _ _
    unfold b
    rw [map_mul, eq, mul_assoc, PowerSeries.coeff_C_mul, ea]
  constructor
  · rw [hasOrder_iff]
    intro j hj
    have := (order_taylor ho n).coeff_eq_zero (show j-i < n by omega)
    rwa [eb, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel] at this
  · have e := MumfordTate.F.LogHasse.coeff_taylor b n n
    rw [eb] at e
    simpa [b, HahnSeries.coeff_single_mul] using e

lemma filter_small (hz : ‖ι (z.getD 0)‖ ≤ 1) (q : Y.Pt ι) (hq : ‖Y.z q‖ ≤ 1)
    (x : Y) (M : ℝ) (h : ∀ j, ‖π j (Y.taylor q x)‖ ≤ M) (i : ℤ) (n : ℕ) :
    ‖q (filter z e i n x)‖ ≤ M := by
  have hm := (norm_nonneg _).trans (h 0)
  have hu (j m : ℕ) : ‖q (π j ((input Y z e)^m))‖ ≤ 1 := by
    rw [input, mul_pow, ← map_pow, PowerSeries.coeff_mul_C, map_mul, map_pow q,
      map_sub q, q.commutes, norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans (pow_le_one₀ (norm_nonneg _)
      ((norm_sub_le_max ..).trans (max_le hq hz)))
    have := coeff_int q.toRingHom ((β ℤ (s z e)-1)^m) j
    rwa [map_pow, map_sub, map_one, map_beta] at this
  have hs (j) : ‖q (π j (shift Y z e x))‖ ≤ M := by
    rw [shift, RingHom.comp_apply, sub_eq, PowerSeries.coeff_subst' (subst Y z e),
      finsum_eq_sum _ (PowerSeries.coeff_subst_finite' (subst Y z e) ..), map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg hm (fun m _ => ?_)
    rw [smul_eq_mul, map_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hu j m)).trans ?_
    specialize h m
    rw [Y.coeff_taylor, ← Y.coeff_τ] at h
    exact h
  rw [filter, PowerSeries.coeff_mul, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg hm (fun a _ => ?_)
  rw [map_mul, norm_mul]
  have := coeff_int q.toRingHom (β ℤ (-i)) a.1
  rw [map_beta] at this
  exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (hs _)

end Euler

variable [CharZero k] [IsAlgClosed Ω] [Cover.SpectralKit]
variable {z : Option k} {e : ℕ+}

/-- Leading coefficient bound, allowing poles, via Gauss point test. -/
lemma initial {w : Ω} (hw : IsGauss ι w) (hl : Good L ι)
    (hz : Clean L ι z) (hu : Y.Unwinds (.id k) z e)
    (x : Y) {M : ℝ} (hm : 0 ≤ M) (h : ∀ q : Y.Fiber ι w, ‖q.val x‖ ≤ M)
    (j : ℤ) (hj : ∀ p : Y.Branch (.id k) z e, HasOrder (p.val x) j)
    (p : Y.Branch (.id k) z e) :
    ‖ι ((p.val x).coeff j)‖ ≤ M := by
  obtain ⟨n,hx⟩ := Cover.exists_d_pow_smul_reg x
  let y := L.d^n • x
  let d := L.subst (.id k) z e (algebraMap k[X] L.R L.d)
  have hy (p : Y.Branch (.id k) z e) : p.val y = d^n * p.val x := by
    rw [show y = _ from Algebra.smul_def _ _, map_mul, map_pow, map_pow,
      IsScalarTower.algebraMap_apply k[X] L.R Y, Cover.Branch.algebraMap_apply]
  have unit (m : ℕ) : ‖ι (d^m).leadingCoeff‖ = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, HahnSeries.leadingCoeff_mul, map_mul, norm_mul, ih, one_mul]
      exact hz.unit e
  have ord := hasOrder_order (d^n)
  have h₁ (p : Y.Branch (.id k) z e) :
      HasOrder (p.val y) ((d^n).order + j) := by
    rw [hy]
    exact ord.mul (hj p)
  have h₂ := hu.initial_bound (σ := ι) (x := y)
    (Cover.SpectralKit.finite _ _) hx h₁ p
  rw [hy, ord.coeff_mul_add (hj p), ← HahnSeries.leadingCoeff_eq,
    map_mul, norm_mul, unit, one_mul] at h₂
  have hs : Y.spectral ι y ≤ M := by
    refine (Cover.SpectralKit.gauss hw hx hm).mpr (fun q => ?_)
    rw [Algebra.smul_def, map_mul, map_pow, map_pow, norm_mul, norm_pow]
    have : q.val (algebraMap k[X] Y L.d) = L.d.eval₂ ι w := by
      rw [IsScalarTower.algebraMap_apply k[X] L.R Y]
      conv => rhs; rw [← q.property]
      exact L.sol_poly (Y.res q.val) _
    rw [this]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (Gauss.norm_eval_le hw.norm_eq_one.le _ hl.coeff))).trans (h q)
  exact h₂.trans (Cover.spectralAt_le hm fun q hq =>
    (Cover.le_spectral hx q (ultra_disk hz.small hq)).trans hs)

/-- Integrality estimate at every coefficient on every branch. -/
public theorem puiseux {w : Ω} (hw : IsGauss ι w) (hl : Good L ι) (ht : Tame Y ι)
    (hz : Clean L ι z) (hu : Y.Unwinds (.id k) z e)
    (p : Y.Branch (.id k) z e) {x : Y} (hx : x ∈ Y.reg) (j : ℤ) :
    ‖ι ((p.val x).coeff j)‖ ≤ Y.spectral ι x := by
  have hm := Cover.spectral_nonneg Y ι x
  have hw' := hw.norm_eq_one.le
  have hd : ‖L.d.eval₂ ι w‖ = 1 :=
    le_antisymm (Gauss.norm_eval_le hw' _ hl.coeff)
      (hl.leading.ge.trans (hw.norm_coeff_le _ _))
  obtain ⟨g,hg,hunit⟩ := ht
  rw [map_natCast] at hunit
  have bd := Cover.SpectralKit.diskFinite Y ι hg zero_lt_one (hl.disk hw' hd)
  rw [hunit, one_pow, one_mul] at bd
  obtain ⟨m,hlo⟩ := exists_forall_hasOrder (fun q : Y.Branch (.id k) z e => q.val x)
  by_cases hj : j < m
  · rw [(hlo p).coeff_eq_zero hj, map_zero, norm_zero]
    exact hm
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n+m := ⟨(j-m).toNat, by omega⟩
  rw [← (Euler.filtered p (hlo p) n).2]
  refine initial hw hl hz hu _ hm (fun q => ?_) _
    (fun q => (Euler.filtered q (hlo q) n).1) p
  apply Euler.filter_small hz.small q.val (by rw [q.property]; exact hw')
  intro j
  simpa using bd.cauchy hm (fun q hq => Cover.le_spectral hx q (ultra_disk hw' hq.le)) q j

end OAI.NumberTheory.Transcendence.Exponential.RR.K
