module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Tube
public import Mathlib.RingTheory.Henselian
import OAI.RingTheory.HenselianPair.Lifting
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Henselian property of the plus ring

For either flavor, the ring of power bounded elements is Henselian
along p. Consequently the tube inverts Nisnevich maps of polynomial models.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

open TateAlgebra CategoryTheory

variable {s : Flavor} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
open Polynomial

namespace Space

namespace Hen

variable {A : Type} [NormedRing A] [IsUltrametricDist A] [NormOneClass A]

private lemma pow_dist (x y : A) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← sub_add_sub_cancel _ (x^n * y), ← mul_sub, ← sub_mul]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hx)))
    · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)

private lemma fixed [CompleteSpace A] {ι : Type} [Fintype ι] (a : ι → A) (d : ι → ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hlt : c < 1) (ha : ∀ i, ‖a i‖ ≤ c) :
    ∃ x : A, ‖x‖ ≤ 1 ∧ x = ∑ i, a i * x^(d i) := by
  let f := fun x : A => ∑ i, a i * x^(d i)
  let S := {x : A | ‖x‖ ≤ 1}
  have cl : IsComplete S := (isClosed_le continuous_norm continuous_const).isComplete
  have fs : Set.MapsTo f S S := fun _ hx =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
      (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ((ha i).trans hlt.le)).trans
        ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hx)))
  have hf : ContractingWith ⟨c, hc⟩ (Set.MapsTo.restrict _ _ _ fs) := by
    refine ⟨hlt, .of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ c * dist x.val y.val
    unfold f
    rw [dist_eq_norm, dist_eq_norm, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hc (norm_nonneg _)) fun i _ => ?_
    rw [← mul_sub]
    exact (norm_mul_le ..).trans (mul_le_mul (ha i)
      (pow_dist _ _ x.property y.property _) (norm_nonneg _) hc)
  obtain ⟨x, hx, e, -⟩ := ContractingWith.exists_fixedPoint' cl fs hf (x := 0)
    (by simp [S]) (edist_ne_top _ _)
  exact ⟨x, hx, e.symm⟩

variable [CompleteSpace K] [IsAlgClosed K]

private lemma transfer (s : Flavor) (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (ι : Type) [Finite ι]
    {r : Radius} (hr : 1 < r) :
    ∃ g : T ι K r →ₐ[K] s.Ball ι K, (∀ i, g (T.X i) = s.X i) ∧ ∀ z, ‖g z‖ ≤ ‖z‖ := by
  cases s
  · exact ⟨T.res hr.le, T.res_X hr.le, T.norm_res_le hr.le⟩
  · exact ⟨toW hr, W.toW_X hr, W.norm_toW_le hr⟩

open Filter

private lemma solve (X : Space s K) {p : ℕ} (hp : ‖(p : K)‖ < 1)
    {ι : Type} [Fintype ι] (a : ι → X.plus) (d : ι → ℕ) :
    ∃ x : X.plus, x = ∑ i, p * a i * x^(d i) := by
  have lim := tendsto_coe.const_mul ‖(p : K)‖
  rw [mul_one] at lim
  have ev : ∀ᶠ r in above, 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, c⟩ := (ev.and (lim.eventually (gt_mem_nhds hp))).exists
  obtain ⟨x, hx, e⟩ := fixed (fun i => p * (T.X i : T ι K r)) d
    (‖(p : K)‖ * r) (mul_nonneg (norm_nonneg _) r.2.le) c (fun i => by
      rw [← map_natCast (algebraMap K (T ι K r)), ← Algebra.smul_def, norm_smul, T.norm_X])
  obtain ⟨g, gx, hg⟩ := transfer s K ι hr
  let f := toBall a
  let h := f.algh.comp g
  have tx (i) : h (T.X i) = a i :=
    (congrArg f.algh (gx i)).trans (congrArg Subtype.val (coords_toBall a i))
  have mem : h x ∈ X.plus :=
    f.mem_plus (fun t => (Flavor.point_le t _).trans ((hg x).trans hx))
  refine ⟨⟨h x, mem⟩, X.plus.subtype_injective ?_⟩
  simp only [map_sum, map_mul, map_natCast, map_pow]
  have eq := congrArg h e
  simp only [map_sum, map_mul, map_natCast, map_pow, tx] at eq
  exact eq

lemma fixed_poly (X : Space s K) {p : ℕ} (hp : ‖(p : K)‖ < 1) (q : Polynomial X.plus) :
    ∃ x, x = p * q.eval x := by
  obtain ⟨x, e⟩ := solve X hp (fun i : Fin (q.natDegree+1) => q.coeff i) (fun i => i.val)
  refine ⟨x, ?_⟩
  rw [eval_eq_sum_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  simpa only [mul_assoc] using e

end Hen

namespace Hen

variable {A : Type} [CommRing A] {I : Ideal A}

private theorem taylor2 (f : A[X]) (a : A) :
    ∃ q : A[X], ∀ x,
      f.eval (x+a) = f.eval a + x * (derivative f).eval a + x^2 * q.eval x := by
  refine ⟨(taylor a f).divX.divX, fun x => ?_⟩
  have h := X_mul_divX_add (taylor a f)
  nth_rw 1 [← X_mul_divX_add (taylor a f).divX] at h
  rw [coeff_divX, taylor_coeff_one, taylor_coeff_zero] at h
  rw [← taylor_eval]
  conv => lhs; rw [← h]
  simp only [eval_add, eval_mul, eval_X, eval_C]
  ring

private lemma of_fixed (hj : I ≤ Ideal.jacobson ⊥)
    (solve : ∀ c ∈ I, ∀ q : A[X], ∃ x ∈ I, x = c + x^2 * q.eval x) :
    HenselianRing A I := by
  refine ⟨hj, fun f _ a ha hd => ?_⟩
  have := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨b, hb⟩ := (isUnit_of_map_unit _ _ hd).exists_right_inv
  obtain ⟨q, hq⟩ := taylor2 f a
  obtain ⟨x, hx, e⟩ := solve _ (I.mul_mem_left (-b) ha) (C (-b) * q)
  rw [eval_mul, eval_C] at e
  refine ⟨x+a, ?_, by rwa [add_sub_cancel_right]⟩
  rw [IsRoot.def, hq]
  linear_combination (derivative f).eval a * e - (f.eval a + x^2 * q.eval x) * hb

lemma of_solve {p : A} (solve : ∀ q : A[X], ∃ x, x = p * q.eval x) :
    HenselianRing A (Ideal.span {p}) := by
  apply of_fixed
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨x, e⟩ := solve (-(C y * (X + 1)))
    simp only [eval_neg, eval_mul, eval_C, eval_add, eval_X, eval_one] at e
    exact isUnit_iff_exists_inv.mpr ⟨x+1, by linear_combination e⟩
  · intro c hc q
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hc
    obtain ⟨z, e⟩ := solve ((C a + X)^2 * q.comp (C p * (C a + X)))
    simp only [eval_mul, eval_pow, eval_add, eval_comp, eval_C, eval_X] at e
    exact ⟨p*(a+z), Ideal.mem_span_singleton.mpr (dvd_mul_right ..), by linear_combination p*e⟩

end Hen

theorem plus_henselian [CompleteSpace K] [IsAlgClosed K] (X : Space s K)
    {p : ℕ} (hp : ‖(p : K)‖ < 1) :
    HenselianRing X.plus (Ideal.span {(p : X.plus)}) :=
  Hen.of_solve (Hen.fixed_poly X hp)

end Space

namespace Tube

variable [CompleteSpace K] [IsAlgClosed K]
variable {R : Type} [CommRing R] {p : ℕ} {D E : PolynomialModel R p}

lemma nis_lift {f : E ⟶ D} (h : PolynomialModel.Nis f)
    (A : Type) [CommRing A] (hen : HenselianRing A (Ideal.span {(p : A)}))
    (a : D.A →+* A) :
    ∃! c : E.A →+* A, c.comp f.rh = a := by
  let I := Ideal.span {(p : A)}
  let := a.toAlgebra
  let := f.rh.toAlgebra
  have : Algebra.Etale D.A E.A := h.etale
  have p0 : (p : A ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := (h.iso p0).2 (algebraMap D.A _)
  let g : E.A →ₐ[D.A] A ⧸ I := { c with commutes' := DFunLike.congr_fun hc }
  obtain ⟨u, hu⟩ := RingTheory.HenselianPair.smooth_lift I g
  have eq : u.toRingHom.comp f.rh = a := RingHom.ext u.commutes
  refine ⟨u.toRingHom, eq, fun d ed => ?_⟩
  let v : E.A →ₐ[D.A] A := { d with commutes' := DFunLike.congr_fun ed }
  have w : (Ideal.Quotient.mk I).comp d = (Ideal.Quotient.mk I).comp u.toRingHom :=
    (h.iso p0).1 (by dsimp only;rw [RingHom.comp_assoc, RingHom.comp_assoc, ed, eq])
  exact congrArg AlgHom.toRingHom (RingTheory.HenselianPair.unramified_ext I hen.jac v u (DFunLike.congr_fun w))

lemma nis (s : Flavor) (b : Base R p K) {f : E ⟶ D} (h : PolynomialModel.Nis f) :
    IsIso ((tube s b).map f) := by
  have lift {T} (g : T ⟶ (tube s b).obj D) : ∃! i, i ≫ (tube s b).map f = g := by
    have w := nis_lift h _ (T.toSpace.plus_henselian b.lt) (coord g)
    obtain ⟨a, ha⟩ := w.exists
    obtain ⟨i, e, rfl⟩ := lift_over _ _ a ha
    exact ⟨i, e, fun _ k => coord_ext (w.unique (by rw [← coord_comp_map, k]) ha)⟩
  obtain ⟨i, e⟩ := (lift (𝟙 _)).exists
  exact ⟨i, (lift _).unique (by rw [Category.assoc, e, Category.comp_id]) (Category.id_comp _), e⟩

end Tube

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids
