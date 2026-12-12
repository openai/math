module

public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.StatePolytope
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Jacobson.Ring
import OAI.LinearAlgebra.GeneralLinear.Basic

/-!
# Optimal weight

We optimize over all bases, geometrically. There are only finitely many
possible supports; we already know how to optimize in fixed coordinates.
As at a fixed support, the optimizer is essentially unique (Kempf):
using a common basis adapted to both flags, furnished by Bruhat decomposition,
we return to fixed coordinates. In particular we can descend the optimizer
to the ground field by a trace argument.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open Function (support)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K L : Type} [Field K] [Field L]

@[expose] public def Bound (x : Tup n → K) (r : ℚ) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L) (g : GLs n L) (w : Weight n),
    Feasible (support (act (f ∘ x) g)) w → score w ≤ r

/-- A weight maximizing `score` among all feasible weights in all bases.
The tensor `x` is written in a maximizing basis. -/
public structure Optimal (x : Tup n → K) (w : Weight n) : Prop where
  ne : x ≠ 0
  feasible : Feasible (support x) w
  bound : Bound x (score w)

variable {x : Tup n → K} {w : Weight n}

lemma Bound.comp {r : ℚ} (h : Bound x r) (f : K →+* L) :
    Bound (f ∘ x) r :=
  fun _ _ f' => h _ (f'.comp f)

lemma Bound.after_act {r : ℚ} (h : Bound x r) (g : GLs n K) :
    Bound (act x g) r := by
  intro L _ f g' w hw
  rw [comp_act, ← act_mul] at hw
  exact h _ _ _ _ hw

omit [Fintype ι] [DecidableEq ι] in
lemma comp_ne (hx : x ≠ 0) (f : K →+* L) : f ∘ x ≠ 0 :=
  fun h => hx (funext fun j => (map_eq_zero f).mp (congrFun h j))

namespace Optimal

public lemma comp (h : Optimal x w) (f : K →+* L) :
    Optimal (f ∘ x) w :=
  ⟨comp_ne h.ne f, h.feasible.comp f, h.bound.comp f⟩

public lemma act_Par (h : Optimal x w) {g : GLs n K} (hg : g ∈ Par K w) :
    Optimal (act x g) w :=
  ⟨act_ne h.ne _, h.feasible.act_Par hg, h.bound.after_act _⟩

public lemma centered (h : Optimal x w) : Centered (support x) w := by
  apply h.feasible.centered (Function.support_nonempty_iff.mpr h.ne)
  intro v hv
  apply h.bound _ (RingHom.id K) 1
  rw [act_one]
  exact hv

lemma permute (h : Optimal x w) (p : Perms n) :
    Optimal (act x (permG K p)) (w ∘ permCell p) :=
  ⟨act_ne h.ne _, h.feasible.permute p,
    by rw [score_perm]; exact h.bound.after_act _⟩

end Optimal

omit [Fintype ι] [DecidableEq ι] in
lemma flag_decomp (hw : Increasing w) (g : GLs n K) :
    ∃ a : GLs n K, (∀ i, a i ∈ Gn.N _ K) ∧
      ∃ p, ∃ b ∈ Par K w, g = a * permG K p * b := by
  choose a ha p b hb e using fun i => flag_normal_form (hw i) (g i)
  exact ⟨a, ha, p, b, hb, funext e⟩

lemma undo_Par {g b : GLs n K} (hb : b ∈ Par K w)
    (h : Feasible (support (act x (g * b))) w) :
    Feasible (support (act x g)) w := by
  have := h.act_Par ((Par K w).inv_mem hb)
  rwa [← act_mul, mul_inv_cancel_right] at this

/-- Uniqueness of optimal flag (in the form needed here). -/
public lemma Optimal.unique (h : Optimal x w) (hw : Increasing w) {g : GLs n K}
    (h' : Feasible (support (act x g)) w) : g ∈ Par K w := by
  obtain ⟨a, ha, p, b, hb, rfl⟩ := flag_decomp hw g
  have hpa : a ∈ Par K w := fun i => N_le_par (hw i) (ha i)
  have hop := (h.act_Par hpa).permute p
  rw [← act_mul] at hop
  have he := (undo_Par hb h').eq_centered hop.centered (score_perm w p).le
  refine (Par K w).mul_mem ((Par K w).mul_mem hpa ?_) hb
  refine fun i => mem_par.mpr fun j k hjk => ?_
  rw [permG_apply, Gn.perm_apply, ite_eq_right]
  rintro rfl
  exact hjk.ne (congrFun he ⟨i, k⟩)

lemma optimal_sum {I : Type} [Fintype I] [Nonempty I]
    (hw : Increasing w) (a : I → GLs n K)
    (ha : ∀ j, Optimal (act x (a j)) w) {g : GLs n K}
    (he : ∀ i, (g i).val = ∑ j, (a j i).val) :
    Optimal (act x g) w := by
  inhabit I
  have rel (j : I) : (a default)⁻¹ * a j ∈ Par K w := by
    apply (ha default).unique hw
    rw [← act_mul, mul_inv_cancel_left]
    exact (ha j).feasible
  rw [← mul_inv_cancel_left (a default) g, act_mul]
  apply (ha default).act_Par
  refine fun i => mem_par.mpr fun k l hkl => ?_
  rw [Pi.mul_apply, Units.val_mul, he, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => mem_par.mp (rel j i) hkl

/-! ## Finite-extension witness -/

lemma comp_act_alg {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (g : GLs n R) :
    f.toRingHom ∘ act (algebraMap K R ∘ x) g =
    act (algebraMap K S ∘ x) (mapG f.toRingHom g) := by
  have : f.toRingHom ∘ (algebraMap K R ∘ x) = algebraMap K S ∘ x :=
    funext fun _ => f.commutes _
  rw [comp_act, this]

omit [DecidableEq ι] in
lemma finite_model [Algebra K L] (g : GLs n L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∃ a : GLs n A, mapG A.val.toRingHom a = g := by
  let entries (g : GLs n L) (t : Σ i, Fin (n i) × Fin (n i)) := g t.1 t.2.1 t.2.2
  let A := Algebra.adjoin K (Set.range (entries g) ∪ Set.range (entries g⁻¹))
  refine ⟨A, A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩), ?_⟩
  choose a ha using fun i =>
    (mem_range_gn_map A.val.toRingHom Subtype.val_injective (g i)).mpr
      ⟨fun j k => ⟨⟨_, Algebra.subset_adjoin (.inl ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩,
       fun j k => ⟨⟨_, Algebra.subset_adjoin (.inr ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩⟩
  exact ⟨a, funext ha⟩

lemma finite_witness (f : K →+* L) (g : GLs n L)
    (h : Feasible (support (act (f ∘ x) g)) w) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let := f.toAlgebra
  obtain ⟨A, hA, a, rfl⟩ := finite_model (K := K) g
  have ha : Feasible (support (act (algebraMap K A ∘ x) a)) w := by
    apply Feasible.of_comp A.val.toRingHom Subtype.val_injective
    rw [comp_act_alg]
    exact h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ K M
  refine ⟨A ⧸ M, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K _, mapG q.toRingHom a, ?_⟩
  rw [← comp_act_alg]
  exact ha.comp _

lemma exists_bound_witness (hx : x ≠ 0) :
    ∃ w : Weight n, Increasing w ∧ Bound x (score w) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let S : Set (Set (Tup n)) :=
    {s | ∃ (L : Type) (_ : Field L) (f : K →+* L) (g : GLs n L), support (act (f ∘ x) g) = s}
  obtain ⟨_, ⟨L, _, f, g, rfl⟩, w, hw, hmax⟩ := exists_max_feasible S
    ⟨_, K, inferInstance, RingHom.id K, 1, rfl⟩ (by
      rintro _ ⟨L, _, f, g, rfl⟩
      exact Function.support_nonempty_iff.mpr (act_ne (comp_ne hx f) g))
  let p : Perms n := fun i => Tuple.sort (slot w i)
  have hop := hw.permute p
  rw [← act_mul] at hop
  refine ⟨w ∘ permCell p, fun i => Tuple.monotone_sort (slot w i), ?_,
    finite_witness f _ hop⟩
  rw [score_perm]
  exact fun L' _ f' g' => hmax _ ⟨L', _, f', g', rfl⟩

/-! ## Descent -/

variable [CharZero K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]

/-- Taking trace of an echelon representative leaves it invertible. -/
lemma descent_sum (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    {m : ℕ} {a : Gn m E} (ha : a ∈ Gn.N m E) (p : Equiv.Perm (Fin m)) :
    ∃ g : Gn m K, (Gn.map (algebraMap K L) g).val =
      ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom (a * Gn.perm E p)).val := by
  let B := a.val.map (Algebra.trace K E)
  rw [Gn.mem_N] at ha
  have ht : B.BlockTriangular id := by
    intro i j (h : j < i)
    simp [B, ha h.le, Matrix.one_apply_ne h.ne']
  have hu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular ht, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    rw [show B i i = Algebra.trace K E (a i i) from rfl, ha le_rfl, Matrix.one_apply_eq,
      ← map_one (algebraMap K E), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let b := hu.unit
  have e : (Gn.map (algebraMap K L) b).val = ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom a).val := by
    ext i j
    rw [Matrix.sum_apply]
    exact trace_eq_sum_embeddings L (x := a i j)
  exact ⟨b * Gn.perm K p, by simp only [map_mul, Gn.map_perm, Units.val_mul, e, Matrix.sum_mul]⟩

lemma descent_optimal (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (hx : x ≠ 0) (hw : Increasing w) (hb : Bound x (score w))
    (g : GLs n E)
    (h : Feasible (support (act (algebraMap K E ∘ x) g)) w) :
    ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨a, ha, p, b, hbp, rfl⟩ := flag_decomp hw g
  let c := a * permG E p
  have hc : Optimal (act (algebraMap K E ∘ x) c) w :=
    ⟨act_ne (comp_ne hx _) _, undo_Par hbp h, (hb.comp _).after_act _⟩
  have conjugate (σ : E →ₐ[K] L) :
      Optimal (act (algebraMap K L ∘ x) (mapG σ.toRingHom c)) w := by
    rw [← comp_act_alg]
    exact hc.comp _
  choose g hg using fun i => descent_sum (K := K) L (ha i) (p i)
  refine ⟨g, act_ne hx _, ?_, hb.after_act _⟩
  apply Feasible.of_comp (algebraMap K L) (algebraMap K L).injective
  rw [comp_act]
  have : Nonempty (E →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  exact (optimal_sum hw _ conjugate hg).feasible

public theorem exists_optimal (hx : x ≠ 0) :
    ∃ w, Increasing w ∧ ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨w, hw, hb, E, _, _, _, g, hg⟩ := exists_bound_witness hx
  exact ⟨w, hw, descent_optimal (AlgebraicClosure K) hx hw hb g hg⟩

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
