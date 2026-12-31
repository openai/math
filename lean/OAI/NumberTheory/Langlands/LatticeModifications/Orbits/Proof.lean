module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arithmetic
public import OAI.NumberTheory.Langlands.LatticeModifications.DM
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Gap
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Uniform
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Classify

/-! # Arithmetic estimates -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} [Fintype E]
    {σ : Equiv.Perm E} {M : Model n E} {D : ℤ}
    {k : Type} [Field k] [CharP k p] [IsAlgClosed k]

variable {H C : Gauge n E (Laurent p k)} {X : MatFamily n E (Laurent p k)}

local notation "B" => eval p k M

omit [Fintype E] in
lemma normal_iter (h : Normal σ C H M) (t : ℕ) (hb : H.Bounded D) :
    ∃ J : Gauge n E (Laurent p k),
      J.Bounded D ∧ iter σ C t * J = H * iter σ B t := by
  induction t with
  | zero => exact ⟨H,hb,by simp [iter]⟩
  | succ t ih =>
    obtain ⟨J,b,e⟩ := ih
    use F σ J
    refine ⟨(bounded_F ..).mpr b, ?_⟩
    unfold Normal at h
    rw [iter,mul_assoc,← map_mul,e,map_mul,← mul_assoc,h, mul_assoc,iter]

/-- Row entries of monomial iterates. -/
def rowIndex (σ : Equiv.Perm E) (M : Model n E) (t : ℕ) (e : E) (i : Fin n) :=
  (((total σ M).perm ^ t) (e,i)).2

local notation "W" => total σ M

lemma cost_add {I : Type} (P : Weighted I) (i : I) (r s : ℕ) :
    P.cost (r+s) i = P.cost r i + P.cost s ((P.perm^r) i) := by
  induction s with
  | zero => simp [Weighted.cost_zero]
  | succ s ih =>
    rw [← Nat.add_assoc, Weighted.cost_succ, Weighted.cost_succ P s,
      ih, add_assoc, Nat.add_comm r s,pow_add,Equiv.Perm.mul_apply]

omit [Fintype E] in
lemma iter_entry (t : ℕ) (e : E) (i j : Fin n) :
    matrix (iter σ B t) e i j = if rowIndex σ M t e i = j then
      Laurent.pz p k ((W).cost t (e,i)) else 0 := by
  induction t generalizing e i with
  | zero => simp [iter,rowIndex,Matrix.one_apply,Weighted.cost_zero]
  | succ t ih =>
    have r : rowIndex σ M (t+1) e i =
        rowIndex σ M t (σ.symm e) ((M e).perm i) := by
      unfold rowIndex; rw [pow_succ]; rfl
    have hc : (W).cost (t+1) (e,i) = (M e).weight i +
        (W).cost t (σ.symm e,(M e).perm i) := by
      rw [Nat.add_comm, cost_add, pow_one]
      simp [Weighted.cost]
    rw [iter,map_mul,matrix_F,Pi.mul_apply,eval_matrix,Weighted.matrix,
      Weighted.monomial_mul_apply,MatFamily.F_entry,ih,r,hc]
    split
    · rw [Laurent.pz_add]
      congr 1
      exact Laurent.hom_pz Laurent.frob.toRingHom _
    · simp

omit [Fintype E] in
lemma slopes_zero_of_bounded (h : ∀ t, (iter σ B t).Bounded D) : slopes σ M = 0 := by
  funext e i
  have ht t : -D ≤ (W).cost t (e,i) ∧ (W).cost t (e,i) ≤ D := by
    let j := rowIndex σ M t e i
    have hx := (h t).1 e i j
    rw [iter_entry, ite_eq_left rfl, ← Laurent.le_ord_iff, Laurent.ord_pz] at hx
    refine ⟨by exact_mod_cast hx, ?_⟩
    have he := congrArg (fun Y => Y e i i) (matrix_mul_matrix_inv (iter σ B t))
    simp [Matrix.mul_apply, iter_entry] at he
    have hv := (Laurent.pz_fil (p := p) ((W).cost t (e,i))).mul ((h t).2 e j i)
    rw [he, ← Laurent.le_ord_iff,Laurent.ord_one] at hv
    have hv : (W).cost t (e,i) + -D ≤ 0 := by exact_mod_cast hv
    omega
  let f := (W).period (e,i)
  have repeat_cost (t : ℕ) : (W).cost (f*t) (e,i) = t * (W).cost f (e,i) := by
    induction t with
    | zero => simp [Weighted.cost_zero]
    | succ t ih =>
      rw [Nat.mul_succ, Nat.add_comm, cost_add, show ((W).perm ^ f) (e,i) = (e,i)
        from Roots.period .., ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  obtain ⟨t,ht'⟩ := exists_nat_gt D
  have v := ht (f*t)
  rw [repeat_cost] at v
  have zero : (W).cost f (e,i) = 0 := by
    by_contra h0
    have : (t : ℤ) ≤ D := calc
      _ ≤ t * |(W).cost f (e,i)| :=
        le_mul_of_one_le_right (by positivity) (Int.add_one_le_of_lt (abs_pos.mpr h0))
      _ = |t * (W).cost f (e,i)| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
      _ ≤ D := abs_le.mpr v
    omega
  unfold slopes Weighted.slope
  rw [zero]
  simp

lemma Bound.basic_iter (h : Bound σ C D) :
    Basic σ C ↔ ∀ t, (iter σ C t).Bounded (2*D) := by
  obtain ⟨H,M,h,hb,_,hm⟩ := h
  rw [h.hasSlopes.basic_iff]
  constructor
  · intro h0 t
    obtain ⟨J,b,e⟩ := normal_iter h t hb
    rw [hm h0, eval_one] at e
    have hi (s : ℕ) : iter σ (1 : Gauge n E (Laurent p k)) s = 1 := by
      induction s with
      | zero => rfl
      | succ _ ih => simp [iter,ih]
    rw [hi,mul_one] at e
    rw [eq_mul_inv_of_mul_eq e, two_mul]
    exact hb.mul b.inv
  · intro hb'
    refine slopes_zero_of_bounded (p := p) (k := k) (D := D + (2*D+D)) fun t => ?_
    obtain ⟨J,b,e⟩ := normal_iter h t hb
    rw [← inv_mul_eq_iff_eq_mul] at e
    rw [← e]
    exact hb.inv.mul ((hb' t).mul b)

omit [Fintype E] in
lemma transport_L (h : Normal σ C H M) (Y : MatFamily n E (Laurent p k)) :
    L σ C (ad H Y) = ad H (L σ B Y) := by
  have h' : (B) * F σ H⁻¹ = H⁻¹ * C := by
    rw [map_inv,mul_inv_eq_iff_eq_mul,mul_assoc]
    rw [show C * _ = _ from h, inv_mul_cancel_left]
  have g : T σ C B (matrix H) = matrix H := by
    rw [T_matrix, show C * _ = _ from h, mul_inv_cancel_right]
  have g' : T σ B C (matrix H⁻¹) = matrix H⁻¹ := by
    rw [T_matrix, h', mul_inv_cancel_right]
  change ad H Y - _ = ad H (Y - T σ B B Y)
  rw [map_sub]
  congr 1
  exact (T_mul σ C B C _ _).symm.trans
    (by rw [← T_mul σ C B B,g,g']; rfl)

omit [Fintype E] in
lemma transport_L_symm (h : Normal σ C H M) (Y : MatFamily n E (Laurent p k)) :
    (ad H).symm (L σ C Y) = L σ B ((ad H).symm Y) := by
  apply (ad H).injective
  rw [← transport_L h]
  simp

omit [Fintype E] in
lemma fil_ad (hb : H.Bounded D) {z : ℤ} (hx : X.Fil z) :
    (ad H X).Fil (z-2*D) :=
  ((hb.1.mul hx).mul hb.2).weaken (by omega)

omit [Fintype E] in
lemma fil_symm (hb : H.Bounded D) {z : ℤ} (hx : X.Fil z) :
    ((ad H).symm X).Fil (z-2*D) :=
  ((hb.2.mul hx).mul hb.1).weaken (by omega)

variable (P : Plan σ M D)

omit [Fintype E] in
lemma lang_one (Y : MatFamily n E (Laurent p k)) :
    Plan.lang σ M 1 (entries Y) = entries (L σ B Y) := by
  rw [Plan.lang_entries, one_mul]; rfl

lemma image (h : Normal σ C H M) (z : ℤ) :
    L σ C '' {X | Region H P.d z X} = {X | Region H P.t z X} := by
  have g := P.graded (p := p) (k := k) (U := 1) (by simp)
  ext Y
  constructor
  · rintro ⟨X,hx,rfl⟩
    change Depth P.t z (entries ((ad H).symm _))
    rw [transport_L_symm h, ← lang_one]
    exact g.map hx
  · intro hy
    obtain ⟨x,hx,e⟩ := g.solve (show Depth P.t z (entries ((ad H).symm Y)) from hy)
    obtain ⟨X,rfl⟩ := entries.surjective x
    rw [lang_one, entries.injective.eq_iff] at e
    refine ⟨ad H X, ?_, by rw [transport_L h,e]; simp⟩
    change Depth P.d z (entries ((ad H).symm _))
    simpa

include P in
lemma cover (h : Normal σ C H M) (hb : H.Bounded D) (z m : ℤ) :
    ∃ S : Set (MatFamily n E (Laurent p k)), S.Finite ∧
      ∀ X : MatFamily n E (Laurent p k), X.Fil z → (L σ C X).Fil (m + 6*D) →
        ∃ Y ∈ S, (X-Y).Fil m := by
  have g := P.graded (p := p) (k := k) (U := 1) (by simp)
  obtain ⟨S,hs,f⟩ := g.cover (z-3*D) (m+3*D)
  refine ⟨_,hs.image (fun y => ad H (entries.symm y)), fun X hx he => ?_⟩
  obtain ⟨y,hy,e⟩ := f _ (P.depth_d (fil_symm hb hx) (by omega)) (by
    rw [lang_one, ← transport_L_symm h]
    exact P.t_of_d (P.depth_d (fil_symm hb he) (by omega)))
  obtain ⟨Y,rfl⟩ := entries.surjective y
  rw [← map_sub] at e
  have ht := fil_ad hb (P.fil_of_t (P.t_of_d e))
  rw [map_sub, AddEquiv.apply_symm_apply] at ht
  exact ⟨_, ⟨_,hy,congrArg (ad H) (entries.symm_apply_apply Y)⟩, ht.weaken (by omega)⟩

lemma length :
    ∑ a, ((P.d a : ℚ) - P.t a) = gap (slopes σ M) := by
  rw [show P.t = _ from rfl, P.good.length]
  simp only [Fintype.sum_prod_type, hom_slope, neg_sub]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma estimates (b : Bound σ C D) : Estimates σ C D := by
  have iter := b.basic_iter
  obtain ⟨H,M,h,hb,⟨P⟩,hm⟩ := b
  refine ⟨?_,?_,iter,cover P h hb,?_⟩
  · intro q A ha hq
    obtain ⟨K,g,_⟩ := P.perturb h hb ha (by omega)
    exact ⟨K,M,g, hq.unique h.hasSlopes⟩
  · intro h0
    have := hm (h.hasSlopes.basic_iff.mp h0)
    unfold Normal at h
    rw [this, eval_one,mul_one] at h
    exact ⟨H,h,hb⟩
  · intro q hq
    exact ⟨H,P.d,P.t,hb,fun a => ⟨P.lower a,P.t_le a,P.upper a⟩,
      (length P).trans (gap_congr (h.hasSlopes.unique hq)),image P h⟩

variable (p n σ) [DM] in
public theorem arithmetic : Arithmetic p n σ where
  classification C := {
    exists_slopes := exists_slopes σ C
    unique := HasSlopes.unique
    transport := HasSlopes.transport
    exists_circuit := exists_circuit σ C
    circuit := fun h g => h.circuit g
    balanced := HasSlopes.balanced_iff
    le_gap := HasSlopes.le_gap }
  estimates N :=
    let ⟨D,h⟩ := uniform p n σ N
    ⟨D,fun k _ _ _ C hb => estimates (h k C hb)⟩
  sharp k _ _ _ := sharp p k σ

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
