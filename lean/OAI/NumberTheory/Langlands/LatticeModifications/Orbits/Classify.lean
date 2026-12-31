module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlopeCalc
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Slopes
public import OAI.NumberTheory.Langlands.LatticeModifications.DM
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.Witt.Laurent.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Extending circuit normalizations -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]
variable {σ : Equiv.Perm E} (r : Roots σ) (P : Model n E)

/-- Use a circuit model at each root and identities on the other links. -/
@[expose] def extend : Model n E :=
  fun e => if r.pos e = 0 then P (r.root e) else 1

variable [Finite E]

private abbrev rate : Slopes n E :=
  fun e i => (P e).slope i / (period σ e : ℚ)

lemma extend_slopes (e : E) (i : Fin n) :
    slopes σ (extend r P) e i = (P (r.root e)).slope i / period σ (r.root e) := by
  let v := rate (σ := σ) P
  let a (x : E × Fin n) := v (r.root x.1) x.2
  let q (x : E × Fin n) :=
    (P (r.root x.1)).potential x.2 - r.pos x.1 * a x
  let M := total σ (extend r P)
  suffices h : ∀ x, a (M.perm x) = a x ∧
      (M.weight x : ℚ) = a x + q x - q (M.perm x) by
    exact congrFun (M.slope_eq a q (fun x => (h x).1) fun x => (h x).2) (e,i)
  rintro ⟨d,j⟩
  obtain ⟨d,rfl⟩ := σ.surjective d
  simp only [q, a, M, total_perm, total_weight, Equiv.symm_apply_apply,
    extend, r.root_step]
  rcases r.step d with h | ⟨h,g,_⟩
  · simp [h]
    ring
  · change _ = period σ _ at g
    have h₁ : v (r.root d) ((P (r.root d)).perm j) = v (r.root d) j := by
      simp [v,rate]
    have h₂ : (P (r.root d)).slope j = (r.pos d + 1 : ℚ)*v (r.root d) j := by
      rw [← Nat.cast_add_one, g]
      exact (mul_div_cancel₀ _ (by exact_mod_cast (Roots.period_pos σ _).ne')).symm
    simp only [h, ↓reduceIte, h₁, true_and]
    rw [(P _).weight_eq, h₂]
    push_cast; ring

lemma extend_eq_one (h : ∀ e, (P e).Reduced)
    (hb : slopes σ (extend r P) = 0) :
    extend r P = 1 := by
  funext e
  have hr : (P (r.root e)).slope = 0 := by
    funext i
    have hv := extend_slopes r P e i
    rw [hb, Pi.zero_apply, Pi.zero_apply] at hv
    exact (div_eq_zero_iff.mp hv.symm).resolve_right
      (by exact_mod_cast (Roots.period_pos σ _).ne')
  simp [extend, (h _).eq_one hr]

omit [Finite E]
variable [ZeroCast R p] [PerfectRing R p]
    (C H : Gauge n E (Laurent p R))

lemma normal_extend (h : ∀ e, Circuit σ C e (H e) (P e)) :
    ∃ H', Normal σ C H' (extend r P) := by
  let H' : Gauge n E (Laurent p R) := fun e =>
    walk σ C (r.root e) (r.pos e) (H (r.root e))
  refine ⟨H', ?_⟩
  unfold Normal
  funext e
  obtain ⟨e,rfl⟩ := σ.surjective e
  rw [Pi.mul_apply, F_apply, Equiv.symm_apply_apply, Pi.mul_apply]
  have he : C (σ e) * frob (H' e) =
      walk σ C (r.root e) (r.pos e + 1) (H (r.root e)) := by
    rw [walk, r.pow_next]
  rw [he]
  dsimp only [eval, extend, H']
  rw [r.root_step]
  rcases r.step e with g | ⟨g,k,_⟩
  · rw [g, ite_eq_right (Nat.succ_ne_zero _)]
    exact (mul_one _).symm.trans
      (congrArg (Mul.mul _) (Units.ext (Weighted.one_monomial _).symm))
  · rw [g, k, ite_eq_left rfl]
    exact h _

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

end
end

/-! # Matrix Hom of isocrystals -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

variable (σ : Equiv.Perm E) (M N : Model n E)

lemma hom_slope [Finite E] (e : E) (i j : Fin n) :
    (hom σ M N).slope (e,i,j) = slopes σ M e i - slopes σ N e j := by
  let f (a : Entries n E) := (total σ M).slope (a.1,a.2.1) - (total σ N).slope (a.1,a.2.2)
  let q (a : Entries n E) := (total σ M).potential (a.1,a.2.1) -
    (total σ N).potential (a.1,a.2.2)
  refine congrFun ((hom σ M N).slope_eq f q ?_ ?_) _
  · rintro ⟨d,i,j⟩
    exact congrArg₂ (· - ·) ((total σ M).slope_perm (d,i)) ((total σ N).slope_perm (d,j))
  · rintro ⟨d,i,j⟩
    change (↑((total σ M).weight (d,i) - (total σ N).weight (d,j)) : ℚ) = _
    rw [Int.cast_sub, Weighted.weight_eq, Weighted.weight_eq]
    simp only [total_perm, f, q, hom, Equiv.coe_fn_mk]
    ring

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

end
end

/-! # Uniqueness of slopes -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

private lemma matching {I : Type} [Fintype I] [DecidableEq I] [Nontrivial R]
    (x : (Matrix I I R)ˣ) : ∃ π : Equiv.Perm I, ∀ i, x.val (π i) i ≠ 0 := by
  by_contra! h
  apply (x.isUnit.map (Matrix.detMonoidHom : Matrix I I R →* R)).ne_zero
  change x.val.det = 0
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨i,hi⟩ := h π
  rw [Finset.prod_eq_zero (f := fun j => x.val (π j) j) (Finset.mem_univ i) hi, smul_zero]

variable [ZeroCast R p] [PerfectRing R p] [Finite E] {σ : Equiv.Perm E}

private lemma fixed_slope {I : Type} [Finite I] (M : Weighted I)
    (x : I → Laurent p R)
    (h : ∀ i, x i = Laurent.pz p R (M.weight i) * Laurent.frob (x (M.perm i)))
    {i : I} (hi : x i ≠ 0) : M.slope i = 0 := by
  classical
  have ex i : ∃ z : ℤ, x i ≠ 0 → (x i).ord = ↑z := by
    by_cases hi : x i ≠ 0
    · obtain ⟨z,h⟩ := Laurent.exists_ord_eq hi
      exact ⟨z, fun _ => h⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose q hq using ex
  have step i (hi : x i ≠ 0) : x (M.perm i) ≠ 0 := by
    intro he
    exact hi (by rw [h, he, map_zero, mul_zero])
  refine M.slope_on (fun i => q i) _ 0 step (fun i hi => ?_) hi
  have e := congrArg Laurent.ord (h i)
  rw [Laurent.ord_pz_mul, Laurent.ord_frob, hq i hi, hq _ (step i hi), ← WithTop.coe_add] at e
  rw [zero_add, eq_sub_iff_add_eq]
  exact_mod_cast WithTop.coe_eq_coe.mp e.symm

lemma intertwined {M N : Model n E} (X : MatFamily n E (Laurent p R))
    (h : T σ (eval p R M) (eval p R N) X = X)
    {e : E} {i j : Fin n} (hx : X e i j ≠ 0) :
    slopes σ M e i = slopes σ N e j := by
  rw [← sub_eq_zero, ← hom_slope]
  exact fixed_slope _ (entries X)
    (fun a => (congrArg (fun Y => entries Y a) h.symm).trans (T_eval ..)) hx

variable [Nontrivial R] {C H K : Gauge n E (Laurent p R)}

lemma Normal.unique {M N : Model n E} (hM : Normal σ C H M)
    (hN : Normal σ C K N) (e : E) : Match (slopes σ M e) (slopes σ N e) := by
  have h : T σ (eval p R N) (eval p R M) (Gauge.matrix (K⁻¹ * H)) =
      Gauge.matrix (K⁻¹ * H) := by
    rw [T_matrix]
    apply congrArg Gauge.matrix
    unfold Normal at hN hM
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, ← mul_right_inj (a := K)]
    simp only [← mul_assoc, ← hN, mul_inv_cancel_right, mul_inv_cancel, one_mul, hM]
  obtain ⟨π,hπ⟩ := matching ((K⁻¹ * H) e)
  exact ⟨π, fun i => (intertwined (e := e) _ h (hπ i)).symm⟩

lemma HasSlopes.unique {q r : Slopes n E} (h : HasSlopes σ C q)
    (g : HasSlopes σ C r) (e : E) : Match (q e) (r e) := by
  obtain ⟨_,_,h,h'⟩ := h
  obtain ⟨_,_,g,g'⟩ := g
  exact (h' e).trans ((h.unique g e).trans (g' e).symm)

lemma HasSlopes.basic_iff {q : Slopes n E} (h : HasSlopes σ C q) :
    Basic σ C ↔ q = 0 :=
  ⟨fun hb => funext fun e => Match.right_zero.mp (h.unique hb e), by rintro rfl; exact h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

end
end

/-! # Existence of normalizations; slope conventions -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

variable (σ : Equiv.Perm E)

section
variable [ZeroCast R p] [PerfectRing R p] (C : Gauge n E (Laurent p R))

lemma walk_val (e : E) (m : ℕ) (H : OneGL p R n) :
    (walk σ C e m H).val =
      (walk σ C e m 1).val * (Laurent.frob ^ m).toRingHom.mapMatrix H.val := by
  induction m with
  | zero => rw [walk, walk, Units.val_one, one_mul, pow_zero]; rfl
  | succ m ih =>
    rw [walk, walk, Units.val_mul, Units.val_mul, mul_assoc, pow_succ']
    congr 1
    change Laurent.frob.toRingHom.mapMatrix _ = _
    rw [ih, map_mul]
    rw [pow_succ']
    rfl

end

variable [Finite E] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    (C : Gauge n E (Laurent p k)) [DM]

lemma exists_circuit (e : E) :
    ∃ H P, Circuit σ C e H P ∧ P.Reduced := by
  obtain ⟨H,P,hP,h⟩ := DM.normalize p k n (period σ e) (Roots.period_pos ..)
    (walk σ C e (period σ e) 1)
  exact ⟨H, P, Units.ext ((walk_val ..).trans h), hP⟩

lemma exists_normal :
    ∃ H M, Normal σ C H M ∧ (slopes σ M = 0 → M = 1) := by
  choose K P h hp using exists_circuit σ C
  obtain ⟨r⟩ : Nonempty (Roots σ) := inferInstance
  obtain ⟨H,hH⟩ := normal_extend r P C K h
  exact ⟨_, _, hH, extend_eq_one r P hp⟩

lemma exists_slopes : ∃ q, HasSlopes σ C q := by
  obtain ⟨_,_,h,_⟩ := exists_normal σ C
  exact ⟨_, h.hasSlopes⟩

variable {σ C}

/-- Our slopes times `f` agree with the slopes read off in *any*
circuit normalization (in particular the reduced one). -/
lemma HasSlopes.circuit {q : Slopes n E} (hq : HasSlopes σ C q)
    {e : E} {H : OneGL p k n} {P : Weighted (Fin n)} (h : Circuit σ C e H P) :
    Match (fun i => period σ e * q e i) P.slope := by
  have ex d : ∃ K R, Circuit σ C d K R ∧ (d = e → R = P) := by
    by_cases hd : d = e
    · cases hd; exact ⟨_,_,h, fun _ => rfl⟩
    · obtain ⟨_,_,h,_⟩ := exists_circuit σ C d
      exact ⟨_,_,h, fun g => (hd g).elim⟩
  choose K R hK hR using ex
  obtain ⟨r,hr⟩ := Roots.exists_root σ e
  obtain ⟨_,hn⟩ := normal_extend r R C K hK
  obtain ⟨π,hπ⟩ := hq.unique hn.hasSlopes e
  refine ⟨π, fun i => ?_⟩
  dsimp only
  rw [hπ, extend_slopes, hr, hR e rfl]
  exact mul_div_cancel₀ _ (by exact_mod_cast (Roots.period_pos σ e).ne')

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

end
end
