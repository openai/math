module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab
public import Mathlib.Algebra.MvPolynomial.Degrees
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.Euler.Mesh
import OAI.NumberTheory.Langlands.Euler.Grid
import OAI.NumberTheory.Langlands.Euler.Limit
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomiality from differences on an upper set

Here `P` is an upper set of rational points for a set of directions (`L.Pos`) forming
a nonempty open cone. We prove two facts for the Currency argument:

* `poly`: if order d+1 forward differences vanish along lines in these directions,
  the function agrees on P with a polynomial of total degree ≤ d.
* `samples` and `samples_dense`: existence of finite determining samples for such
  polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
open Lab MvPolynomial Euler
open scoped Topology

namespace Interpolation

-- Forward differences give polynomial restrictions to rays.

lemma repeatCount (n k : ℕ) (r : ℝ) :
    (∑ᶠ _ : {s : Fin n → Bool // (∑ i, if s i then 1 else 0) = k}, r) =
    n.choose k * r := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun s => {i | s i}
      invFun := fun t i => decide (i ∈ t)
      left_inv := fun s => by funext i; simp
      right_inv := fun t => by ext; simp }
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_congr (e.subtypeEquiv (p := fun s => (∑ i, if s i then 1 else 0) = k)
      (q := fun t => t.card = k)
      (fun s => by rw [← Finset.card_filter]; rfl)), Fintype.card_finset_len, Fintype.card_fin]

variable {ι : Type} {L : Lab ι} {P : Set (ι → ℚ)} {d : ℕ} {ζ : (ι → ℚ) → ℝ}

def Ray (d : ℕ) (P : Set (ι → ℚ)) (ζ : (ι → ℚ) → ℝ) (x v : ι → ℚ) :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℚ, 0 ≤ t →
    x + t • v ∈ P ∧ ζ (x + t • v) = p.eval (t : ℝ)

lemma qr_smul (t : ℚ) (v : ι → ℚ) :
    qr (t • v) = (t : ℝ) • qr v := by ext; simp

lemma rays
    (upper : ∀ x ∈ P, ∀ v, L.Pos (qr v) → x + v ∈ P)
    (recurs : ∀ x ∈ P, ∀ v, L.Pos (qr v) →
      (∑ k ∈ Finset.range (d+2), (-1 : ℝ)^k *
        ∑ᶠ _ : {s : Fin (d+1) → Bool // (∑ j, if s j then 1 else 0) = k},
          ζ (x + (k : ℚ) • v)) = 0) :
    ∀ x ∈ P, ∀ v, L.Pos (qr v) → Ray d P ζ x v := by
  intro x hx v hv
  have pos (t : ℚ) (ht : 0 < t) : L.Pos (qr (t • v)) := by
    rw [qr_smul]; exact hv.smul (by exact_mod_cast ht)
  have mem (t : ℚ) (ht : 0 ≤ t) : x + t • v ∈ P := by
    rcases ht.eq_or_lt with rfl|ht
    · simpa using hx
    · exact upper x hx _ (pos t ht)
  suffices ∀ t : ℚ, 0 < t → Mesh d (fun t => ζ (x + t • v)) (Set.Ici 0) t by
    obtain ⟨p, hd, h⟩ := mesh_rat_interval Set.ordConnected_Ici this
    exact ⟨p, hd, fun t ht => ⟨mem t ht, h t ht⟩⟩
  intro t ht a ha _
  rw [fwdDiff_iter_eq_sum_shift]
  apply mul_left_cancel₀ (show (-1 : ℝ)^(d+1) ≠ 0 by simp)
  rw [mul_zero, ← recurs _ (mem a ha) _ (pos t ht), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [zsmul_eq_mul]
  push_cast
  rw [repeatCount, add_smul, nsmul_eq_mul, mul_smul, ← add_assoc,
    ← mul_assoc, ← mul_assoc, ← pow_add]
  have hk' := Finset.mem_range.mp hk
  rw [show d+1+(d+1-k) = 2*(d+1-k)+k by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, one_mul, mul_assoc]

-- If the directions include coordinate vectors and P contains the origin, we
-- interpolate separately on the nonnegative orthant, then extend to P by rays.

lemma along_ray {p q : Polynomial ℝ} (a : ℚ)
    (h : ∀ t : ℚ, a ≤ t → p.eval (t : ℝ) = q.eval (t : ℝ)) : p = q :=
  p.eq_of_infinite_eval_eq q <|
    ((Set.Ici_infinite a).image Rat.cast_injective.injOn).mono <|
      Set.image_subset_iff.mpr h

lemma extend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Set (ι → ℚ)) (f g : (ι → ℚ) → ℝ)
    (ray : ∀ x ∈ D, ∀ i, ∃ p q : Polynomial ℝ, ∀ t : ℚ, 0 ≤ t →
      let y := x + Pi.single i t
      y ∈ D ∧ f y = p.eval (t : ℝ) ∧ g y = q.eval (t : ℝ))
    (agree : ∀ x, 0 ≤ x → f x = g x) :
    ∀ x ∈ D, f x = g x := by
  suffices ∀ (s : Finset ι) x, x ∈ D → (∀ i ∉ s, 0 ≤ x i) → f x = g x from
    fun x h => this Finset.univ x h (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x _ h => agree x fun i => h i (by simp)
  | insert i s _ ih =>
    intro x hx h
    obtain ⟨p, q, e⟩ := ray x hx i
    suffices p = q by
      subst q
      simpa using ((e 0 le_rfl).2.1.trans (e 0 le_rfl).2.2.symm)
    apply along_ray (max 0 (-x i))
    intro t ht
    obtain ⟨hy, hf, hg⟩ := e t (le_trans (le_max_left ..) ht)
    rw [← hf, ← hg]
    apply ih _ hy
    intro j hj
    by_cases ji : j = i
    · simpa [ji] using neg_le_iff_add_nonneg'.mp ((le_max_right ..).trans ht)
    · simpa [Pi.single_apply, ji] using h j (by simp [ji, hj])

lemma in_orthant {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Set (ι → ℚ)}
    (start : 0 ∈ D)
    (step : ∀ x ∈ D, ∀ i (t : ℚ), 0 ≤ t → x + Pi.single i t ∈ D)
    (x : ι → ℚ) (hx : 0 ≤ x) : x ∈ D := by
  have h (s : Finset ι) : ∑ i ∈ s, Pi.single i (x i) ∈ D := by
    induction s using Finset.induction_on with
    | empty => simpa using start
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      exact step _ ih i (x i) (hx i)
  convert h Finset.univ using 1
  ext i
  simp [Pi.single_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma coordinates [Fintype ι] [DecidableEq ι] (start : 0 ∈ P)
    (ray : ∀ x ∈ P, ∀ i, ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℚ, 0 ≤ t →
      x + Pi.single i t ∈ P ∧ ζ (x + Pi.single i t) = p.eval (t : ℝ)) :
    ∃ p : MvPolynomial ι ℝ, ∀ x ∈ P, ζ x = eval (qr x) p := by
  let A := {t : ℚ // 0 ≤ t}
  let proj (x : ι → A) (i : ι) : ℚ := x i
  let c (_ : ι) (t : A) : ℝ := (t : ℚ)
  have mem (x : ι → A) : proj x ∈ P :=
    in_orthant start
      (fun y hy i t ht => by obtain ⟨_, _, h⟩ := ray y hy i; exact (h t ht).1)
      _ (fun i => (x i).2)
  have sep : Separate (fun _ => d) c (ζ ∘ proj) := by
    intro i x
    obtain ⟨p, hd, h⟩ := ray _ (mem (Function.update x i ⟨0, le_rfl⟩)) i
    refine ⟨p, hd, fun t => ?_⟩
    rw [Function.comp_apply,
      show proj (Function.update x i t) =
        proj (Function.update x i ⟨0, le_rfl⟩) + Pi.single i (t : ℚ) by
        ext j
        by_cases e : j = i <;> simp [e, proj]
        rfl]
    exact (h t t.2).2

  let grid (_ : ι) (j : Fin (d+1)) : A := ⟨(j.val : ℚ), by positivity⟩
  have inj (i : ι) : Function.Injective (c i ∘ grid i) := by
    intro j k h
    exact Fin.ext (Nat.cast_injective (Rat.cast_injective (α := ℝ) h))
  let p := interp (fun _ => d) (fun i => c i ∘ grid i)
    (fun j => (ζ ∘ proj) (fun i => grid i (j i)))
  refine ⟨p, extend P ζ (fun x => eval (qr x) p) ?_ ?_⟩
  · intro x hx i
    obtain ⟨q, _, h⟩ := ray x hx i
    refine ⟨q, line (qr x) (Pi.single i 1) p, fun t ht => ⟨(h t ht).1, (h t ht).2, ?_⟩⟩
    rw [eval_line, map_add, show qr (Pi.single i t) = (t : ℝ) • Pi.single i 1 by
      ext j; by_cases e : j = i <;> simp [e]]
  · intro x hx
    exact (sep.eval_interp grid inj (fun i => ⟨x i, hx i⟩)).symm

section
variable {ι : Type*} [Fintype ι]

-- Lift to one more coordinate to obtain positive directions as the axes.
def lift {k : Type} [Field k] (N : ι → k) : (ι → k) →ₗ[k] (Option ι → k) where
  toFun x
  | none => -∑ i, x i * N i
  | some i => x i
  map_add' x y := by ext (_|i); simp [add_mul, Finset.sum_add_distrib, add_comm]; rfl
  map_smul' a x := by ext (_|i); simp [mul_assoc, Finset.mul_sum]; rfl

lemma lift_cast (N x : ι → ℚ) :
    lift (fun i => (N i : ℝ)) (fun i => x i) = (fun i => (lift N x i : ℝ)) := by
  ext (_|i)
  · change -∑ _, _ = ((-∑ _, _ : ℚ) : ℝ)
    simp
  · rfl

variable [DecidableEq ι]
def dirs (v N : ι → ℚ) : Option ι → ι → ℚ
  | none => v
  | some i => N i • v + Pi.single i 1

lemma lowers (v N x : ι → ℚ) :
    ∑ i, lift N x i • dirs v N i = x := by
  rw [Fintype.sum_option]
  change (-∑ i, x i * N i) • v + ∑ i, x i • (N i • v + Pi.single i 1) = _
  simp only [neg_smul, Finset.sum_smul, smul_add, Finset.sum_add_distrib, mul_smul,
    neg_add_cancel_left]
  ext i
  simp [Pi.single_apply]

end

lemma positive_translate (v : ι → ℚ) (hv : L.Pos (qr v)) (u : ι → ℚ) :
    ∃ n : ℚ, L.Pos (qr (n • v + u)) := by
  obtain ⟨k, _, fk⟩ := hv.exists_fits (qr u)
  obtain ⟨n, hn⟩ := exists_rat_gt k
  refine ⟨n, ?_⟩
  rw [map_add, qr_smul, ← sub_add_cancel (n : ℝ) k, add_smul, add_assoc]
  have h := fk.neg_le.nn_sub
  rw [sub_neg_eq_add] at h
  exact (hv.smul (sub_pos.mpr hn)).add_nn h

lemma interpolate [Fintype ι] (ne : P.Nonempty)
    (ray : ∀ x ∈ P, ∀ v, L.Pos (qr v) → Ray d P ζ x v) :
    ∃ p : MvPolynomial ι ℝ, ∀ x ∈ P, ζ x = eval (qr x) p := by
  classical
  obtain ⟨v, hv⟩ := L.exists_qpos
  choose N hN using fun i : ι => positive_translate v hv (Pi.single i 1)
  have pos (i) : L.Pos (qr (dirs v N i)) := by cases i with
    | none => exact hv
    | some i => exact hN i
  obtain ⟨x₀, hx₀⟩ := ne
  let F (y : Option ι → ℚ) := x₀ + ∑ i, y i • dirs v N i

  obtain ⟨p, hp⟩ : ∃ p, ∀ y ∈ F ⁻¹' P, ζ (F y) = eval (qr y) p := by
    apply coordinates (d := d) (ζ := ζ ∘ F)
    · simpa [F] using hx₀
    intro y hy i
    obtain ⟨q, hd, h⟩ := ray (F y) hy _ (pos i)
    refine ⟨q, hd, fun t ht => ?_⟩
    rw [Set.mem_preimage, Function.comp_apply,
      show F (y + Pi.single i t) = F y + t • dirs v N i by
        simp [-Fintype.sum_option, F, add_smul, Pi.single_apply, Finset.sum_add_distrib, add_assoc]]
    exact h t ht
  let A := lift (qr N)
  refine ⟨pull (-(A (qr x₀))) A p, fun x hx => ?_⟩
  have low : F (lift N (x - x₀)) = x := by unfold F; rw [lowers, add_sub_cancel]
  rw [eval_pull, neg_add_eq_sub, ← map_sub, ← map_sub,
    show A (qr (x - x₀)) = qr (lift N (x - x₀)) from lift_cast ..,
    ← hp _ (show F _ ∈ P by rw [low]; exact hx), low]

lemma determine_pos (L : Lab ι) :
    Determining (qr '' {v | L.Pos (qr v)}) := by
  obtain ⟨v, hv⟩ := L.exists_qpos
  exact determining_image_nhds Rat.cast_injective
    ((L.isOpen.preimage continuous_qr).mem_nhds hv)

lemma anchors [Finite ι] (h : Determining (qr '' P)) (d : ℕ) :
    ∃ s : Finset (ι → ℚ), (s : Set _) ⊆ P ∧
      ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d → (∀ x ∈ s, eval (qr x) p = 0) → p = 0 := by
  classical
  choose a ha e using fun x : ↥(qr '' P) => x.property
  obtain ⟨s, g, hg⟩ := h.reconstruct d
  refine ⟨s.image a, ?_, fun p hp hz => ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha y
  · rw [← hg p hp]
    suffices (fun x : ↥s => eval x.val.val p) = 0 by rw [this, map_zero]
    ext x
    rw [← e]
    exact hz _ (Finset.mem_image_of_mem _ x.property)

end Interpolation

open Interpolation
variable {ι : Type} [Finite ι]

public theorem poly (L : Lab ι) {P : Set (ι → ℚ)} (ne : P.Nonempty)
    (upper : ∀ x ∈ P, ∀ v, L.Pos (qr v) → x + v ∈ P)
    (d : ℕ) (ζ : (ι → ℚ) → ℝ)
    (recurs : ∀ x ∈ P, ∀ v, L.Pos (qr v) →
      (∑ k ∈ Finset.range (d+2), (-1 : ℝ)^k *
        ∑ᶠ _ : {s : Fin (d+1) → Bool // (∑ j, if s j then 1 else 0) = k},
          ζ (x + (k : ℚ) • v)) = 0) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ ∀ x ∈ P, ζ x = eval (qr x) p := by
  have ray := rays upper recurs
  let := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := interpolate ne ray
  obtain ⟨x, hx⟩ := ne
  refine ⟨p, (determine_pos L).totalDegree_le ?_, hp⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨q, hd, hq⟩ := ray x hx v hv
  have eq : line (qr x) (qr v) p = q := by
    apply along_ray 0
    intro t ht
    rw [eval_line, ← qr_smul, ← map_add, ← hp _ (hq t ht).1, (hq t ht).2]
  exact ⟨qr x, eq ▸ hd⟩

public theorem samples_dense (P : Set (ι → ℚ))
    (h : (interior (closure (qr '' P))).Nonempty) (d : ℕ) :
    ∃ s : Finset (ι → ℚ), (s : Set _) ⊆ P ∧
      ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d → (∀ x ∈ s, eval (qr x) p = 0) → p = 0 := by
  obtain ⟨x, hx⟩ := h
  refine anchors ?_ d
  intro p hp
  apply determining_nhds (mem_interior_iff_mem_nhds.mp hx)
  intro y hy
  exact closure_minimal (fun z hz => hp z hz)
    (isClosed_eq p.continuous_eval continuous_const) hy

public theorem samples (L : Lab ι) {P : Set (ι → ℚ)} (ne : P.Nonempty)
    (upper : ∀ x ∈ P, ∀ v, L.Pos (qr v) → x + v ∈ P) (d : ℕ) :
    ∃ s : Finset (ι → ℚ), (s : Set _) ⊆ P ∧
      ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d → (∀ x ∈ s, eval (qr x) p = 0) → p = 0 := by
  obtain ⟨x, hx⟩ := ne
  refine anchors ?_ d
  refine ((determine_pos L).affine (qr x) (L := LinearMap.id) Function.surjective_id).mono ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨_, upper x hx v hv, qr.map_add ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
