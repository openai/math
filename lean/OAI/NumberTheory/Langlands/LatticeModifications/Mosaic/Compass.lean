module

import Mathlib.Algebra.Order.Ring.Int
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Aiming

/-!
# Coordinatizing the faces and tail estimate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)} (m : Mosaic w) (l : m.Levels)
  {A : Type} [CommRing A]

def cling (x : Gauge n E A) : m.Bases A := fun b => x b.val.factor

lemma cling_send {R : Type} [CommRing R] (f : A →+* R) (x) :
    m.sendBases f (m.cling x) = m.cling (Gauge.map f x) := rfl

lemma face_cling_mul (x : Gauge n E A) (g : m.Bases A) (z : Aˣ)
    (v : Fin (w.length+1)) :
    m.face l (m.cling x * g) z v = x * m.face l g z v * x⁻¹ := by
  funext e
  induction e, v using m.vertex_cases with
  | boundary e v h =>
    rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,m.face_boundary _ _ _ _ _ h,
      m.face_boundary _ _ _ _ _ h,dial_comm,mul_inv_cancel_right]
  | block b hb v =>
    rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,
      m.face_vertex _ _ _ ⟨b,hb⟩ v (m.exponents_ruler _),
      m.face_vertex _ _ _ ⟨b,hb⟩ v (m.exponents_ruler _)]
    simp [cling,mul_assoc]

lemma exists_arcCompass (δ : m.Bases A) (v : Fin (w.length+1)) (e : E) :
    ∃ c : Mat n A, ∀ {R : Type} [CommRing R] (f : A →+* R) z,
      m.face l (m.sendBases f δ) z v e =
        send f c * dial z (m.ruler l v e) * (send f c)⁻¹ := by
  induction e, v using m.vertex_cases with
  | boundary e v h =>
    refine ⟨1,fun f z => ?_⟩
    rw [m.face_boundary _ _ _ _ _ h,map_one,one_mul,inv_one,mul_one,
      funext (m.boundary_exp l (m.exponents_ruler l) _ _ h)]
  | block b hb v =>
    exact ⟨δ ⟨b,hb⟩,fun f z => m.face_vertex _ _ _ ⟨b,hb⟩ v (m.exponents_ruler _)⟩

def arcCompass (δ : m.Bases A) (v : Fin (w.length+1)) : Gauge n E A := fun e =>
  (m.exists_arcCompass l δ v e).choose

lemma face_arcCompass (δ : m.Bases A) (v) {R : Type} [CommRing R] (f : A →+* R) z :
    let c := Gauge.map f (m.arcCompass l δ v)
    m.face l (m.sendBases f δ) z v =
      c * (fun e => dial z (m.ruler l v e)) * c⁻¹ :=
  funext fun e => (m.exists_arcCompass l δ v e).choose_spec f z

lemma tail_bound (v : Fin (w.length+1)) (e) (j) (f : Fin w.length → ℕ)
    (hf : ∀ i : Fin w.length, v.val ≤ i.val → 1 ≤ f i) :
    |m.ruler l v e j| ≤ (∑ i, f i : ℕ) := by
  have key : m.ruler l v e j =
      ∑ i : Fin w.length, if v.val ≤ i.val then -(w.get i).delta (m.idxs l i).val e j else 0 := by
    clear hf
    induction v using Fin.reverseInduction with
    | last =>
      rw [m.last_exp _ (m.exponents_ruler _)]
      exact (Finset.sum_eq_zero (fun i _ => ite_eq_right i.isLt.not_ge)).symm
    | cast i ih =>
      rw [(m.exponents_ruler l).succ] at ih
      rw [← eq_sub_iff_add_eq] at ih
      have h : (w.get i).delta (m.idxs l i).val e j =
          ∑ k, if k = i then (w.get k).delta (m.idxs l k).val e j else 0 := by simp
      rw [ih,h, ← Finset.sum_sub_distrib]
      simp only [Fin.val_castSucc,Fin.val_succ]
      exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> omega)
  rw [key,Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  split
  · rename_i h
    specialize hf i h
    rw [abs_eq_max_neg,max_le_iff]
    unfold Step.delta
    split_ifs <;> omega
  · simp

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
