module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
public import OAI.NumberTheory.ABC.Decoder.Group

/-!
# Horizontal mask curves

Changing coefficient ring, translating the parameter, and acting on
the left by a constant mask all preserve horizontality.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {d s : ℕ}

namespace Shape

variable (S : Shape d s)

include S in
lemma le : s ≤ d :=
  Nat.le_of_succ_le_succ (by simpa using Fintype.card_le_of_surjective _ S.onto)

lemma jump_le (r : Root d) : S.jump r ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ (S.wt r.j).isLt)

lemma jump_add (r : Root d) (k : r.Mid) :
    S.jump (r.left k) + S.jump (r.right k) = S.jump r := by
  have := S.mono k.property.1.le
  have := S.mono k.property.2.le
  simp only [jump, Root.left_i, Root.left_j, Root.right_i, Root.right_j]
  omega

@[simp] lemma jump_top [NeZero d] : S.jump (Root.top d) = s := by
  obtain ⟨i, hi⟩ := S.onto 0
  obtain ⟨j, hj⟩ := S.onto (Fin.last s)
  have := S.mono (Fin.zero_le i)
  have := S.mono (Fin.le_last j)
  simp only [jump, Root.top_i, Root.top_j]
  have : (S.wt i).val = 0 := congrArg Fin.val hi
  have : (S.wt j).val = s := congrArg Fin.val hj
  omega

lemma jump_simple (i : Fin d) : S.jump (Root.simple i) ≤ 1 := by
  simp only [jump, Root.simple_i, Root.simple_j]
  by_contra! h
  obtain ⟨j, hj⟩ := S.onto ⟨(S.wt i.castSucc).val + 1, by omega⟩
  have : (S.wt j).val = (S.wt i.castSucc).val + 1 := congrArg Fin.val hj
  rcases le_or_gt j i.castSucc with h₀|h₀
  · have := S.mono h₀
    omega
  · have := S.mono (show i.succ ≤ j from h₀)
    omega

end Shape

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  {S : Shape d s} {g : G d (Polynomial R)} {D : ℕ}

lemma eval₂_map_curve (g : G d (Polynomial R)) (f : R →+* T) (h : T →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom h x) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map (eval₂RingHom (h.comp f) x) g :=
  entry_ext fun _ => eval₂_map f h x

lemma eval_map_curve (g : G d (Polynomial R)) (f : R →+* T) (x : R) :
    Unitriangular.map (evalRingHom (f x)) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map f (Unitriangular.map (evalRingHom x) g) :=
  entry_ext fun r => by simp

lemma Horizontal.map (hg : Horizontal S g D) (f : R →+* T) :
    Horizontal S (Unitriangular.map (mapRingHom f) g) D where
  pos := hg.pos
  deg r := natDegree_map_le.trans (hg.deg r)
  dvd h x z r := by
    rw [eval₂_map_curve, eval₂_map_curve]
    exact hg.dvd _ _ _ _

lemma eval₂_taylor_curve (g : G d (Polynomial R)) (f : R →+* A) (t : R) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (eval₂RingHom f (x + f t)) g :=
  entry_ext fun _ => by simp [taylor_apply, eval₂_comp]

lemma eval_taylor_curve (g : G d (Polynomial R)) (t x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (evalRingHom (x + t)) g :=
  eval₂_taylor_curve _ _ _ _

lemma Horizontal.translate (hg : Horizontal S g D) (t : R) :
    Horizontal S (Unitriangular.map (taylorAlgHom t).toRingHom g) D where
  pos := hg.pos
  deg r := (natDegree_taylor _ t).trans_le (hg.deg r)
  dvd f x z r := by
    rw [eval₂_taylor_curve, eval₂_taylor_curve, add_right_comm x z]
    exact hg.dvd _ _ _ _

lemma eval₂_C_matrix (h : G d R) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map C h) = Unitriangular.map f h :=
  entry_ext fun _ => by simp

lemma eval_C_matrix (h : G d R) (x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map C h) = h :=
  eval₂_C_matrix h (RingHom.id _) x

lemma Horizontal.left (hg : Horizontal S g D) (h : G d R) :
    Horizontal S (Unitriangular.map C h * g) D where
  pos := hg.pos
  deg r := by
    rw [entry_mul]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_add_le_of_degree_le (by simp) (hg.deg _)
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le ..).trans (hg.deg _)
  dvd f x z r := by
    rw [map_mul, map_mul, eval₂_C_matrix, eval₂_C_matrix, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    exact hg.dvd _ _ _ _

lemma horizontal_simple (S : Shape d s) (i : Fin d) :
    Horizontal S (simple i (X : Polynomial R)) 1 where
  pos := Nat.one_pos
  deg r := by rw [entry_simple]; split; exact natDegree_X_le; simp
  dvd f x z r := by
    rw [map_simple, map_simple]
    simp only [coe_eval₂RingHom, eval₂_X]
    rw [simple_add, inv_mul_cancel_left, entry_simple]
    split
    · subst r
      simpa using (pow_dvd_pow z (S.jump_simple i))
    · exact dvd_zero _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
