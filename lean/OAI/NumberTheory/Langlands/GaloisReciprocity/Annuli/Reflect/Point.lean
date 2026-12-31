module

public import OAI.ArithmeticGeometry.Langlands.DVRHull

/-!
# Factoring two compatible principal points
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect

open ArithmeticGeometry.Langlands

variable {R A B k : Type}[CommRing R][CommRing A][CommRing B][Field k]
 [Algebra R A][Algebra R B][Algebra R k]

variable {θ : A →ₐ[R] k} {t : A} (H : DVRHull θ t)
 {ψ : B →ₐ[R] k} (f : A →ₐ[R] B) (pt : PrincipalPoint ψ (f t))
 (hf : ∀ x, ψ (f x) = θ x) (reg : IsRegular (f t))

include pt hf H

private lemma dense (n : ℕ) (x : B) : ∃ a, f t ^ n ∣ x - f a := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, h⟩ := H.base.surjective (ψ x)
    obtain ⟨y, e⟩ := (pt.eq_zero_iff (x - f a)).mp (by rw [map_sub, hf, h, sub_self])
    obtain ⟨b, z, l⟩ := ih y
    refine ⟨a + t * b, z, ?_⟩
    rw [map_add, map_mul, ← sub_sub, e, ← mul_sub, l, pow_succ', mul_assoc]

include reg

private lemma closed (n : ℕ) (a : A) (h : f t ^ n∣ f a) : t ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    have v : f t∣ f a := dvd_of_mul_right_dvd h
    rw [← pt.eq_zero_iff, hf, H.base.eq_zero_iff] at v
    obtain ⟨b, rfl⟩ := v
    rw [map_mul] at h

    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih b ?_)
    obtain ⟨z, e⟩ := h
    exact ⟨z, reg.left (by simpa [mul_assoc] using e)⟩

omit pt hf reg H in
private lemma dd {S : Type}[CommRing S]{a b x d : S} (h : d∣ x - a) (k : d∣ x - b) :
    d∣ a - b := by simpa using dvd_sub k h

private lemma lim (x : B) :
    ∃ y, ∀ n a, f t ^ n ∣ x - f a → H.ι t ^ n ∣ y - H.ι a := by
  choose u hu using fun n => dense H f pt hf n x
  have bridge (n : ℕ) (a b) (h : f t ^ n∣ x - f a) (k : f t ^ n∣ x - f b) :
      H.ι t ^ n∣ H.ι a - H.ι b := by
    rw [← map_sub, H.pow_dvd_ι]
    exact closed H f pt hf reg _ _ (by rw [map_sub]; exact dd h k)
  obtain ⟨y, g⟩ := H.dvr.prec (a := fun n => H.ι (u n)) fun {m n} h =>
    bridge _ _ _ ((pow_dvd_pow _ h).trans (hu n)) (hu m)
  refine ⟨y, fun n a h => ?_⟩
  simpa using dvd_add (g n) (bridge _ _ _ (hu n) h)

omit pt hf reg H in
private lemma diff_mul {S : Type}[CommRing S]{x y a b d : S} (h : d∣x - a) (k : d∣y - b) : d∣ x * y - a * b := by
  rw [← sub_add_sub_cancel (x * y) (a * y), ← sub_mul, ← mul_sub]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

lemma factor : ∃ i : B →ₐ[R] H.O, (∀ x, H.res (i x) = ψ x) ∧ ∀ a, i (f a) = H.ι a := by
  choose j hj using lim H f pt hf reg
  have comm (a) : j (f a) = H.ι a :=
    H.dvr.sep_sub fun n => hj _ n a (by simp)
  refine ⟨{ toFun := j
            map_one' := by simpa using comm 1
            map_zero' := by simpa using comm 0
            map_mul' := ?_
            map_add' := ?_
            commutes' := fun x => by simpa using comm (algebraMap R A x)}, ?_, comm⟩
  · intro x y
    apply H.dvr.sep_sub
    intro n
    obtain ⟨a, h⟩ := dense H f pt hf n x
    obtain ⟨b, k⟩ := dense H f pt hf n y
    have e := hj (x * y) n (a * b) (by rw [map_mul]; exact diff_mul h k)
    rw [map_mul] at e
    simpa using dvd_sub e (diff_mul (hj _ _ _ h) (hj _ _ _ k))
  · intro x y
    apply H.dvr.sep_sub
    intro n
    obtain ⟨a, h⟩ := dense H f pt hf n x
    obtain ⟨b, k⟩ := dense H f pt hf n y
    have e := hj (x + y) n (a + b) (by rw [map_add, add_sub_add_comm]; exact dvd_add h k)
    have v := dvd_add (hj _ _ _ h) (hj _ _ _ k)
    rw [map_add] at e
    rw [← add_sub_add_comm] at v
    simpa using dvd_sub e v
  · intro x
    obtain ⟨a, h⟩ := dense H f pt hf 1 x
    have e := hj _ _ _ h
    rw [pow_one, ← H.dvr.eq_zero_iff, map_sub, H.res_ι, sub_eq_zero] at e
    rw [pow_one, ← pt.eq_zero_iff, map_sub, hf, sub_eq_zero] at h
    exact e.trans h.symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect
