module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Wire

/-!
# Pitch-linear signal recurrences on actual gates

Responses at remote pitches synthesize current gates. In rows, the residual
is locked at sharp resolution even for large signals; in columns we only
need broad resolution.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Filter _root_.NumberField Focus
variable {I : Type} {U : UFrame I} {X : I → Type}
variable {E : Type} [Field E] [NumberField E]

namespace Wire

open Analysis.Langlands

variable {θ : Dial E} {d : ℕ} {n : I → ℕ} {G : I → ℕ+}
  {r : Wire θ d n G U}

variable {J : Type} [Fintype J]

def Bounded (r : Wire θ d n G U) (α : Point d I) : Prop :=
  ∀ l, Moderate r.K (r.vec α l)

structure Mimic (r : Wire θ d n G U) (v : Point d I) (vs : J → Point d I)
    (c : J → I → θ.Local) : Prop where
  tone (j : J) : r.radio.Tone (c j)
  fine (l) : r.Fine (r.vec v l - ∑ j, r.radio.real (c j) * r.vec (vs j) l)

lemma Sharp.row_mimic (h : r.Sharp) {α : Point d I} {vs : J → Point d I}
    {c : J → I → θ.Local} (m : r.Mimic α vs c) (y : ∀ i, X i → Grid d (G i)) :
    ∀ᶠ z in r.c.same X, delta U z (fun i a =>
      (r.k i).row (α i) (y i a) -
      ∑ j, θ.mark (n i) (c j i) * (r.k i).row (vs j i) (y i a)) = 0 := by
  filter_upwards [h.row α y, eventually_all.mpr (fun j => h.row (vs j) y),
    r.grid_coarse y] with z ha hj coarse
  have hz := ha.sub (Radiogram.Decode.sum (s := Finset.univ)
    (fun j _ => (hj j).tone (m.tone j)))

  have tiny : Negligible r.K ((r.vec α ⬝ᵥ r.grid z y) -
      ∑ j, r.radio.real (c j) * (r.vec (vs j) ⬝ᵥ r.grid z y)) := by
    simp_rw [dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply tiny_sum
    intro l _
    rw [← Finset.sum_mul, ← sub_mul]
    exact (m.fine l).coarse (coarse l)
  have zero := hz.eq_zero (by
    simp_rw [← mul_div_assoc, ← Finset.sum_div, ← sub_div, div_eq_mul_inv]
    exact tiny.mul_moderate h.inv)
  apply Eq.trans _ zero
  unfold delta Radiogram.mark
  ultra with i
  rw [sub_sub_sub_comm]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]

lemma Broad.col_tone (h : r.Broad) {c : I → θ.Local} (t : r.radio.Tone c)
    {β : Point d I} (b : r.Bounded β)
    (f : ∀ i, X i → θ.Word (n i)) :
    ∀ᶠ z in r.c.same X, ∀ l,
      r.c.read G
        (delta U z fun i a => (r.k i).col (β i) (θ.mark (n i) (c i) * f i a) l)
        (r.W * r.signal z f * (r.radio.real c * r.vec β l)) := by
  let g i a := θ.mark (n i) (c i) * f i a
  filter_upwards [r.col β g, h.signal_coarse f, h.signal_coarse g] with z hz cf cg l
  apply (hz l).alter
  have dec := (h.report z g).sub ((h.report z f).tone t)
  have e : delta U z g - r.radio.mark c * delta U z f = 0 := by
    unfold delta g Radiogram.mark; ultra with i; rw [← mul_sub]; exact sub_self _
  rw [e] at dec
  have tiny := h.tiny dec (cg.sub (cf.smul t.real))
  convert (h.wave.mul_negligible tiny).mul_moderate (b l) using 1
  ring

lemma vector_zero {A : I → Type} [∀ i, AddCommGroup (A i)]
    {z : Couple X} {f : ∀ i, X i → J → A i}
    (h : ∀ j, delta U z (fun i a => f i a j) = 0) :
    delta U z f = 0 := by
  simp only [delta_zero] at h ⊢
  exact (eventually_all.mpr h).mono fun _ hi => funext hi

lemma Broad.col_mimic (h : r.Broad) {β : Point d I} {vs : J → Point d I}
    {c : J → I → θ.Local} (m : r.Mimic β vs c) (b : ∀ j, r.Bounded (vs j))
    (f : ∀ i, X i → θ.Word (n i)) :
    ∀ᶠ z in r.c.same X, delta U z (fun i a =>
      (r.k i).col (β i) (f i a) -
      ∑ j, (r.k i).col (vs j i) (θ.mark (n i) (c j i) * f i a)) = 0 := by
  filter_upwards [r.col β f, eventually_all.mpr (fun j =>
    h.col_tone (m.tone j) (b j) f), h.signal_coarse f] with z hz hj coarse
  apply vector_zero
  intro l
  have dec := (hz l).sub (Focus.read.sum (s := Finset.univ) (fun j _ => hj j l))
  have zero := dec.eq_zero (by
    rw [← Finset.mul_sum, ← mul_sub, mul_comm]
    exact (m.fine l).coarse (coarse.smul h.wave))
  apply Eq.trans _ zero
  unfold delta
  ultra with i
  simp only [Pi.sub_apply, Finset.sum_apply]
  rw [sub_sub_sub_comm, Finset.sum_sub_distrib]

lemma Broad.translate (h : r.Broad) {α β : Point d I}
    (a : r.Bounded α) (b : r.Bounded β)
    {c : I → θ.Local} (t : r.radio.Tone c)
    (err : r.Fine (r.vec α ⬝ᵥ r.vec β - r.radio.real c))
    (y : ∀ i, X i → Grid d (G i)) (f : ∀ i, X i → θ.Word (n i)) :
    ∀ᶠ z in r.c.same X, delta U z (fun i a =>
      (r.k i).row (α i) (y i a + (r.k i).col (β i) (f i a)) -
      ((r.k i).row (α i) (y i a) + θ.mark (n i) (c i) * f i a)) = 0 := by
  let w i a := y i a + (r.k i).col (β i) (f i a)
  filter_upwards [h.row α y, h.row α w, r.col β f,
    r.grid_coarse y, r.grid_coarse w, h.signal_coarse f] with z hy hw hf cy cw cf
  let x := r.signal z f
  have shifts l : Negligible r.K (r.grid z w l - (r.grid z y l + r.W*x*r.vec β l)) := by
    have read (v : ∀ i, X i → Grid d (G i)) :
        r.c.read G (delta U z fun i a => v i a l) (r.grid z v l) :=
      r.c.readVal _ _ _
    apply Focus.read.negligible _
      ((cw l).sub ((cy l).add ((cf.smul h.wave).times (b l))))
    convert (read w).sub ((read y).add (hf l)) using 1
    unfold delta w
    ultra with i; rw [Pi.add_apply,Pi.add_apply]; abel

  have dot : Negligible r.K ((r.vec α ⬝ᵥ r.grid z w) -
      ((r.vec α ⬝ᵥ r.grid z y) + (r.vec α ⬝ᵥ r.vec β) * r.W * x)) := by
    unfold dotProduct
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply tiny_sum
    intro l _
    convert (a l).mul_negligible (shifts l) using 1
    ring
  have ratio : Negligible r.K ((r.vec α ⬝ᵥ r.grid z w) / r.W -
      ((r.vec α ⬝ᵥ r.grid z y) / r.W + r.radio.real c * x)) := by
    have tiny : Negligible r.K ((r.vec α ⬝ᵥ r.vec β - r.radio.real c)*x) := err.coarse cf
    convert (dot.mul_moderate h.inv).add tiny using 1
    field_simp [h.Wpos.ne']
    ring
  apply Eq.trans _ ((hw.sub (hy.add ((h.report z f).tone t))).eq_zero ratio)
  unfold delta w Radiogram.mark
  ultra with i
  rw [sub_sub_sub_comm]
  simp_rw [add_sub_add_comm, ← mul_sub]

end Wire
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
