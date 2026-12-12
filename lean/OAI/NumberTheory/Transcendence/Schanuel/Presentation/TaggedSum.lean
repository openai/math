module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Tagging tight resources

The sharp sum bound for TP with lengths interpolating dimension
weights and uniform overhead.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace TensorBound

open Real (log)

lemma tp_extend [Fintype X] [Finite Y]
    {L : Layout Plane X} {K : Layout Plane Y} {t : X → ℂ}
    (h : TP L t a) {f : X → Y} (hf : Injective f) (r : L.Local K f) :
    TP K (Function.extend f t 0) a := by
  refine (h.res (Layout.res_kernel t
    (Layout.pure_eq (r.comp (L.local_fst K)) (L.local_snd K)))).congr (fun y => ?_)
  by_cases e : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := e
    simp [hf.eq_iff,hf.extend_apply]
  · simp [show ∀ x, f x ≠ y from fun x h => e ⟨x,h⟩]

variable [Fintype I]

private lemma combine {l m : I → ℝ}
    (hl : ∑ i, (2:ℝ)^(-l i) ≤ 1) (hm : ∑ i, (2:ℝ)^(-m i) ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    ∑ i, (2:ℝ)^(-(a*l i + b*m i)) ≤ 1 := calc
  _ ≤ ∑ i, (a * (2:ℝ)^(-l i) + b * (2:ℝ)^(-m i)) := Finset.sum_le_sum fun i _ => by
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show log 2 * -(a * l i + b * m i) =
      a * (log 2 * -l i) + b * (log 2 * -m i) by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb s
  _ ≤ 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simpa only [mul_one,s] using add_le_add
      (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hm hb)

variable {X : I → Type} [∀ i, Fintype (X i)]

omit [∀ i, Fintype (X i)] in
private lemma occ_sum {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    ∑ i : {i // Nonempty (X i)}, f i ≤ ∑ i, f i := by
  rw [← Finset.sum_image Subtype.val_injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h _)

private lemma occ_bound [Nonempty I] [Nonempty (Sigma X)]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    ∑ i : {i // Nonempty (X i)},
      (2:ℝ) ^ (-(a * (bits (Sigma X) - bits (X i)) + b * bits I)) ≤ 1 := by
  apply combine _ _ ha hb s
  · have e (i : {i // Nonempty (X i)}) :
        (2:ℝ)^(-(bits (Sigma X) - bits (X i))) =
          Fintype.card (X i) / Fintype.card (Sigma X) := by
      have := i.2
      rw [neg_sub, Real.rpow_sub (by norm_num), rpow_bits, rpow_bits]
    simp only [e, ← Finset.sum_div]
    rw [div_le_one (by positivity), Fintype.card_sigma, Nat.cast_sum]
    exact occ_sum (f := fun i => Fintype.card (X i)) (fun _ => Nat.cast_nonneg _)
  · apply (occ_sum (f := fun _ => _) (fun _ => by positivity)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.rpow_neg (by norm_num), rpow_bits, mul_inv_cancel₀ (by positivity)]

/-- Sharp TP sum with a main term (cost d per row-bit)
and a smaller shared-tag overhead (extra width r). -/
lemma tp_digitPhase [Nonempty I] [Nonempty (Sigma X)] [Finite Y]
    {L : Layout Plane Y} {d r : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (w : Width L.supp (d+r))
    {t : {i // Nonempty (X i)} → Y → ℂ}
    (h : ∀ i, TP L (t i) (d * bits (X i) + a)) :
    TP L (fun y => ∑ i, t i y)
      (d * bits (Sigma X) + a + r * bits I) := by
  have prop : d / (d+r) + r / (d+r) = 1 := by
    rw [← add_div, div_self (by positivity)]
  refine tp_sum_length w _ (occ_bound (by positivity) (by positivity) prop) (fun i => ?_)
  apply (h i).mono
  apply le_of_eq
  field_simp
  ring

end TensorBound

namespace Gen.Thread

variable [Fintype I] [Nonempty I] {X : I → Type} (g : ∀ i, Gen (X i))

def pin (i : I) (z : X i × (g i).portLayout.port) : Sigma X × (sigma g).portLayout.port :=
  (⟨i,z.1⟩,PortLayout.tag (fun j => (g j).portLayout) i z.2)

lemma pin_inj (i : I) : Injective (pin g i) := fun _ _ h => Prod.ext
  (sigma_mk_injective (congrArg Prod.fst h))
  (PortLayout.tag_injective _ i (congrArg Prod.snd h))

lemma pin_local (p : Plane) (i : I) :
    ((g i).portLayout.scene p (X i)).Local ((sigma g).portLayout.scene p (Sigma X)) (pin g i) := by
  have l : (g i).portLayout.net.Local (sigma g).portLayout.net
      (PortLayout.tag (fun j => (g j).portLayout) i) :=
    fun y x z => (PortLayout.tag_rel (fun j => (g j).portLayout) i x z y).mpr
  exact fun _ _ _ r => ⟨fun e => congrArg (Sigma.mk i) (r.1 e),(l.map wall) _ r.2⟩

lemma sigma_vec (w : Sigma X × (sigma g).portLayout.port) :
    ∑ i : {i // Nonempty (X i)}, Function.extend (pin g i) (vec (g i).mat) 0 w =
      vec (sigma g).mat w := by
  obtain ⟨⟨i,x⟩,p⟩ := w
  rw [Fintype.sum_eq_single ⟨i,⟨x⟩⟩]

  · change Function.extend (pin g i) (vec (g i).mat) 0 (⟨i,x⟩,p) = (sigma g).mat ⟨i,x⟩ p
    by_cases e : p ∈ Set.range (PortLayout.tag (fun j => (g j).portLayout) i)
    · obtain ⟨q,rfl⟩ := e
      rw [sigma_mat_tag]
      exact (pin_inj g i).extend_apply _ _ (x,q)
    · rw [sigma_mat_eq_zero g i x p e]
      refine Function.extend_apply' (f := pin g i) _ 0 _ ?_
      rintro ⟨z,h⟩; exact e ⟨z.2,congrArg Prod.snd h⟩
  · intro j hj
    refine Function.extend_apply' (f := pin g j) _ 0 _ ?_
    rintro ⟨z,h⟩; exact hj (Subtype.ext (congrArg Sigma.fst (congrArg Prod.fst h)))

lemma sigma_of_width [∀ i, Fintype (X i)] (t : ∀ i, (g i).Thread a)
    {r : ℝ} (hr : 0 ≤ r)
    (w : ∀ (s : Side) {h : ℝ}, 0 < h →
      Width ((sigma g).portLayout.scene (s.hub h) (Sigma X)).supp
        (far (sigma g).portLayout h + r)) :
    (sigma g).Thread (a + r * Real.log (Fintype.card I)) := by
  have nn : 0 ≤ (a + r * Real.log (Fintype.card I)) :=
    add_nonneg (t Classical.ofNonempty).nonneg (mul_nonneg hr
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))

  rcases isEmpty_or_nonempty (Sigma X) with _|_
  · exact (thread_empty _).mono nn
  refine ⟨nn, OrthonormalRows.sigma g (fun i => (t i).fresh), fun s h hh => ?_⟩
  rw [add_div, mul_div_assoc, ← add_assoc, ← Real.logb, ← bits_eq,
    ← funext (sigma_vec g)]
  refine tp_digitPhase (hh.trans_le (le_far ..)) hr (w s hh) (fun i => ?_)
  refine tp_extend ?_ (pin_inj g i) (pin_local g _ i)
  exact ((t i).tp s hh).mono (add_le_add_left
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_piece (fun j => (g j).portLayout) i) h)
      (bits_nonneg _)) _)
