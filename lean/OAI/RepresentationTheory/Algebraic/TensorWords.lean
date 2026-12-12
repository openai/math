import OAI.Geometry.ExoticSphere.AnnularWords.TensorWords
import OAI.RepresentationTheory.Algebraic.GL2

/-!
Matrix coefficients of tensor words in the standard representation and its dual span the coordinate
ring.
-/

/-! Representation theory for pure words. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords
open GL2

variable {h : PhaseMode}

abbrev wordCoordinates (h : PhaseMode) := coord (h = .lifted)

def letter (b : Bool) (g : G) : M :=
  if b then g.val else g.inv.transpose

theorem letter_one (b : Bool) : letter b 1 = 1 := by
  cases b <;> simp [letter]

theorem letter_mul (b : Bool) (g k : G) :
    letter b (g*k) = letter b g * letter b k := by
  cases b
  · exact Matrix.transpose_mul _ _
  · rfl

theorem letter_mem (b : Bool) (i j : BasisIndex) : (fun g => letter b g i j) ∈ O := by
  cases b
  · exact inv_entry_mem j i
  · exact entry_mem i j

theorem act_eq_kron (x : Word h) (g : G) :
    act x g = kron (fun a => letter (x.sign a) g) := by
  ext i j
  rw [act, Matrix.of_apply, kron_apply]
  exact Finset.prod_congr rfl fun a _ => by cases x.sign a <;> rfl

theorem act_mul (x : Word h) (g k : GL₂) :
    act x (g*k) = act x g * act x k := by
  rw [act_eq_kron, act_eq_kron, act_eq_kron, ← kron_mul]
  simp only [letter_mul]

theorem act_one (x : Word h) : act x 1 = 1 := by
  rw [act_eq_kron]
  simp only [letter_one]
  exact kron_one

theorem letter_center (b : Bool) (z : ℂˣ) :
    letter b (center z) = (z : ℂ) ^ chargeSign b • 1 := by
  cases b
  · change (center z)⁻¹.val.transpose = _
    rw [← map_inv, center_val]
    simp [chargeSign]
  · simp [letter, chargeSign]

private theorem zpow_sum {I : Type} (z : ℂˣ) (w : I → ℤ) (s : Finset I) :
    (z : ℂ) ^ (∑ i ∈ s, w i) = ∏ i ∈ s, (z : ℂ) ^ w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ z.ne_zero, ih]

theorem act_center (x : Word h) (z : ℂˣ) :
    act x (center z) = (z : ℂ) ^ x.weight • 1 := by
  rw [act_eq_kron]
  have e := act_one x
  rw [act_eq_kron] at e
  rw [← e]
  ext i j
  simp only [Matrix.smul_apply, kron_apply, letter_center, letter_one, smul_eq_mul,
    Finset.prod_mul_distrib, Signs.weight, zpow_sum]

def wordMat (x : Word h) : MatrixRep (wordCoordinates h) x.cols where
  m := act x
  one' := by
    refine (act_one x).trans ?_
    congr; exact Subsingleton.elim ..
  mul := act_mul x
  regular i j := by
    rw [wordCoordinates, mem_coord]
    constructor
    · have e : (fun g => act x g i j) =
          ∏ a, (fun g => letter (x.sign a) g (i a) (j a)) := by
        ext
        rw [act_eq_kron, kron_apply, Finset.prod_apply]
      rw [e]
      exact O.prod_mem fun _ _ => letter_mem _ _ _
    · intro hh z g
      rw [act_mul, act_center, x.balanced hh, zpow_zero, one_smul, one_mul]

abbrev Col (x : Word h) := x.cols → ℂ

def word (x : Word h) : RationalRep (wordCoordinates h) (Col x) :=
  (wordMat x).rep

theorem word_act (x : Word h) (g : GL₂) :
    word x g = Matrix.toLin' (act x g) := rfl

def conjug (x y : Word h) : RationalRep (wordCoordinates h) (RepHom x y) :=
  (wordMat x).matHom (wordMat y) (regularCoord _)

abbrev intertwiner (x y : Word h) := (conjug x y).invariants

theorem mem_intertwiner (x y : Word h) (f : RepHom x y) :
    f ∈ intertwiner x y ↔ Intertwines x y f :=
  (wordMat x).matHom_mem_invariants _ _ f

theorem maps_word (x y : Word h) (f : RepHom x y) :
    (word x).Intertwines (word y) (Matrix.toLin' f) ↔ Intertwines x y f :=
  (wordMat x).maps_matrix (wordMat y) f

def appendEquiv (x y : Word h) : x.cols × y.cols ≃ (x.append y).cols :=
  Fin.appendEquiv x.n y.n

theorem appendEquiv_apply (x y : Word h) (i : x.cols) (j : y.cols) :
    appendEquiv x y (i, j) = Fin.append i j := rfl

theorem act_cat (x y : Word h) (g : GL₂) :
    act (x.append y) g = reindexedKron (appendEquiv x y) (appendEquiv x y) (act x g) (act y g) := by
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := (appendEquiv x y).surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := (appendEquiv x y).surjective j
  rw [reindexedKron_apply, appendEquiv_apply, appendEquiv_apply]
  erw [act_eq_kron, kron_apply, act_eq_kron, act_eq_kron, kron_apply, kron_apply]
  change (∏ a : Fin (x.n + y.n), letter (Fin.append x.sign y.sign a) g
    (Fin.append i k a) (Fin.append j l a)) = _
  simp [Fin.prod_univ_add]

theorem maps_fuse_word (x y : Word h) :
    ((word x).tensor (word y)).Intertwines (word (x.append y))
      (fuse (appendEquiv x y)).toLinearMap :=
  maps_fuse _ (wordMat x) (wordMat y) (wordMat (x.append y)) (act_cat x y)

/-- Tensor of matrices on words. -/
def wordReindexedKron {x y x' y' : Word h} (f : RepHom x x') (g : RepHom y y') :
    RepHom (x.append y) (x'.append y') :=
  reindexedKron (appendEquiv x' y') (appendEquiv x y) f g

theorem wordReindexedKron_apply {x y x' y' : Word h} (f : RepHom x x') (g : RepHom y y')
    (i : x'.cols) (k : y'.cols) (j : x.cols) (l : y.cols) :
    wordReindexedKron f g (Fin.append i k) (Fin.append j l) = f i j * g k l :=
  reindexedKron_apply (appendEquiv x' y') (appendEquiv x y) f g (i, k) (j, l)

theorem act_blank (g : GL₂) : act (Word.nil (h := h)) g = 1 := by
  ext i j
  rw [act, Matrix.of_apply, Matrix.one_apply]
  have : IsEmpty (Fin (Word.nil (h := h)).n) := Fin.isEmpty'
  rw [ite_eq_left (Subsingleton.elim i j)]
  exact Finset.prod_of_isEmpty _

def dual (x : Word h) : Word h where
  n := x.n
  sign a := !(x.sign a)
  balanced hh := by
    change ∑ a, chargeSign (!(x.sign a)) = _
    have e (b : Bool) : chargeSign (!b) = - chargeSign b := by cases b <;> rfl
    simp only [e, Finset.sum_neg_distrib]
    change -x.weight = _
    rw [x.balanced hh, neg_zero]

theorem act_dual (x : Word h) (g : GL₂) :
    act (dual x) g = (act x g⁻¹).transpose := by
  ext i j
  erw [Matrix.transpose_apply, act_eq_kron, act_eq_kron, kron_apply, kron_apply]
  apply Finset.prod_congr rfl
  intro a _
  change letter (!(x.sign a)) g _ _ = _
  cases x.sign a <;> rfl

theorem trace_letter_torus (b : Bool) (t : ℂˣ) :
    (letter b (torus t)).trace = t + (t : ℂ)⁻¹ := by
  cases b
  · change ((torus t)⁻¹.val.transpose).trace = _
    rw [← map_inv, torus_val]
    simp [Matrix.trace_diagonal, Fin.sum_univ_two, add_comm]
  · simp [letter, Matrix.trace_diagonal, Fin.sum_univ_two]

theorem trace_act (x : Word h) (z t : ℂˣ) :
    (act x (center z * torus t)).trace =
      (z : ℂ)^x.weight * ((t : ℂ)+(t : ℂ)⁻¹)^x.n := by
  rw [act_mul, act_center, smul_mul_assoc, one_mul, Matrix.trace_smul,
    act_eq_kron, trace_kron]
  simp [trace_letter_torus]

theorem trace_act_inv (x : Word h) (z t : ℂˣ) :
    (act x (center z * torus t)⁻¹).trace =
      (z : ℂ)^(-x.weight) * ((t : ℂ)+(t : ℂ)⁻¹)^x.n := by
  rw [center_comm, mul_inv_rev, ← map_inv, ← map_inv, trace_act]
  simp [add_comm]

theorem char_word (x : Word h) (z t : ℂˣ) :
    (word x).char (center z * torus t) =
      (z : ℂ)^x.weight * ((t : ℂ)+(t : ℂ)⁻¹)^x.n :=
  ((wordMat x).char_rep _).trans (trace_act x z t)

theorem char_conjug (x y : Word h) (z t : ℂˣ) :
    (conjug x y).char (center z * torus t) =
      (z : ℂ)^(y.weight - x.weight) * ((t : ℂ)+(t : ℂ)⁻¹)^(x.n+y.n) := by
  rw [conjug, MatrixRep.char_matHom]
  change (act x _).trace * (act y _).trace = _
  rw [trace_act_inv, trace_act, sub_eq_add_neg, zpow_add₀ z.ne_zero, pow_add]
  ring

theorem exists_delta (x : Word h) :
    ∃ k : ℕ, x.weight = x.n - 2*(k : ℤ) := by
  let f := fun i => if x.sign i then 0 else (1 : ℕ)
  refine ⟨∑ i, f i, ?_⟩
  have e (i) : chargeSign (x.sign i) = 1 - 2*(f i : ℤ) := by
    simp only [chargeSign, f]; split <;> rfl
  simp [Signs.weight, e, Finset.sum_sub_distrib, Finset.mul_sum]

theorem finrank_intertwiner_eq (x y : Word h) (e : x.weight = y.weight)
    (m : ℕ) (hm : x.n + y.n = 2*m) :
    finrank ℂ (intertwiner x y) = (2*m).choose m - (2*m).choose (m+1) := by
  apply Nat.cast_injective (R := ℂ)
  rw [← extract_invariants, extract_power _ _ _ _ (char_conjug x y), ite_eq_left, hm,
    coeffDifference_power _ _ m (by simp)]
  simp [HighestWeight.centralWeight, e]

theorem finrank_intertwiner_ne (x y : Word h) (e : x.weight ≠ y.weight) :
    finrank ℂ (intertwiner x y) = 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [← extract_invariants, extract_power _ _ _ _ (char_conjug x y), ite_eq_right,
    Nat.cast_zero]
  change ¬ (0 : ℤ) = _
  omega

theorem even_of_weight (x y : Word h) (e : x.weight = y.weight) :
    Even (x.n + y.n) := by
  obtain ⟨a, ha⟩ := exists_delta x
  obtain ⟨b, hb⟩ := exists_delta y
  exact ⟨(x.n + y.n)/2, by omega⟩

theorem multiplicity_word (x : Word h) (s : Label (h = .lifted))
    (e : s.val.centralWeight = x.weight)
    (m : ℕ) (hm : 2*m = x.n + s.val.degree) :
    finrank ℂ ((simple s).hom (word x)) = x.n.choose m - x.n.choose (m+1) := by
  apply Nat.cast_injective (R := ℂ)
  rw [← extract_char, extract_power _ _ _ _ (char_word x), ite_eq_left e,
    coeffDifference_power _ _ m hm]

theorem summand_word (x : Word h) (s : Label (h = .lifted))
    (e : s.val.centralWeight = x.weight) (hn : s.val.degree ≤ x.n) :
    ∃ i j, (simple s).Intertwines (word x) i ∧ (word x).Intertwines (simple s) j ∧
      j ∘ₗ i = LinearMap.id := by
  obtain ⟨a, ha⟩ := exists_delta x
  unfold HighestWeight.centralWeight at e
  let m := (x.n + s.val.degree) / 2
  apply simple_summand
  rw [extract_char, multiplicity_word _ _ e m (by omega)]
  exact Nat.cast_ne_zero.mpr (by have := ballot_pos x.n m (by omega) (by omega); omega)

theorem exists_word_bits (a b : ℕ) (hh : h = .lifted → a = b) :
    ∃ x : Word h, x.weight = (a : ℤ) - b ∧ x.n = a+b := by
  let w : Signs := ⟨a+b, Fin.append (fun _ => true) (fun _ => false)⟩
  have hw : w.weight = (a : ℤ)-b := by
    change (∑ i : Fin (a+b),
      chargeSign (Fin.append (m := a) (fun _ => true) (fun _ => false) i)) = _
    simp [Fin.sum_univ_add, chargeSign, sub_eq_add_neg]
  exact ⟨⟨w, fun e => hw.trans (by rw [hh e, sub_self])⟩, hw, rfl⟩

/-- All simples occur in words. -/
theorem word_generator (s : Label (h = .lifted)) :
    ∃ (x : Word h), ∃ i j, (simple s).Intertwines (word x) i ∧
      (word x).Intertwines (simple s) j ∧ j ∘ₗ i = LinearMap.id := by
  obtain ⟨x, hx, hn⟩ := exists_word_bits (h := h) (s.val.degree + s.val.centralWeight.toNat)
    (s.val.degree + (-s.val.centralWeight).toNat) (fun e => by rw [s.property e]; simp)
  exact ⟨x, summand_word x s (by omega) (by omega)⟩

theorem coeff_word_span (h : PhaseMode) :
    (wordCoordinates h).toSubmodule =
      Submodule.span ℂ {f | ∃ (x : Word h) (i j : x.cols), f = fun g => act x g i j} := by
  apply le_antisymm
  · refine (weyl (h = .lifted)).spans.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨s, i, j⟩, rfl⟩
    obtain ⟨x, u, v, hu, _, e⟩ := word_generator s

    let U := LinearMap.toMatrix' u
    let V := LinearMap.toMatrix' v
    have eu : Matrix.toLin' U = u := Matrix.toLin'_toMatrix' u
    have ev : Matrix.toLin' V = v := Matrix.toLin'_toMatrix' v
    have eq (g : G) :
        ((weyl (h = .lifted)).reps s).m g = V * (act x g * U) := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, eu, ev, ← word_act]
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hu]
      exact (LinearMap.congr_fun e (simple s g z)).symm

    have ee : coeffs (weyl (h = .lifted)).reps ⟨s, i, j⟩ =
        ∑ a, ∑ b, (V i a * U b j) • (fun g => act x g a b) := by
      ext g
      change ((weyl (h = .lifted)).reps s).m g i j = _
      rw [eq]
      simp only [Matrix.mul_apply, Finset.sum_apply, Finset.mul_sum,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [ee]
    change _ ∈ Submodule.span ℂ _
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, a, b, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨x, i, j, rfl⟩
    exact (wordMat x).regular i j

end

end OAI.RepresentationTheory.Algebraic
