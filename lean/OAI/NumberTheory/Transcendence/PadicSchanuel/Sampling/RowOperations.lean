module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentRows
import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.HeightBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension

/-!
# Height and dimension bounds for row operations

The height bounds treat global product-formula costs and costs at a
single place. The validity estimates track these costs together with
dimension and error under row, column and block operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation Places Matrix Classical Function
open scoped Kronecker

/-- Evaluate a height bound globally or at one place. -/
inductive HeightScope
  | all (μ : Law)
  | here (v : Place)

variable {J X Y Z Q : Type} [Fintype J] [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q]
  {μ : Law} {v : Place} {d e c : ℝ}

/-- A Laurent matrix satisfies the height bound for the chosen scope. -/
def HasHeightBound (u : HeightScope) (c : ℝ) (A : Matrix X Y (Laurent J)) : Prop :=
  match u with
  | .all μ => Laurent.Paid μ c A
  | .here v => 0 ≤ c ∧ Laurent.Pays v c A

namespace HasHeightBound

variable {u : HeightScope} {A : Matrix X Y (Laurent J)} {b : ℝ}

lemma all [DecidableEq Y] : HasHeightBound (.all μ) c A ↔ Laurent.Paid μ c A := by
  unfold HasHeightBound
  dsimp only
  apply Iff.of_eq
  congr!

lemma here [DecidableEq Y] : HasHeightBound (.here v) c A ↔ 0 ≤ c ∧ Laurent.Pays v c A := by
  unfold HasHeightBound
  dsimp only
  apply Iff.of_eq
  congr!

lemma nonneg (h : HasHeightBound u c A) : 0 ≤ c := by
  cases u
  · exact Laurent.Paid.nonneg h
  · exact h.1

lemma mono (h : HasHeightBound u c A) (hle : c ≤ b) : HasHeightBound u b A := by
  cases u
  · exact Laurent.Paid.mono h hle
  · exact ⟨h.1.trans hle, h.2.mono hle⟩

lemma neg (h : HasHeightBound u c A) : HasHeightBound u c (-A) := by
  cases u
  · exact Laurent.Paid.neg h
  · exact ⟨h.1, h.2.neg⟩

lemma add {B : Matrix X Y (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (A+B) := by
  cases u
  · exact Laurent.Paid.add h k
  · rename_i v
    have ha : v.a ≤ 1 := by cases v <;> simp
    exact ⟨add_nonneg zero_le_one (add_nonneg h.1 k.1),
      ((h.2.mono (le_add_of_nonneg_right k.1)).add
        (k.2.mono (le_add_of_nonneg_left h.1))).mono (add_le_add_left ha _)⟩

lemma sub {B : Matrix X Y (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul {B : Matrix Y Z (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (c+b) (A*B) := by
  cases u
  · exact Laurent.Paid.mul h k
  · exact ⟨add_nonneg h.1 k.1, h.2.mul k.2⟩

lemma kronecker {B : Matrix Z Q (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (c+b) (A ⊗ₖ B) := by
  cases u
  · rw [all]
    exact Laurent.Paid.kronecker h k
  · rw [here]
    exact ⟨add_nonneg h.1 k.1, h.2.kronecker k.2⟩

lemma submatrix (h : HasHeightBound u c A) {f : Z → X} {g : Q → Y}
    (hf : Injective f) (hg : Injective g) :
    HasHeightBound u c (A.submatrix f g) := by
  cases u
  · exact Laurent.Paid.submatrix h hf hg
  · exact ⟨h.1, h.2.submatrix hf hg⟩

lemma one [DecidableEq Y] : HasHeightBound u 0 (1 : Matrix Y Y (Laurent J)) := by
  cases u
  · exact all.mpr Laurent.Paid.one
  · exact here.mpr ⟨le_rfl, Laurent.Pays.one⟩

lemma zero : HasHeightBound u 0 (0 : Matrix X Y (Laurent J)) := by
  cases u
  · exact Laurent.Paid.zero
  · exact ⟨le_rfl, Laurent.Pays.zero⟩

lemma shift (h : HasHeightBound u c A) (a : J → ℤ) :
    HasHeightBound u c ((AddMonoidAlgebra.single a 1 : Laurent J) • A) := by
  cases u
  · exact Laurent.Paid.shift h a
  · exact ⟨h.1, h.2.shift a⟩

lemma pad {B : Matrix X Q (Laurent J)} {f : Y → Q} (h : HasHeightBound u c A)
    (hf : Injective f) (hy : ∀ x y, B x (f y) = A x y)
    (hz : ∀ x z, z ∉ Set.range f → B x z = 0) : HasHeightBound u c B := by
  have e : A * (1 : Matrix Q Q (Laurent J)).submatrix f id = B := by
    ext x z
    simp only [mul_apply, submatrix_apply, one_apply, id]
    by_cases hr : z ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hr
      simp [hf.eq_iff, hy]
    · simp [show ∀ y, f y ≠ z from fun y h => hr ⟨y,h⟩, hz x z hr]
  simpa only [add_zero, e] using h.mul (one.submatrix hf injective_id)

lemma rows {B : Matrix Z Y (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (fromRows A B) := by
  let I := (1 : Matrix (X ⊕ Z) (X ⊕ Z) (Laurent J))
  rw [show fromRows A B =
      I.submatrix id Sum.inl * A + I.submatrix id Sum.inr * B from by
    ext (i|i) j <;> simp [I,mul_apply,one_apply]]
  simpa only [zero_add] using
    ((one.submatrix injective_id Sum.inl_injective).mul h).add
      ((one.submatrix injective_id Sum.inr_injective).mul k)

lemma cols {B : Matrix X Z (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (fromCols A B) := by
  let I := (1 : Matrix (Y ⊕ Z) (Y ⊕ Z) (Laurent J))
  rw [show fromCols A B =
      A * I.submatrix Sum.inl id + B * I.submatrix Sum.inr id from by
    ext i (j|j) <;> simp [I,mul_apply,one_apply]]
  simpa only [add_zero] using
    (h.mul (one.submatrix Sum.inl_injective injective_id)).add
      (k.mul (one.submatrix Sum.inr_injective injective_id))

lemma blocks {B : Matrix Z Q (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (fromBlocks A 0 0 B) := by
  rw [show fromBlocks A 0 0 B = fromRows (fromCols A 0) (fromCols 0 B) by
    ext (i|i) (j|j) <;> rfl]
  apply rows
  · exact h.pad Sum.inl_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; exact (hj ⟨_,rfl⟩).elim; rfl)
  · exact k.pad Sum.inr_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; rfl; exact (hj ⟨_,rfl⟩).elim)

lemma split {R : Bool → Type} [∀ i, Fintype (R i)]
    (M : Matrix (Sigma R) Y (Laurent J)) (h : ∀ i, HasHeightBound u c (M.submatrix (Sigma.mk i) id)) :
    HasHeightBound u (1+(c+c)) M := by
  let f : Sigma R → R false ⊕ R true
    | ⟨false,x⟩ => .inl x
    | ⟨true,x⟩ => .inr x
  have hf : Injective f := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩ <;> simp [f]
  have k := ((h false).rows (h true)).submatrix hf injective_id
  convert k using 1
  ext ⟨_|_,_⟩ _ <;> rfl

lemma sigma {R : Bool → Type} [∀ i, Fintype (R i)]
    (g : ∀ i, Row J (R i)) (h : ∀ i, HasHeightBound u c (g i).mat) :
    HasHeightBound u (1+(c+c)) (Row.sigma g).mat :=
  split _ fun i =>
    (h i).pad (PortLayout.tag_injective (fun i => (g i).portLayout) i)
      (Row.sigma_mat_tag g i)
      (Row.sigma_mat_eq_zero g i)

end HasHeightBound

/-! ## Validity -/

namespace Row

lemma Valid.mono {r : Row J X} (h : r.Valid μ d e c)
    {d' e' c'} (hd : d ≤ d') (he : e ≤ e') (hc : c ≤ c') : r.Valid μ d' e' c' :=
  ⟨h.one.trans hd, h.rad.trans he, r.hasRoom_mono h.room hd, h.paid.mono hc,
    fun σ z => (h.small σ z).mono he hd⟩

lemma Valid.e0 {r : Row J X} (h : r.Valid μ d e c) : 0 ≤ e :=
  r.portLayout.rad_nonneg.trans h.rad

lemma Valid.c0 {r : Row J X} (h : r.Valid μ d e c) : 0 ≤ c := h.paid.nonneg

lemma Valid.rows {r : Row J X} (h : r.Valid μ d e c) (f : Y → X) (hf : Injective f) :
    (r.rows f hf).Valid μ d e c :=
  ⟨h.one, h.rad, r.hasRoom_rows f hf h.room, h.paid.submatrix hf injective_id,
    fun σ z => (h.small σ z).rows f hf⟩

lemma Valid.push {r : Row J X} (h : r.Valid μ d e c)
    (M : Matrix Y X (Laurent J)) (hM : Onto M)
    {b} (hm : HasHeightBound (.all μ) b M) :
    (r.push M hM).Valid μ d e (b+c) :=
  ⟨h.one, h.rad, r.hasRoom_push M hM h.room, hm.mul h.paid,
   fun σ z => by rw [r.eval_push _ _ σ z]; exact (h.small σ z).push _ _⟩

lemma valid_port (r : Row J X)
    (hp : HasHeightBound (.all μ) c r.mat) :
    r.Valid μ (Fintype.card r.portLayout.port) r.portLayout.rad c :=
  ⟨by exact_mod_cast Fintype.card_pos, le_rfl, r.hasRoom_port, hp,
    fun _ _ => (ModeTests.RowTest.ofPort (r.eval _ _)).mono r.portLayout.rad_nonneg le_rfl⟩

/-- Overhead factor on d for binary combination when at most n sites. -/
def overhead (n : ℕ) : ℝ := 2 + 2^(2*n)

lemma overhead_two (n : ℕ) : 2 ≤ overhead n :=
  ModeTests.RowTest.overhead_two n

omit [Fintype J] in
lemma sites_sigma {R : Bool → Type} (rs : ∀ i, Row J (R i))
    {n : ℕ} (hn : ∀ i, (rs i).portLayout.sites.card ≤ n) :
    (sigma rs).portLayout.sites.card ≤ 2*n := by
  apply (Finset.card_le_card (PortLayout.sites_sigma_subset (fun i => (rs i).portLayout))).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  simp [two_mul]

lemma valid_sigma {R : Bool → Type} [∀ i, Fintype (R i)] (rs : ∀ i, Row J (R i))
    (h : ∀ i, (rs i).Valid μ d e c)
    {n : ℕ} (hn : ∀ i, (rs i).portLayout.sites.card ≤ n) :
    (sigma rs).Valid μ (overhead n * d) (5*e) (1+(c+c)) := by
  have d0 := zero_le_one.trans (h true).one
  have e0 := (h true).e0
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_two.trans (overhead_two n)) (h true).one,
    ?_, ?_, HasHeightBound.sigma (u := .all μ) rs (fun i => (h i).paid), ?_⟩
  · exact (PortLayout.rad_sigma_le _ (fun i => (h i).rad)).trans (by linarith)
  · apply (sigma rs).hasRoom_mono (hasRoom_sigma_bool rs d0 (fun i => (h i).room))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ one_le_two (sites_sigma rs hn)).trans
      (le_add_of_nonneg_left zero_le_two)) d0
  · intro σ z
    rw [eval_sigma]
    apply (Gen.Small.sigma (fun i => (h i).small σ z) e (fun i => (h i).rad)).mono
    · have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      simp only [Fintype.card_bool, Nat.cast_ofNat]
      nlinarith
    · simpa [two_mul] using mul_le_mul_of_nonneg_right (overhead_two n) d0

lemma Valid.cash {r : Row J X} (h : r.Valid μ d e c) : HasHeightBound (.all μ) c r.mat :=
  h.paid

lemma Valid.card {r : Row J X} (h : r.Valid μ d e c) :
    (Fintype.card X : ℝ) ≤ d :=
  (h.small (.id ℂ) 1).card

lemma Valid.prod {r : Row J X} {s : Row J Y} {d' e' c'}
    (h : r.Valid μ d e c) (k : s.Valid μ d' e' c') :
    (r.prod s).Valid μ (d*d') (e+e') (c+c') :=
  ⟨one_le_mul_of_one_le_of_one_le h.one k.one,
    (PortLayout.rad_prod_le ..).trans (max_le (h.rad.trans (le_add_of_nonneg_right k.e0))
      (k.rad.trans (le_add_of_nonneg_left h.e0))),
    r.hasRoom_prod _ h.room k.room, h.cash.kronecker k.cash,
    fun σ z => by rw [eval_prod]; exact (h.small σ z).prod (k.small σ z)⟩

end Row
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
