module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowTests
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations

/-! # Arithmetic validity of row tests (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Classical Function

variable {X Y Z Q : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q]
  {μ : Places.Law} {d e c : ℝ}

/-! ## Some padding lemmas for height

For local use we fix classical decidable equality on the column index type
when reading `MatrixHeight.MeanBound`.
-/

def HeightBound (μ : Places.Law) (c : ℝ) (A : Matrix X Y ℂ) : Prop :=
  MatrixHeight.MeanBound μ c A

namespace HeightBound

variable {A : Matrix X Y ℂ} {b : ℝ}

lemma iff [i : DecidableEq Y] : HeightBound μ c A ↔ MatrixHeight.MeanBound μ c A := by
  unfold HeightBound
  apply Iff.of_eq
  congr!

lemma neg (h : HeightBound μ c A) : HeightBound μ c (-A) := MatrixHeight.MeanBound.neg h
lemma add {B : Matrix X Y ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (A+B) := MatrixHeight.MeanBound.add h k
lemma mul {B : Matrix Y Z ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (c+b) (A*B) := MatrixHeight.MeanBound.mul h k
lemma submatrix (h : HeightBound μ c A) {f : Z → X} {g : Q → Y}
    (hf : Injective f) (hg : Injective g) :
    HeightBound μ c (A.submatrix f g) := MatrixHeight.MeanBound.submatrix h hf hg
lemma one [DecidableEq Y] : HeightBound μ 0 (1 : Matrix Y Y ℂ) := iff.mpr MatrixHeight.MeanBound.one

lemma pad {B : Matrix X Q ℂ} {f : Y → Q} (h : HeightBound μ c A)
    (hf : Injective f) (hy : ∀ x y, B x (f y) = A x y)
    (hz : ∀ x z, z ∉ Set.range f → B x z = 0) : HeightBound μ c B := by
  have e : A * (1 : Matrix Q Q ℂ).submatrix f id = B := by
    ext x z
    simp only [mul_apply, submatrix_apply, one_apply, id]
    by_cases hr : z ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hr
      simp [hf.eq_iff, hy]
    · simp [show ∀ y, f y ≠ z from fun y h => hr ⟨y,h⟩, hz x z hr]
  simpa only [add_zero, e] using h.mul (one.submatrix hf injective_id)

lemma rows {B : Matrix Z Y ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (fromRows A B) := by
  let u := (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ)
  rw [show fromRows A B =
      u.submatrix id Sum.inl * A + u.submatrix id Sum.inr * B from by
    ext (i|i) j <;> simp [u,mul_apply,one_apply]]
  simpa only [zero_add] using
    ((one.submatrix injective_id Sum.inl_injective).mul h).add
      ((one.submatrix injective_id Sum.inr_injective).mul k)

lemma cols {B : Matrix X Z ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (fromCols A B) := by
  let u := (1 : Matrix (Y ⊕ Z) (Y ⊕ Z) ℂ)
  rw [show fromCols A B =
      A * u.submatrix Sum.inl id + B * u.submatrix Sum.inr id from by
    ext i (j|j) <;> simp [u,mul_apply,one_apply]]
  simpa only [add_zero] using
    (h.mul (one.submatrix Sum.inl_injective injective_id)).add
      (k.mul (one.submatrix Sum.inr_injective injective_id))

lemma blocks {B : Matrix Z Q ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (fromBlocks A 0 0 B) := by
  rw [show fromBlocks A 0 0 B = fromRows (fromCols A 0) (fromCols 0 B) by
    ext (i|i) (j|j) <;> rfl]
  apply rows
  · exact h.pad Sum.inl_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; exact (hj ⟨_,rfl⟩).elim; rfl)
  · exact k.pad Sum.inr_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; rfl; exact (hj ⟨_,rfl⟩).elim)

lemma split {R : Bool → Type} [∀ i, Fintype (R i)]
    (M : Matrix (Sigma R) Y ℂ) (h : ∀ i, HeightBound μ c (M.submatrix (Sigma.mk i) id)) :
    HeightBound μ (1+(c+c)) M := by
  let f : Sigma R → R false ⊕ R true
    | ⟨false,x⟩ => .inl x
    | ⟨true,x⟩ => .inr x
  have hf : Injective f := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩ <;> simp [f]
  have k := ((h false).rows (h true)).submatrix hf injective_id
  convert k using 1
  ext ⟨_|_,_⟩ _ <;> rfl

lemma sigma {R : Bool → Type} [∀ i, Fintype (R i)]
    (g : ∀ i, Gen (R i)) (h : ∀ i, HeightBound μ c (g i).mat) :
    HeightBound μ (1+(c+c)) (Gen.sigma g).mat :=
  split _ fun i =>
    (h i).pad (PortLayout.tag_injective (fun i => (g i).portLayout) i)
      (Gen.sigma_mat_tag g i)
      (Gen.sigma_mat_eq_zero g i)

end HeightBound

/-! ## Validity -/

namespace RowTest

/-- Validity of a test with room bound d, price error e and cost c. -/
structure Valid (r : RowTest X) (μ : Places.Law) (d e c : ℝ) : Prop where
  one : 1 ≤ d
  score : r.g.portLayout.net.At 0 r.score
  rad : r.g.portLayout.rad ≤ e
  room : r.HasRoom d
  paid : MatrixHeight.MeanBound μ c r.g.mat
  small (σ) : (r.eval σ).Small e d

lemma Valid.mono {r : RowTest X} (h : r.Valid μ d e c)
    {d' e' c'} (hd : d ≤ d') (he : e ≤ e') (hc : c ≤ c') : r.Valid μ d' e' c' :=
  ⟨h.one.trans hd, h.score, h.rad.trans he, r.hasRoom_mono h.room hd, h.paid.mono hc,
    fun σ => (h.small σ).mono he hd⟩

lemma Valid.e0 {r : RowTest X} (h : r.Valid μ d e c) : 0 ≤ e :=
  r.g.portLayout.rad_nonneg.trans h.rad

lemma Valid.c0 {r : RowTest X} (h : r.Valid μ d e c) : 0 ≤ c := h.paid.nonneg

lemma Valid.rows {r : RowTest X} (h : r.Valid μ d e c) (f : Y → X) (hf : Injective f) :
    (r.rows f hf).Valid μ d e c :=
  ⟨h.one, h.score, h.rad, r.hasRoom_rows f hf h.room, h.paid.submatrix hf injective_id,
    fun σ => (h.small σ).rows f hf⟩

lemma Valid.push {r : RowTest X} (h : r.Valid μ d e c)
    (M : Matrix Y X ℂ) (hM : Surj M) (hf : ∀ σ : Places.Arch, ∀ i j, σ (M i j) = M i j)
    {b} (hm : HeightBound μ b M) :
    (r.push M hM).Valid μ d e (b+c) :=
  ⟨h.one, h.score, h.rad, r.hasRoom_push M hM h.room, hm.mul h.paid,
   fun σ => by rw [r.eval_push _ _ σ (hf σ)]; exact (h.small σ).push M hM⟩

omit [Fintype X] in
lemma ofPort (g : Gen X) :
    g.Small 0 (Fintype.card g.portLayout.port) := by
  have h := (Gen.Small.pulse g.portLayout.net).push g.mat g.surj
  have e : (Gen.pulse g.portLayout.net).push g.mat g.surj = g := by
    cases g
    simp only [Gen.push, Gen.pulse, Matrix.mul_one]
  rwa [e] at h

lemma valid_port (r : RowTest X) (score : r.g.portLayout.net.At 0 r.score)
    (hp : HeightBound μ c r.g.mat) :
    r.Valid μ (Fintype.card r.g.portLayout.port) r.g.portLayout.rad c :=
  ⟨by exact_mod_cast Fintype.card_pos, score, le_rfl, r.hasRoom_port, hp,
    fun _ => (ofPort (r.eval _)).mono r.g.portLayout.rad_nonneg le_rfl⟩

/-- Overhead factor on d for binary combination when at most n sites. -/
def overhead (n : ℕ) : ℝ := 2 + 2^(2*n)

lemma overhead_two (n : ℕ) : 2 ≤ overhead n :=
  le_add_of_nonneg_right (pow_nonneg zero_le_two _)

lemma sites_sigma {R : Bool → Type} (rs : ∀ i, RowTest (R i))
    {n : ℕ} (hn : ∀ i, (rs i).g.portLayout.sites.card ≤ n) :
    (sigma rs).g.portLayout.sites.card ≤ 2*n := by
  apply (Finset.card_le_card (PortLayout.sites_sigma_subset (fun i => (rs i).g.portLayout))).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  simp [two_mul]

lemma valid_sigma {R : Bool → Type} [∀ i, Fintype (R i)] (rs : ∀ i, RowTest (R i))
    (h : ∀ i, (rs i).Valid μ d e c)
    {n : ℕ} (hn : ∀ i, (rs i).g.portLayout.sites.card ≤ n) :
    (sigma rs).Valid μ (overhead n * d) (5*e) (1+(c+c)) := by
  have d0 := zero_le_one.trans (h true).one
  have e0 := (h true).e0
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_two.trans (overhead_two n)) (h true).one,
    at_sigma rs (fun i => (h i).score), ?_, ?_, HeightBound.sigma _ (fun i => (h i).paid), ?_⟩
  · exact (PortLayout.rad_sigma_le _ (fun i => (h i).rad)).trans (by linarith)
  · apply (sigma rs).hasRoom_mono (hasRoom_sigma_bool rs d0 (fun i => (h i).room))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ one_le_two (sites_sigma rs hn)).trans
      (le_add_of_nonneg_left zero_le_two)) d0
  · intro σ
    rw [eval_sigma]
    apply (Gen.Small.sigma (fun i => (h i).small σ) e (fun i => (h i).rad)).mono
    · have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      simp only [Fintype.card_bool, Nat.cast_ofNat]
      nlinarith
    · simpa [two_mul] using mul_le_mul_of_nonneg_right (overhead_two n) d0

end RowTest

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
