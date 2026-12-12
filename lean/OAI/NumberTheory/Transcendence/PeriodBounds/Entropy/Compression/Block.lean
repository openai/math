module

public import OAI.NumberTheory.Transcendence.Schanuel.Compression.BlockCode
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Compression.Pack

/-!
# Balanced coding: blocks

Finite versions are in Pack. We now apply them to word blocks, indexed by n,
inflating X to X^n and a statistic f on X to its letterwise version on X^n.
A good code (`Code`) is a balanced partition whose rate tends to Shannon
and whose error tends to zero: outside a vanishing fraction of the cells,
the word of statistics is constant within the cell.

We prove existence; product and nesting lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Compression

variable [Digit]

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open Filter
open scoped Alphabet Topology

variable {X Y A B : Type} [Alphabet X]

export OAI.NumberTheory.Transcendence.Schanuel.Compression
  (Word words words_mono width_word iid_second tendsto_slope wordCongr wordProd Scale fiberwise byKey_tail)

lemma unif_word (X : Type) [Alphabet X] (n : ℕ) :
    unif (Word X n) = (unif X).iid n :=
  Law.ext fun x => by simp [Word, Nat.card_fun]

lemma map_words (f : X → A) (n : ℕ) :
    (unif (Word X n)).map (words f n) = ((unif X).map f).iid n := by
  rw [unif_word, Law.iid_map]
  rfl

lemma shannon_words (f : X → A) (n : ℕ) :
    shannon (words f n) = n * shannon f := by
  rw [shannon, Law.H, map_words, Law.ent_iid]
  rfl

lemma info_words (f : X → A) (n : ℕ) (x : Word X n) :
    info (words f n) x = ∑ i, info f (x i) := by
  rw [info, map_words, Law.weight_iid, Real.log_prod, ← Finset.sum_neg_distrib]
  · rfl
  · exact fun i _ => (Law.map_pos _ _ (mem_supp_unif (x i))).ne'

lemma loss_words_sq (f : X → A) (n : ℕ) :
    (loss (words f n) (n * shannon f))^2 ≤
      n * (unif X).avg (fun a => (info f a - shannon f)^2) := by
  have := iid_second (unif X) (fun a => info f a - shannon f)
    (by rw [Law.avg_sub, Law.avg_const, avg_info, sub_self]) n
  refine (Law.sq_avg_le _ _).trans_eq ?_
  rw [← this, unif_word]
  simp [info_words, Finset.sum_sub_distrib]

lemma loss_words (f : X → A) :
    Tendsto (fun n => loss (words f n) (n * shannon f) / n) atTop (𝓝 0) := by
  let c := (unif X).avg (fun a => (info f a - shannon f)^2)
  have h := (tendsto_const_div_atTop_nhds_zero_nat c).sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero (fun n => div_nonneg (loss_nonneg _ _) (Nat.cast_nonneg n)) ?_ h
  intro n
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]

  refine (div_le_div_of_nonneg_right (loss_words_sq f n) (sq_nonneg _)).trans_eq ?_
  change (n : ℝ) * c / _ = _
  by_cases h : (n : ℝ) = 0
  · simp [h]
  · rw [pow_two, mul_div_mul_left _ _ h]

variable {ι : Type}

abbrev Cuts (S : Scale ι) (X : Type) := ∀ i, Cut (Word X (S.length i))

variable {S : Scale ι}

def Rate (P : Cuts S X) (r : ℝ) : Prop :=
  Tendsto (fun i => width (P i).K / S.length i) S.base (𝓝 r)

structure Code (P : Cuts S X) (f : X → A) : Prop where
  rate : Rate P (shannon f)
  error : Tendsto (fun i => (P i).error (words f (S.length i))) S.base (𝓝 0)

lemma compress_words {Ω : ι → Type} (f : ∀ i, Word X (S.length i) → Ω i)
    (r : ι → ℝ) (s : ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hx : ∀ i, r i ≤ width (Word X (S.length i)))
    (hl : Tendsto (fun i => loss (f i) (r i) / S.length i) S.base (𝓝 0))
    (hs : Tendsto (fun i => r i / S.length i) S.base (𝓝 s)) :
    ∃ P : Cuts S X, Rate P s ∧
      Tendsto (fun i => (P i).error (f i)) S.base (𝓝 0) ∧
      ∀ i, r i ≤ width (P i).K := by
  choose P low err high using fun i => compress (f i) (r i) (hr i) (hx i) (S.length i)
  have one : Tendsto (fun i => (1:ℝ) / S.length i) S.base (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp S.large
  have root := (hl.add one).sqrt
  simp_rw [← add_div, add_zero, Real.sqrt_zero] at root
  refine ⟨P, ?_, ?_, low⟩
  · have bound := (hs.add root).add
        ((tendsto_const_div_atTop_nhds_zero_nat (Real.log Digit.val)).comp S.large)
    rw [add_zero, add_zero] at bound
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs bound
      (fun i => div_le_div_of_nonneg_right (low i) (Nat.cast_nonneg _)) high
  · exact squeeze_zero'
      (.of_forall fun _ => Cut.error_nonneg _ _)
      ((S.large.eventually (eventually_gt_atTop (0:ℕ))).mono fun i h => err i h.ne')
      root

lemma exists_code (S : Scale ι) (f : X → A) : ∃ P : Cuts S X, Code P f := by
  obtain ⟨P,h,e,-⟩ := compress_words
    (fun i => words f (S.length i)) (fun i => S.length i * shannon f) (shannon f)
    (fun i => mul_nonneg (Nat.cast_nonneg (S.length i)) (shannon_nonneg _))
    (fun i => by
      rw [width_word]
      exact mul_le_mul_of_nonneg_left (shannon_le_width _) (Nat.cast_nonneg (S.length i)))
    ((loss_words f).comp S.large) (S.slope _)
  exact ⟨P,h,e⟩

/-- Like `Refines`, first (P) refines
second (Q), up to moving a vanishing fraction of inputs. -/
def Nested (P Q : Cuts S X) : Prop :=
  ∃ σ : ∀ i, Equiv.Perm (Word X (S.length i)),
    (∀ i, Refines (P i).key ((Q i).key ∘ σ i)) ∧
    Tendsto (fun i => (unif (Word X (S.length i))).prob (fun x => σ i x ≠ x)) S.base (𝓝 0)

lemma nested_of_error {P Q : Cuts S X}
    (h : Tendsto (fun i => (P i).error (Q i).key) S.base (𝓝 0))
    (hsize : ∀ i, width (Q i).K ≤ width (P i).K) :
    Nested P Q := by
  choose σ hσ small using fun i => (P i).align_small (Q i) (hsize i)
  exact ⟨σ, hσ, squeeze_zero (fun _ => Law.prob_nonneg _ _) small h⟩

variable {P Q : Cuts S X} {f : X → A} {g : X → B}

/-! ## Code operations -/

lemma Code.congr (p : Code P f) (h : Refines f g) (e : shannon f = shannon g) :
    Code P g :=
  ⟨e ▸ p.rate, squeeze_zero
    (fun _ => Cut.error_nonneg _ _) (fun i => (P i).error_mono (words_mono h (S.length i))) p.error⟩

lemma code_id (S : Scale ι) (X : Type) [Alphabet X] :
    Code (S := S) (fun _ => Cut.all _) (id : X → X) where
  rate := by
    unfold Rate
    simpa only [Cut.all, width_word, shannon_id] using S.slope (width X)
  error :=
    tendsto_const_nhds.congr fun _ => ((Cut.all _).error_zero .id).symm

lemma code_const (S : Scale ι) (X : Type) [Alphabet X] (a : A) :
    Code (S := S) (fun _ => Cut.none _) (fun _ : X => a) where
  rate := by
    unfold Rate
    simp only [Cut.none, width_subsingleton Unit, zero_div, shannon_const]
    exact tendsto_const_nhds
  error := by
    refine tendsto_const_nhds.congr fun _ => (Cut.error_zero _ ?_).symm
    exact Refines.const

def Cuts.pre (P : Cuts S X) (e : Y ≃ X) : Cuts S Y :=
  fun i => (P i).pre (wordCongr e (S.length i))

def Cuts.prod (P : Cuts S X) (R : Cuts S Y) : Cuts S (X × Y) :=
  fun i => ((P i).prod (R i)).pre (wordProd X Y (S.length i))

variable [Alphabet Y]

lemma Code.pre (p : Code P f) (e : Y ≃ X) :
    Code (P.pre e) (f ∘ e) where
  rate := by
    rw [Function.comp_def, shannon_equiv]
    exact p.rate
  error := p.error.congr fun i => ((P i).error_pre (wordCongr e (S.length i)) _).symm

lemma Code.prod (p : Code P f) {R : Cuts S Y} {b : Y → B} (q : Code R b) :
    Code (P.prod R) (Prod.map f b) where
  rate := by
    rw [shannon_prod]
    refine (Tendsto.add p.rate q.rate).congr fun i => ?_
    rw [← add_div, ← width_prod]
    rfl
  error := by
    have h := p.error.add q.error
    rw [add_zero] at h
    refine squeeze_zero (fun _ => Cut.error_nonneg _ _) ?_ h
    intro i
    let z := Prod.map (words f (S.length i)) (words b (S.length i))
    refine le_trans ?_ ((((P i).prod (R i)).error_pre (wordProd X Y (S.length i)) z).le.trans
      ((P i).error_prod ..))
    exact (P.prod R i).error_mono (fun _ _ e => congrArg (wordProd A B (S.length i)).symm e)

def Cuts.renamed (P : Cuts S X) (σ : ∀ i, Equiv.Perm (Word X (S.length i))) : Cuts S X :=
  fun i => (P i).pre (σ i).symm

lemma Code.renamed (p : Code P f) (σ : ∀ i, Equiv.Perm (Word X (S.length i)))
    (h : ∀ i, Refines (words f (S.length i)) (words f (S.length i) ∘ σ i)) :
    Code (P.renamed σ) f where
  rate := p.rate
  error := by
    refine squeeze_zero (fun _ => Cut.error_nonneg _ _) ?_ p.error
    intro i
    refine le_trans ?_ ((P i).error_pre (σ i).symm _).le
    refine Cut.error_mono _ (fun _ _ e => ?_)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h i e

end OAI.NumberTheory.Transcendence.PeriodBounds.Compression
