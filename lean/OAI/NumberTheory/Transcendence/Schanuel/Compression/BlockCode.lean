module

public import OAI.NumberTheory.Transcendence.Schanuel.Compression.Packing

/-!
# Balanced coding: blocks

Finite versions are in Pack. We now apply them to word blocks, indexed by n,
inflating X to X^n and a statistic f on X to its letterwise version on X^n.
A good code (`Code`) is a balanced partition whose rate tends to Shannon
and whose error tends to zero: outside a vanishing fraction of the cells,
the word of statistics is constant within the cell.

We prove existence (LLN); products of good codes are good; and compatibility
of any two good codes of nested statistics, via a third common refinement of
the same asymptotic rate as the finer, modulo relabelings moving a vanishing
fraction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Compression

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open Filter
open scoped Alphabet Topology

variable {X Y A B : Type} [Alphabet X]

abbrev Word (X : Type) (n : ℕ) := Fin n → X

def words (f : X → A) (n : ℕ) : Word X n → Word A n := fun x => f ∘ x

omit [Alphabet X] in
lemma words_mono {f : X → A} {g : X → B} (h : Refines f g) (n : ℕ) :
    Refines (words f n) (words g n) :=
  fun _ _ e => funext fun i => h (congrFun e i)

lemma width_word (X : Type) (n : ℕ) :
    width (Word X n) = n * width X := by
  rw [width, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]
  rfl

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

lemma iid_second (μ : Law A) (φ : A → ℝ) (h : μ.avg φ = 0) (n : ℕ) :
    (μ.iid n).avg (fun x => (∑ i, φ (x i))^2) = n * μ.avg (fun a => (φ a)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Law.avg_iid_succ]
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq, Law.avg_add,
      Law.avg_const, Law.avg_const_mul]
    rw [ih, Law.avg_mul_const, Law.avg_const_mul, h]
    push_cast
    ring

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

lemma tendsto_slope (a : ℝ) : Tendsto (fun n : ℕ => n * a / (n : ℝ)) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

/-! ## Codes -/

def wordCongr (e : Y ≃ X) (n : ℕ) : Word Y n ≃ Word X n :=
  (Equiv.refl _).arrowCongr e

def wordProd (X Y : Type) (n : ℕ) : Word (X × Y) n ≃ Word X n × Word Y n :=
  Equiv.arrowProdEquivProdArrow _ _ _

/-- Scale specification: a blocklength tending to infinity. -/
structure Scale (ι : Type) where
  base : Filter ι
  length : ι → ℕ
  large : Tendsto length base atTop

variable {ι : Type} (S : Scale ι)

lemma Scale.slope (a : ℝ) :
    Tendsto (fun i => S.length i * a / S.length i) S.base (𝓝 a) :=
  (tendsto_slope _).comp S.large

abbrev Cuts (S : Scale ι) (X : Type) := ∀ i, Cut (Word X (S.length i))

variable {S}

def Rate (P : Cuts S X) (r : ℝ) : Prop :=
  Tendsto (fun i => width (P i).K / S.length i) S.base (𝓝 r)

structure Code (P : Cuts S X) (f : X → A) : Prop where
  rate : Rate P (shannon f)
  error : Tendsto (fun i => (P i).error (words f (S.length i))) S.base (𝓝 0)

private lemma compress_words {Ω : ι → Type} (f : ∀ i, Word X (S.length i) → Ω i)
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
  · have bound := (hs.add root).add one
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

lemma Code.error_cost (p : Code P f) :
    Tendsto (fun i => (P i).error (words f (S.length i)) * width (Word X (S.length i)) /
      S.length i) S.base (𝓝 0) := by
  simpa only [width_word, mul_div_assoc, zero_mul] using p.error.mul (S.slope (width X))

lemma compatible (p : Code P f) (q : Code Q g) (h : Refines f g) :
    ∃ D, Rate D (shannon f) ∧ Nested D P ∧ Nested D Q := by
  let z := fun i => (P i).key ⊔ᵣ (Q i).key
  let r := fun i => max (width (P i).K) (width (Q i).K)
  have hl : Tendsto (fun i => loss (z i) (r i) / S.length i) S.base (𝓝 0) := by
    have l := (p.error_cost.add q.error_cost).add
      (Filter.Tendsto.sub q.rate (S.slope (shannon g)))
    rw [add_zero, sub_self, add_zero] at l
    refine squeeze_zero (fun i => div_nonneg (loss_nonneg _ _) (Nat.cast_nonneg (S.length i))) ?_ l

    intro i
    rw [← shannon_words, ← sub_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right ((P i).loss_joint (Q i) (words_mono h (S.length i)))
      (Nat.cast_nonneg (S.length i))
  have hs := Tendsto.max p.rate q.rate
  simp_rw [max_div_div_right (Nat.cast_nonneg _), max_eq_left (shannon_mono h)] at hs
  obtain ⟨D,rate,err,size⟩ := compress_words z r (shannon f)
    (fun i => le_max_of_le_left (width_nonneg _))
    (fun i => max_le (P i).width_key_le (Q i).width_key_le)
    hl hs
  refine ⟨D,rate,?_,?_⟩
  · refine nested_of_error ?_ (fun i => le_trans (le_max_left ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .fst) err
  · refine nested_of_error ?_ (fun i => le_trans (le_max_right ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .snd) err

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

/-! ## Auxiliary: changes of cold coordinates -/

lemma fiberwise {C : Type} (e : (A × B) ≃ (A × C)) (h : ∀ x, (e x).1 = x.1) :
    ∃ f, e = Equiv.prodCongrRight f := by
  have h' (y) : (e.symm y).1 = y.1 := by rw [← h, e.apply_symm_apply]
  let f (a : A) : B ≃ C := {
    toFun b := (e (a,b)).2
    invFun c := (e.symm (a,c)).2
    left_inv b := by
      dsimp
      rw [show (a,(e (a,b)).2) = e (a,b) from Prod.ext (h (a,b)).symm rfl]
      simp
    right_inv c := by
      dsimp
      rw [show (a,(e.symm (a,c)).2) = e.symm (a,c) from Prod.ext (h' (a,c)).symm rfl]
      simp
  }
  exact ⟨f, Equiv.ext fun x => Prod.ext (h x) rfl⟩

lemma byKey_tail {C : Type} [Nonempty A] (e : (A × B) ≃ (A × C))
    (h : ∀ x, (e x).1 = x.1) :
    ∃ f d, e = (byKey f).trans ((Equiv.refl A).prodCongr d) := by
  obtain ⟨g,rfl⟩ := fiberwise e h
  let d := g Classical.ofNonempty
  refine ⟨fun a => (g a).trans d.symm, d, ?_⟩
  ext <;> simp

end OAI.NumberTheory.Transcendence.Schanuel.Compression
