module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Compression.Block
public import OAI.NumberTheory.Transcendence.Entropic.P.TV

/-!
# Balanced partitions at conditional entropy rate

Statements for *p-adic Schanuel*. Used with Digit 5 there and 2 in *Arithmetic estimates* Lemma H.4.
All entropy in nats. Classical, purely for metric geometry of the manuscripts.
Credits to manuscripts and earlier developments.
See also PeriodRelations D, OAI.NumberTheory.Transcendence D and priors on Shannon; avg proof step as in
`PeriodBounds.shannon_prod`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins

open Filter Topology Real Compression OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Alphabet

variable [Digit] {X Y Z T : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [Alphabet T]

/-- A balanced reading: pushforward uniform on its alphabet. -/
def Fair (f : X → Y) : Prop := (unif X).map f = unif Y

/-- Total variation from uniform. -/
def error (f : X → Y) : ℝ := ((unif X).map f).TV (unif Y)

lemma error_nonneg (f : X → Y) : 0 ≤ error f := Law.TV_nonneg ..

/-- Fraction of labels. -/
def changed {U : Type} (f g : X → U) : ℝ := (unif X).prob fun x => f x ≠ g x

abbrev Str (X : Type) (b : ℕ) := Compression.Word X b

/-- Output alphabet at rate r. -/
abbrev Out (r : ℝ) (b : ℕ) :=
  Fin (Digit.val ^ ⌊(b * r) / log (Digit.val : ℝ)⌋₊)

abbrev Parts (Y : Type) (r : ℝ) :=
  ∀ b : ℕ, Str Y b → Out r b

variable {r : ℝ}

def shorter (f : X → Y) (a : Parts Y r) (b : ℕ) :
    Str X b → Out r b := a b ∘ words f b

def Good (f : X → Y) (g : X → Z) (a : Parts Y r) : Prop :=
  Tendsto (fun b => error (fun x => (shorter f a b x, words g b x)))
    atTop (𝓝 0)

structure Marginal (f : X → Y) (g : X → Z) (a : Parts Y r) : Prop where
  good : Good f g a
  fair : ∀ b, Fair (a b)
  shortFair : ∀ b, Fair (shorter f a b)

/-- Exact pairwise correction, including with any further balanced coarsening
(e.g. the other reading's bins). -/
def Pairwise (f : X → Y) (g : X → Z) (a : Parts Y r) : Prop :=
  ∃ σ : ∀ b, Equiv.Perm (Str X b),
    Tendsto (fun b => changed (σ b) id) atTop (𝓝 0) ∧
    (∀ b, Fair (fun x => (shorter f a b (σ b x), words g b x))) ∧
    ∀ b {T : Type} [Alphabet T] (h : Str Z b → T), Fair h →
      Fair (fun x => (shorter f a b (σ b x), h (words g b x))) ∧
      error (fun x => (shorter f a b x, h (words g b x))) ≤ changed (σ b) id

structure Result (f : X → Y) (g : X → Z) (r : ℝ) : Prop where
  entropy : r + shannon g ≤ shannon (fun x => (f x, g x))
  dvd : ∀ b, Nat.card (Out r b) ∣ Nat.card (Str Y b)
  dvd_pair : ∀ b, Nat.card (Out r b) * Nat.card (Str Z b) ∣ Nat.card (Str X b)
  rate : Tendsto (fun b => width (Out r b) / b) atTop (𝓝 r)
  singleton : r = 0 → ∀ b, Nat.card (Out r b) = 1
  exists_marginal : ∃ a : Parts Y r, Marginal f g a
  to_marginal : ∀ a : Parts Y r, Good f g a →
    ∃ a' : Parts Y r, Marginal f g a' ∧
      Tendsto (fun b => changed (a b) (a' b)) atTop (𝓝 0) ∧
      Tendsto (fun b => changed (shorter f a b) (shorter f a' b)) atTop (𝓝 0)
  pairwise : ∀ a : Parts Y r, Marginal f g a → Pairwise f g a

/-- Conditional binning, including divisibilities and exact rebalancings. -/
def Claims : Prop :=
  ∀ [Digit] {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]
    {f : X → Y} {g : X → Z}, Fair f → Fair g →
    ∀ {r : ℝ}, r = 0 ∨ (0 < r ∧ r < (unif X).CE f g) → Result f g r

/-! ### Fair pointers -/

variable {f : X → Y}

lemma fair_iff :
    Fair f ↔ ∀ y, Nat.card {x // f x = y} * Nat.card Y = Nat.card X := by
  have hx := Alphabet.card_pos X
  have hy := Alphabet.card_pos Y
  have (y : Y) :
      (((unif X).map f).weight y = (unif Y).weight y) ↔
        Nat.card {x // f x = y} * Nat.card Y = Nat.card X := by
    rw [weight_map_unif, weight_unif, ← one_div,
      div_eq_div_iff (by positivity) (by positivity), one_mul]
    exact_mod_cast Iff.rfl
  exact ⟨fun h y => (this y).mp (by rw [h]), fun h => Law.ext fun y => (this y).mpr (h y)⟩

lemma fair_id : Fair (id : X → X) := Law.map_id _

lemma fair_fst : Fair (Prod.fst : X × Y → X) := by
  rw [Fair, unif_prod, Law.map_fst_prod]

lemma fair_snd : Fair (Prod.snd : X × Y → Y) := by
  rw [Fair, unif_prod, Law.map_snd_prod]

lemma fair_equiv (e : X ≃ Y) : Fair e := map_unif e

lemma Fair.comp {g : Y → Z} (hg : Fair g) (hf : Fair f) :
    Fair (fun x => g (f x)) := by
  rw [Fair, ← Law.map_map, hf, hg]

lemma Fair.words (hf : Fair f) (b : ℕ) : Fair (words f b) := by
  rw [Fair, map_words, hf, unif_word]

lemma Fair.shannon (hf : Fair f) : shannon f = width Y := by
  rw [PeriodBounds.shannon, Law.H, hf, ent_unif]

lemma Fair.prod {g : Z → T} (hf : Fair f) (hg : Fair g) :
    Fair (Prod.map f g) := by
  rw [Fair, unif_prod, unif_prod, ← hf, ← hg]
  exact Law.ext_avg fun _ => by simp only [Law.avg_map, Law.avg_prod]; rfl

lemma Fair.split (hf : Fair f) :
    ∃ (A : Type) (e : X ≃ Y × A), Alphabet A ∧ ∀ x, (e x).1 = f x := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Y)
  let A := {x // f x = z}
  have m (y : Y) := fair_iff.mp hf y
  have k (y : Y) : Nonempty ({x // f x = y} ≃ A) :=
    Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_right (Alphabet.card_pos Y)
      ((m y).trans (m z).symm))
  refine ⟨A, (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight (fun y => (k y).some)).trans (Equiv.sigmaEquivProd Y A)),
    Alphabet.of_dvd (Y := X) ⟨_,(m z).symm⟩, fun _ => rfl⟩

lemma exists_fair (h : Nat.card Y ∣ Nat.card X) : ∃ f : X → Y, Fair f := by
  obtain ⟨r,e⟩ := h
  let : Alphabet (Fin r) :=
    Alphabet.of_dvd (Y := X) (by rw [e, Nat.card_fin]; exact dvd_mul_left ..)
  obtain ⟨p⟩ := Finite.card_eq.mp
    (show Nat.card X = Nat.card (Y × Fin r) by rw [Nat.card_prod, Nat.card_fin, e])
  exact ⟨_,fair_fst.comp (fair_equiv p)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins
