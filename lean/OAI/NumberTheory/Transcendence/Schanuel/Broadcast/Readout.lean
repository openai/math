module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Pattern
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Entropy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Presentation

variable {ι : Type} {w : ThermalScale ι}

structure Readout (E : ThermalSystem w) (P : Pattern w) where
  read {X Y : Type} [Alphabet X] (f : X → Y) (b l t : ℝ) : E (P.block X)

  dist_read_read_sq {X Y Z : Type} [Alphabet X] {f : X → Y} {g : X → Z}
    (h : Refines f g)
    {b l t l' t' : ℝ} (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (read f b l t) (read g b l' t') ^ 2 * Real.log P.k =
      (t - t') ^ 2 * shannon g +
      (t - l') ^ 2 * (shannon f - shannon g) +
      (l - l') ^ 2 * (width X - shannon f)

  read_diag {X Y : Type} [Alphabet X] (f : X → Y)
    {b t : ℝ} (ht : b ≤ t) :
    read f b t t = P.ghz E X b t

  read_pair {X Y Z W : Type} [Alphabet X] [Alphabet Z] (f : X → Y) (g : Z → W)
    {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    read (Prod.map f g) b l t =
      run (P.zip X Z) (read f b l t ⊠ read g b l t)

  run_read {X Y Z : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (f : X → Z)
    {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    run (P.embed e) (read f b l t) = read (f ∘ e.symm) b l t

  invariant {X Y : Type} [Alphabet X] (f : X → Y)
    (e : ∀ i, P.block X i ≃ P.block X i)
    (he : ∀ i (x y : P.block X i),
        (∀ j, f (x j) = f (y j)) → ∀ j, f (e i x j) = f (e i y j))
    {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    run (MatrixIso.perm e) (read f b l t) = read f b l t

def ReadoutLaw : Prop :=
  ∀ {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) (P : Pattern w), Nonempty (Readout E P)

namespace Readout

variable {E : ThermalSystem w} {P : Pattern w} (R : Readout E P)
variable {X Y Z : Type} [Alphabet X] {b l s t : ℝ}

lemma dist_read_sq (f : X → Y) (hl : b ≤ l) (hs : l ≤ s) (ht : l ≤ t) :
    dist (R.read f b l s) (R.read f b l t) ^ 2 * Real.log P.k =
      (s - t) ^ 2 * shannon f := by
  rw [R.dist_read_read_sq (.refl f) hl hs hl ht]
  ring

lemma dist_read_ghz_sq (f : X → Y) (hl : b ≤ l) (ht : l ≤ t) (hs : b ≤ s) :
    dist (R.read f b l t) (P.ghz E X b s) ^ 2 * Real.log P.k =
      (t - s) ^ 2 * shannon f + (l - s) ^ 2 * (width X - shannon f) := by
  rw [← R.read_diag f hs, R.dist_read_read_sq (.refl f) hl ht hs le_rfl]
  ring

lemma dist_read_of_refines {f : X → Y} {g : X → Z} (h : Refines f g) (hl : b ≤ l) (ht : l ≤ t) :
    dist (R.read f b l t) (R.read g b l t) ^ 2 * Real.log P.k =
      (t - l) ^ 2 * (shannon f - shannon g) := by
  rw [R.dist_read_read_sq h hl ht hl ht]
  ring

private lemma eq_of_sq {x y : E (P.block X)}
    (h : dist x y ^ 2 * Real.log P.k = 0) : x = y :=
  dist_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right P.log_pos.ne'))

lemma read_id (X : Type) [Alphabet X] (hl : b ≤ l) (ht : l ≤ t) :
    R.read (@id X) b l t = P.ghz E X b t := by
  apply eq_of_sq
  rw [R.dist_read_ghz_sq _ hl ht (hl.trans ht), shannon_id]
  ring

lemma read_const (X : Type) [Alphabet X] (y : Y) (hl : b ≤ l) (ht : l ≤ t) :
    R.read (fun _ : X => y) b l t = P.ghz E X b l := by
  apply eq_of_sq
  rw [R.dist_read_ghz_sq _ hl ht hl, shannon_const]
  ring

lemma read_eq {f : X → Y} {g : X → Z} (h : Refines f g) (k : Refines g f)
    (hl : b ≤ l) (ht : l ≤ t) :
    R.read f b l t = R.read g b l t := by
  apply eq_of_sq
  rw [R.dist_read_of_refines h hl ht, shannon_eq h k, sub_self, mul_zero]

lemma read_snd (X Y : Type) [Alphabet X] [Alphabet Y] (hl : b ≤ l) (ht : l ≤ t) :
    R.read (Prod.snd : X × Y → Y) b l t = run (P.zip X Y) (P.ghz E X b l ⊠ P.ghz E Y b t) := by
  rw [← R.read_const X () hl ht, ← R.read_id Y hl ht, ← R.read_pair _ _ hl ht]
  exact R.read_eq (fun _ _ h => Prod.ext rfl h) (fun _ _ h => congrArg (Prod.snd (α := Unit)) h) hl ht

/-- A displacement bound by conditional data. If feeding `δ` along with `f` recovers
`f ∘ e`, the joint readout is near both the original and transported reading. -/
lemma dist_run_read_sq_le (e : Equiv.Perm X) (f : X → Y) (δ : X → Z)
    (hδ : Refines (fun x => (f x, δ x)) (f ∘ e))
    (hl : b ≤ l) (ht : l ≤ t) :
    dist (R.read f b l t) (run (P.embed e) (R.read f b l t)) ^ 2 * Real.log P.k ≤
      4 * (t - l) ^ 2 * shannon δ := by
  have he := R.run_read e (f ∘ e) hl ht
  rw [show (f ∘ e) ∘ e.symm = f by ext; simp] at he
  nth_rw 1 [← he]
  rw [dist_run]
  let q := R.read (fun x => (f x, δ x)) b l t
  have step (x y : E (P.block X)) :
      dist x y ^ 2 ≤ 2 * (dist q x ^ 2 + dist q y ^ 2) :=
    (pow_le_pow_left₀ dist_nonneg (dist_triangle_left _ _ q) 2).trans (by
      linarith only [sq_nonneg (dist q x - dist q y)])
  apply le_trans (mul_le_mul_of_nonneg_right (step _ _) P.log_pos.le)
  unfold q
  have he' : shannon (f ∘ e) = shannon f := shannon_equiv e f
  rw [mul_assoc, add_mul, R.dist_read_of_refines hδ hl ht,
    R.dist_read_of_refines .fst hl ht, he']
  linarith only [mul_le_mul_of_nonneg_left (shannon_pair_le f δ) (sq_nonneg (t - l))]

include R in
lemma dist_run_split_sq_le [Alphabet Y] [AddGroup Y] (e : Equiv.Perm (X × Y))
    (hl : b ≤ l) (ht : l ≤ t) :
    dist (run (P.zip X Y) (P.ghz E X b l ⊠ P.ghz E Y b t))
      (run (P.embed e) (run (P.zip X Y) (P.ghz E X b l ⊠ P.ghz E Y b t))) ^ 2 * Real.log P.k ≤
      4 * (t - l) ^ 2 * width ↥(Set.range fun p => (e p).2 - p.2) := by
  let δ (p : X × Y) := (e p).2 - p.2
  have hδ : Refines (fun p => (p.2, δ p)) (Prod.snd ∘ e) := by
    intro x y h
    change (e x).2 = (e y).2
    have h' := congrArg (fun p => p.2 + p.1) h
    simpa only [δ, sub_add_cancel] using h'
  rw [← R.read_snd X Y hl ht]
  apply (R.dist_run_read_sq_le e Prod.snd δ hδ hl ht).trans
  rw [width, Nat.card_coe_set_eq]
  exact mul_le_mul_of_nonneg_left (shannon_le_range δ) (by positivity)

end Readout
end OAI.NumberTheory.Transcendence.Schanuel
