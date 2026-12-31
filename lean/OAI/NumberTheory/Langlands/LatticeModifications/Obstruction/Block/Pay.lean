module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Bin
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Discount
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Bid

/-!
# Payment for a row via discounted bins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open CategoryTheory.Langlands

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    [TensorMeasured D] {W : Backstage C M} {f : TFun C D}
    {N J L S : Type} [Fintype N] [Fintype J] [Finite S]
open Recording Finset _root_.Filter
open scoped BigOperators
variable [TensorExact C] {B : Book M J L} {q : Params}

private theorem pair_notes {X : S → Block W f N}
    (h : (sum X).Works B q)
    {F G G' : Score (Sb (bipro fun s => (X s).out))} (hf : F.Bounded)
    {c : Cell f} {z : N → Dial L} {x} (hx : InCube x)
    {a e e' : ℝ} {w : S → ℝ}
    (np : (sum X).Note c (B.resting q) (B.rates q z x) q.R
      F (Score.charge _ w) G a e)
    (nm : (sum X).Note c (B.resting q) (B.rates q z (-x)) q.R
      F (Score.charge _ (-w)) G' a e') :
    2 * (sum X).bid B q F c + a * shade B q X F c w -
      (sum X).bid B q G c - (sum X).bid B q G' c ≤ e + e' := by
  have v := h.test hf c
  have mid := (h.pad c.stage).earn_turn z hx (c.send F) v.l1
  have p := np _ v
  have n := nm _ v
  rw [shade,c.shadow_width,bid,bid,bid,best, ← test]
  have scalar {m t t' b b' c c' : ℝ}
      (h : 2*m ≤ t+t') (i : t-a*c-b ≤ e) (j : t'-a*c'-b' ≤ e') :
      2*m + a*(-c-c') - b - b' ≤ e+e' := by linarith only [h,i,j]
  exact scalar mid p n

variable {H : Type} [Fintype H]

omit [TensorExact C] [TensorMeasured D] [LengthComplete D] [Fintype N] [Abel C] [Abel M] in
private theorem share_bin (k : Reveal S H) {X Y : S → Block W f N}
    (p : bipro.share (fun s => (X s).out) = bipro.share (fun s => (Y s).out)) (j) :
    shares (bin k X) j = shares (bin k Y) j := by
  let := Fintype.ofFinite (k.fiber j)
  have e (Z : S → Block W f N) :
      shares (bin k Z) j = ∑ s : k.fiber j, bipro.share (fun s => (Z s).out) s := by
    unfold shares bipro.share
    erw [(len D).iso (k.joinIso (fun s => (Z s).out)),
      (len D).apply_bipro (fun s : k.fiber j => (Z s).out), Finset.sum_div]
  rw [e,e,p]

variable [DecidableEq J]
    (B q)
    (X : (J → Bool) → S → Block W f N)
    (F : ∀ ξ, Score (Sb (bipro fun s => (X ξ s).out)))

/-- One orientation of a row-payment argument. -/
def Route (k : Reveal S H) (z : N → Dial L) (w : S → ℝ) (a budget : ℝ) : Prop :=
  ∃ y : H → ℝ, (letI := k.order; Antitone y) ∧ y ∘ k.key = w ∧
    ∀ j, Discount B q (fun ξ => bin k (X ξ) j)
      (fun ξ => k.read (F ξ) j) z (a * y j) budget

variable {B q X F} {z z' : N → Dial L} {k k' : Reveal S H}
    {a budget : ℝ} {w : S → ℝ}

private theorem route_notes (r : Regime W f B q)
    (h : ∀ ξ s, (X ξ s).Works B q) (hf : ∀ ξ, (F ξ).Bounded)
    (weights : ∀ u v, bipro.share (fun s => (X u s).out) = bipro.share (fun s => (X v s).out))
    (hp : 0 ≤ budget)
    (p : Route B q X F k z w a budget) :
    ∀ᶠ c in atTop, ∃ e : (J → Bool) → ℝ, (𝔼 ξ, e ξ) ≤ budget ∧
      ∀ ξ, (sum (X ξ)).Note c (B.resting q) (B.rates q z (corner ξ)) q.R
        (F ξ) (Score.charge _ w) (k.step (F ξ)) a (e ξ) := by
  obtain ⟨y,hy,rfl,d⟩ := p
  unfold Discount at d
  filter_upwards [Filter.eventually_all.mpr d] with c hc
  choose e m g using hc
  refine ⟨_, ?_, fun ξ =>
    note_reveal r (h ξ) (hf ξ) k y hy (corner_inCube _) (fun j => g j ξ)⟩
  rw [expect_sum_comm]
  let Y := bin k (X default)
  calc
    _ ≤ ∑ j, shares Y j * budget := by
      apply Finset.sum_le_sum
      intro j _
      have u (ξ) : shares (bin k (X ξ)) j = shares Y j := share_bin k (weights ξ default) j
      simp_rw [u, ← mul_expect]
      exact mul_le_mul_of_nonneg_left (m j) (bipro.share_nonneg _ _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hp (bipro.sum_share_le_one _)

private lemma uniform {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (FinLaw.unif A).expect f = 𝔼 x, f x := by
  rw [FinLaw.expect_unif, Finset.expect]
  simp [Nat.card_eq_fintype_card, NNRat.smul_def]

theorem pay (r : Regime W f B q)
    (h : ∀ ξ s, (X ξ s).Works B q) (hf : ∀ ξ, (F ξ).Bounded)
    (weights : ∀ u v, bipro.share (fun s => (X u s).out) = bipro.share (fun s => (X v s).out))
    (hp : 0 ≤ budget)
    (p : Route B q X F k z w a budget)
    (p' : Route B q X F k' z' (-w) a budget)
    (opp : ∀ x, B.rates q z' x = B.rates q z (-x)) :
    ∀ᶠ c : Cell f in atTop, (FinLaw.unif _).expect (fun ξ =>
      2 * (sum (X ξ)).bid B q (F ξ) c + a * shade B q (X ξ) (F ξ) c w -
        (sum (X ξ)).bid B q (k.step (F ξ)) c -
        (sum (X ξ)).bid B q (k'.step (F ξ)) c) ≤ 2 * budget := by
  filter_upwards [route_notes r h hf weights hp p, route_notes r h hf weights hp p']
  rintro c ⟨e,m,g⟩ ⟨e',m',g'⟩
  simp only [opp] at g'
  rw [uniform, two_mul budget]
  apply le_trans (expect_le_expect fun ξ _ =>
    pair_notes (Works.sum r (h ξ)) (hf ξ) (corner_inCube ξ) (g ξ) (g' ξ))
  rw [expect_add_distrib]
  exact add_le_add m m'

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
