module

public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.Tensor.Subbox
import OAI.NumberTheory.Langlands.Tensor.Price.Compare
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Bounds on sheet totals via powered boxes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

open Analysis.Langlands

open Finset Filter Topology

variable {X K α β γ W : Type} [Field K]

lemma factor_subbox {A : Format X α} {B : Format X β} {C : Format X γ}
    {f g} (hf : A.Subbox C f) (hg : B.Subbox C g)
    (k : α → β) (hk : ∀ i, f i = g (k i)) :
    A.Subbox B k where
  fmt x i j := by rw [← hg.fmt, ← hk, ← hk, hf.fmt]
  box := by
    intro b hb
    obtain ⟨i,e⟩ := hf.box (g b) (fun x => by
      obtain ⟨_,⟨i,rfl⟩,e⟩ := hb x
      exact ⟨_, ⟨i,rfl⟩, by rwa [hk,hg.fmt]⟩)
    exact ⟨i,hg.injective ((hk i).symm.trans e)⟩

private lemma hull [Finite β] (A : Format X α) (f : β → α) :
    ∃ b : Finset α, A.IsBox ↑b ∧ ∀ i, f i ∈ b := by
  let s : Set α := {a | ∀ x, ∃ i, A.eqAt x a (f i)}
  have box : A.IsBox s := by
    intro a ha x
    obtain ⟨a',ha',e⟩ := ha x
    obtain ⟨i,ei⟩ := ha' x
    exact ⟨i, Format.eqAt_trans e ei⟩
  have (a : s) (x : A.support) := a.property x.val
  choose p hp using this
  have pinj : Function.Injective p := fun a b e => Subtype.ext (A.sep fun x => by
    by_cases h : x ∈ A.support
    · refine Format.eqAt_trans (hp a ⟨x,h⟩) ?_

      rw [e]
      exact Format.eqAt_symm (hp b ⟨x,h⟩)
    · exact A.on_support h _ _)
  have hs : s.Finite := Finite.of_injective p pinj
  exact ⟨hs.toFinset, by simpa, fun i => hs.mem_toFinset.mpr fun x => ⟨i,A.eqAt_refl ..⟩⟩

variable {p : Price X K} {τ : Tariff K} [ScoreAPI] {s : SFormat X α} {v : α → K} {c : ℝ}

/-- Lower bound test via restriction to a finite box of a power.
`r` is a block-wide offset additional to the scores. -/
lemma power_box_le (hp : p.Law τ) (h : p.total s v ≤ c)
    [Fintype W] [Finite β] {B : Format X β} {f : β → W → α}
    (hf : B.Subbox (Format.pi fun _ => s.fmt) f)
    (u : β → K) (hu : ∀ i, ∏ j, v (f i j) = u i)
    (g : β → ℝ) (r : ℝ) (hg : ∀ i, g i + r ≤ ∑ j, s.score (f i j)) :
    p.score B u g + r ≤ ↑((Fintype.card W : ℝ) * c) := by
  obtain ⟨b,box,fb⟩ := hull s.fmt (fun z : β × W => f z.1 z.2)
  let t := s.pull (Function.Embedding.subtype (· ∈ b))
  let w (i : b) := v i
  have base : p.score t.fmt w t.score ≤ c := by
    rw [Price.total,iSup_le_iff] at h
    exact wExtend_le.mp (iSup_le_iff.mp (h b) box)
  let T := Format.pi fun _ : W => t.fmt
  let G (a : W → b) := ∑ᶠ j, t.score (a j)

  have localG : T.LocalSum G := .pi (fun _ => t.valid)
  let k (i : β) (j : W) : b := ⟨f i j,fb (i,j)⟩
  have kin : B.Subbox T k :=
    factor_subbox hf (.pi fun _ => .subtype box) k (fun _ => rfl)
  calc
    _ ≤ p.score B u (G ∘ k) + ↑(-r) + r := by
      apply add_le_add_left
      refine hp.score.mono (localG.comp k (fun x => ⟨x, fun _ _ => (kin.fmt ..).mpr⟩))
        (-r) fun i _ => ?_
      unfold G
      rw [finsum_eq_sum_of_fintype]
      exact le_sub_iff_add_le.mpr (hg i)
    _ ≤ p.score T (fun a => ∏ᶠ j, w (a j)) G := by
      rw [add_assoc,← WithBot.coe_add,neg_add_cancel,WithBot.coe_zero,add_zero]
      refine hp.score.subbox_le kin (fun i => ?_) localG (fun _ => rfl)
      rw [finprod_eq_prod_of_fintype]
      exact hu i
    _ ≤ _ := by
      rw [hp.score.pi _ _ _ (fun _ => t.valid),finsum_eq_sum_of_fintype]
      apply (sum_le_sum (fun _ _ => base)).trans_eq
      rw [← WithBot.coe_sum, sum_const, card_univ,nsmul_eq_mul]

/-- Upper bound test on powered box sectors with a supported representative. -/
lemma total_le_of_power (hp : p.Law τ)
    (h : ∀ {W : Type} [Fintype W] [Nonempty W] {β : Type} [Finite β]
      (B : Format X β) (f : β → W → α), B.Subbox (Format.pi fun _ => s.fmt) f →
      ∀ i, (∀ j, v (f i j) ≠ 0) → (∀ l, f l ∈ s.fmt.sector (f i)) →
      p.eval B (fun l => ∏ j, v (f l j)) + ↑(∑ j, s.score (f i j)) ≤
        ↑((Fintype.card W : ℝ) * c)) :
    p.total s v ≤ c := by
  refine iSup_le fun b => iSup_le fun box => ?_
  let t := s.pull (Function.Embedding.subtype (· ∈ b))
  let w (i : b) := v i
  refine show wExtend (p.score t.fmt w t.score) ≤ wExtend ↑c from
    wExtend_le.mpr ((hp.score.sector_id w t.valid c).mpr ?_)
  intro W _ _ i
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, ← WithBot.coe_natCast, ← WithBot.coe_mul]
  let S := t.fmt.sector i
  let T := Format.pi fun _ : W => t.fmt
  let B := T.pull (Function.Embedding.subtype (· ∈ S))
  let f (l : S) (j : W) := (l.val j).val
  have hf : B.Subbox (Format.pi fun _ => s.fmt) f :=
    (Format.Subbox.subtype (t.fmt.sector_isBox i)).trans (.pi fun _ => .subtype box)

  have eq : p.eval B (fun l => ∏ j, v (f l j)) =
      p.eval T (S.indicator fun l => ∏ᶠ j, w (l j)) := by
    refine p.eval_pad Subtype.val (fun _ _ _ => Iff.rfl) (fun l => ?_) (fun l hl => ?_)
    · rw [Set.indicator_of_mem l.property, finprod_eq_prod_of_fintype]
    · exact Set.indicator_of_notMem (fun e => hl ⟨⟨l,e⟩,rfl⟩) _
  rw [← eq]
  by_cases he : ∃ l, ∀ j, v (f l j) ≠ 0
  · obtain ⟨l,hl⟩ := he
    rw [← t.valid.sum_eq l.property,finsum_eq_sum_of_fintype]
    refine h B f hf l hl fun k => ?_
    change k.val ∈ t.fmt.sector l.val
    exact Format.mem_sector_trans k.property (Format.mem_sector_symm l.property)
  · rw [hp.bot_iff.mpr ?_]
    · simp
    · exact funext fun l => not_ne_iff.mp fun hn => he ⟨l,fun j => prod_ne_zero_iff.mp hn j (mem_univ _)⟩

end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify
