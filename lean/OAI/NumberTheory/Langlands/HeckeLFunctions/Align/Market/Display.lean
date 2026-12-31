module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Trade

/-!
# Displaying commuting pairs with lower bounds
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Market

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}

variable {R P : Type} [Ring R] [Algebra B.k R] [AddCommMonoid P] [LE P]
variable {m : Market L ι R P} (hm : m.Valid) {X : L.Spool}
variable {s : Set (Op ι X)} {x : Op ι X} {p : P}

include hm

lemma Trade.extend (h : m.Trade x p) (hs : s ⊆ m.cash X)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Commute a b)
    (hx : ∀ a ∈ s, Commute x a) :
    ∃ (Y : L.Spool) (f : X.End →ₐ[B.k] Y.End) (t : Set (Op ι Y)), Later f ∧ t ⊆ m.cash Y ∧
      (∀ a ∈ t, ∀ b ∈ t, Commute a b) ∧
      (∀ y, (∀ a ∈ s, Commute y a) → Commute y x → ∀ b ∈ t, Commute (onOp f y) b) ∧
      (∀ g ∈ m.placed Y, Set.MapsTo (onOp g) t m.shown →
        Set.MapsTo (onOp (g.comp f)) s m.shown ∧ m.sale (onOp (g.comp f) x) p) := by
  obtain ⟨Y, f, v, hf, ⟨I,hI,hII,hIv,hfI,hv⟩, hz⟩ := h
  have h₁ a := (hfI (onOp f a) ⟨_,rfl⟩).1
  have h₂ a := (hfI (onOp f a) ⟨_,rfl⟩).2
  let z := onOp f x * v.val
  let t := insert z (I ∪ onOp f '' s)
  have hy y (hs : ∀ a ∈ s, Commute y a) (hx : Commute y x) : ∀ b ∈ t, Commute (onOp f y) b := by
    rintro _ (rfl|hi|⟨a,ha,rfl⟩)
    · exact (hx.map (onOp f)).mul_right (h₂ _)
    · exact h₁ _ _ hi
    · exact (hs _ ha).map _
  have hy' a (ha : a ∈ s) := hy a (hc _ ha) (hx a ha).symm
  have hi i (h : i ∈ I) : ∀ b ∈ t, Commute i b := by
    rintro _ (rfl|hj|⟨a,_,rfl⟩)
    · exact (h₁ _ _ h).symm.mul_right (hIv _ h)
    · exact hII _ h _ hj
    · exact (h₁ _ _ h).symm
  refine ⟨Y,f,t,hf,?_,?_,hy,?_⟩
  · rintro _ (rfl|hj|⟨a,ha,rfl⟩)
    · exact hz
    · exact hI hj
    · exact hm.cash hf (hs ha)
  · rintro _ (rfl|hj|⟨a,ha,rfl⟩)
    · rintro _ (rfl|hj|⟨a,ha,rfl⟩)
      · exact Commute.refl _
      · exact (hi _ hj _ (Or.inl rfl)).symm
      · exact (hy' _ ha _ (Or.inl rfl)).symm
    · exact hi _ hj
    · exact hy' _ ha
  · intro g hg hd
    constructor
    · intro a ha
      rw [onOp_comp]
      exact hd (Or.inr (Or.inr ⟨_,ha,rfl⟩))
    have hz : m.sale (onOp g z) 0 := hm.shownSale (hd (Or.inl rfl))
    have hz' := hm.mul hz (hv _ hg (fun _ hj => hd (Or.inr (Or.inl hj))))
    unfold z at hz'
    rw [zero_add, ← map_mul, mul_assoc, Units.mul_inv, mul_one, ← onOp_comp] at hz'
    exact hz'

public lemma Trade.display (h : m.Trade x p) (hX : X.Pos) (hs : s ⊆ m.cash X)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Commute a b)
    (hx : ∀ a ∈ s, Commute x a) :
    ∃ f ∈ m.placed X, Set.MapsTo (onOp f) s m.shown ∧ m.sale (onOp f x) p := by
  obtain ⟨Y, f, t, hf, ht, hc', _, hd⟩ := h.extend hm hs hc hx
  obtain ⟨g,hg,he⟩ := hm.display (hf.pos hX) t ht hc'
  exact ⟨_,hm.placed hf hg,hd _ hg he⟩

public theorem Valid.display_pair (hX : X.Pos) (hs : s ⊆ m.cash X)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Commute a b)
    (hx : ∀ a ∈ s, Commute x a) {y q} (hy : ∀ a ∈ s, Commute y a) (hyx : Commute y x)
    (h : m.Lower x p) (k : m.Lower y q) :
    ∃ f ∈ m.placed X, Set.MapsTo (onOp f) s m.shown ∧ m.sale (onOp f x) p ∧
      m.sale (onOp f y) q := by
  obtain ⟨Y, f, t, hf, ht, hc', hc'', hd⟩ := h.trade.extend hm hs hc hx
  obtain ⟨g,hg,he,hq⟩ := (k hf).display hm (hf.pos hX) ht hc' (hc'' y hy hyx)
  obtain ⟨he', hp⟩ := hd _ hg he
  rw [← onOp_comp] at hq
  exact ⟨_,hm.placed hf hg,he',hp,hq⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Market
