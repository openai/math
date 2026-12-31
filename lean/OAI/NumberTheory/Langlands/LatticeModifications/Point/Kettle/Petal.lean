module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Kettle
import Mathlib.Tactic.Linarith

/-!
# Pricing a single flowering vote

Paper 4 jets. At blooms the forest can supply a node for any chosen
signature. The node offers its blended value plus a pitch tax: we can
claim this price for the queried chunk (clamped at zero, since no
positive wage need be earned in a chamber where that vote is already
anachronistic).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Kettle
open Wall Insertion

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {f : Flare I} {k : Kettle w f} {d : ℝ} {z : X}

structure Petal (k : Kettle w f) (z : X) (d : ℝ)
    (i : I) (n : w.Node) : Prop where
  ready : k.ready z d n i
  price : k.x z (w.F.idx n) ≤ f.cut d () i
  early : w.F.idx n < i → k.x z (w.F.idx n) = 0
  exact : f.near (k.x z) d i → w.F.idx n = i

/-- The last node. -/
lemma bloom.last (b : k.bloom z d) (r : d ∈ Set.Icc 1 f.D) :
    ∃ n : w.Node, w.F.dim n = 0 ∧ k.ready z d n (w.F.idx n) := by
  have e : (k.buds z d).card = w.F.r + Fintype.card Unit := by rw [b,Fintype.card_unit]
  obtain ⟨n,h,r,_⟩ := (k.test z r).maximal e
  exact ⟨n,h,r⟩

lemma bloom.petal (b : k.bloom z d) (r : d ∈ Set.Icc 1 f.D) (i : I) :
    ∃ n : w.Node, k.Petal z d i n := by
  have t := k.test z r
  have mono {i j : I} (h : i ≤ j) : f.cut d () j ≤ f.cut d () i := by
    rcases h.eq_or_lt with rfl|l
    · exact le_rfl
    linarith only [t.hier.drop () l,t.hier.pos () j]
  have e : (k.buds z d).card = w.F.r + Fintype.card Unit := by rw [b,Fintype.card_unit]
  obtain ⟨n,hd,rn,maximal,reach⟩ := t.maximal e
  rcases le_or_gt i (w.F.idx n) with h|lt
  · obtain ⟨m,l,_,a,_,⟨⟩,v⟩ := reach i h
    exact ⟨m,a,(t.near_low v).le.trans (mono l),
      fun lt => (l.not_gt lt).elim,fun near =>
        le_antisymm (t.idx_le_of_near (k.bud near) a) l⟩
  have u : k.x z (w.F.idx n) = 0 := t.last rn hd ()
  refine ⟨n,?_,u.le.trans (t.hier.pos ..).le,fun _ => u,fun near =>
    (lt.not_ge (maximal _ (k.bud near))).elim⟩
  rintro ⟨⟩
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mono lt.le)
      ((k.trial r).K_pos.trans (k.trial r).prec).le)
    k.money.le).trans (rn ())

variable (r : d ∈ Set.Icc 1 f.D)

variable {J : Type*} [LinearOrder J] [Fintype J] (s : Flare.Shifted f J)
  {c : Shade I} {n : w.Node}

include r in
lemma Petal.wage (p : k.Petal z d c.idx n) (scale : f.base (k.x z) + 1 ≤ d)
    (tax : ℝ) (zero : w.F.idx n = c.idx → tax = 0)
    (high : c.idx < w.F.idx n → 3*d*f.t c.idx ≤ tax)
    (j : J) (ne : c ≠ Shade.tip) :
    (s.grid (k.x z)).bid j ≤ s.intercept j c +
      f.mul c * max 0 (k.x z (w.F.idx n) + tax) := by
  refine s.offer (k.glow z) j ?_ r.1 scale ne
  rcases lt_trichotomy (w.F.idx n) c.idx with lt|e|gt
  · exact .inr (.inr ⟨le_max_left ..,_,lt,p.early lt⟩)
  · left
    rw [zero e,e,add_zero,max_eq_right ((k.glow z).nonneg _)]
  · exact .inr (.inl ((high gt).trans
      ((le_add_of_nonneg_left ((k.glow z).nonneg _)).trans (le_max_right ..))))

lemma Petal.exact_price (p : k.Petal z 1 c.idx n) (floor : f.base (k.x z) ≤ 0)
    {j} (h : c ∈ (s.grid (k.x z)).close s.τ j) :
    w.F.idx n = c.idx ∧
      (s.grid (k.x z)).cost j c = s.intercept j c + f.mul c * k.x z c.idx := by
  have g := k.glow z
  have a := s.close_hot g h
  exact ⟨p.exact (g.high floor a),s.cost_eq g _ a⟩
