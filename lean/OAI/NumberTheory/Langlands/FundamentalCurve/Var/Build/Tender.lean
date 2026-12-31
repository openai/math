module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Stock


/-!
# Collecting calibrated currency
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

variable {α : Type} [Fintype α]

omit [Ready t] [Serre.Available] in
lemma passive_yield {v} (h : 0 < v) :
    YieldFull T (passive T α h).layout v := by
  simp [YieldFull, Yield, Layout.out_all, passive, Chip.layout, Chip.full, Deck.pay_none, spread]

lemma funds (T : System t) {v} (h : 0 < v) :
    ∃ X : World R clock, len _ X = v := by
  have e := passive_yield (α := Unit) (T := T) h
  obtain ⟨s,_⟩ := (passive T Unit h).create (fun _ ↦ rfl) e
  exact ⟨s.pay, s.length e⟩

lemma tender {c : Chip T α} (b : ∀ i, c.amp i = 1)
    {v} (h : YieldFull T c.layout v) (pos : 0 < v) :
    ∃ (Y : World R clock), 0 < len _ Y ∧
      ∃ s : Stock T (c.pad Y).layout, len _ s.pay = 1 := by
  obtain ⟨Y,e⟩ := funds T (inv_pos.mpr pos)
  obtain ⟨s,_⟩ := c.create b h
  refine ⟨Y,e.symm ▸ inv_pos.mpr pos, ⟨_,_,s.good.pad Y⟩, ?_⟩
  change len _ (s.pay ⊗ₒ Y) = _
  rw [len_tObj,s.length h,e,mul_inv_cancel₀ pos.ne']

omit [Serre.Available] in
private lemma choose_shape (n : ℕ) : ∃ s : Shape, Fintype.card s.pos = n := by
  induction n with
  | zero => exact ⟨.one,Fintype.card_empty⟩
  | succ _ ih =>
    obtain ⟨s,rfl⟩ := ih
    refine ⟨.pair s .leaf, ?_⟩
    change Fintype.card (s.pos ⊕ Unit) = _
    simp

private lemma len_one (s : Shape) (x : s.pos → World R clock)
    (h : ∀ j, len _ (x j) = 1) : len _ (s.eval x) = 1 := by
  induction s with
  | one => exact len_tUnit _
  | leaf => exact h ()
  | pair _ _ l r =>
    rw [Shape.eval_pair,len_tObj,l _ (fun j ↦ h (.inl j)),r _ (fun j ↦ h (.inr j)),one_mul]

lemma collect {a : α → Tick → Layout}
    (h : ∀ j, ∃ s : Stock T (a j), len _ s.pay = 1) :
    ∃ X, ∃ b : Board T.d α X, b.Good (fun i j ↦ a j i) ∧ len (World R clock) X = 1 := by
  choose s l using h
  obtain ⟨w,e⟩ := choose_shape (Fintype.card α)
  let f := Fintype.equivOfCardEq e
  have g := Board.Good.batch w (fun j ↦ (s (f j)).board)
    (a := fun i j ↦ a (f j) i) (fun _ ↦ (s _).good)
  exact ⟨_,_,g.select' f.symm (by simp),len_one w _ (fun _ ↦ l _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
