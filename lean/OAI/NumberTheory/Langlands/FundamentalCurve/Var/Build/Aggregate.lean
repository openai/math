module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Peeling
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Rule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Codim


/-!
# Aggregating charges for a row arrangement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {t : VTape R G}
variable {D : Deck t} {ι κ : Type}

open Finset VTape

lemma codim_peel (e : y.Emb x) (K : y.space.Cut) (hy : 0 < mass y)
    {X : x.space.Cut} (h : Lives (Set.range e)ᶜ X) :
    codim (X ⊔ cyl[e] K) = codim X / mass y * codim K := by
  obtain ⟨u,f,rfl⟩ := splitLast e
  have cov : (Set.range ((inr u y).trans f.emb))ᶜ ⊆ Set.range ((inl u y).trans f.emb) := by
    intro i hi
    obtain ⟨j|j,rfl⟩ := f.equiv.surjective i
    · exact ⟨j,rfl⟩
    · exact (hi ⟨j,rfl⟩).elim
  obtain ⟨Y,rfl⟩ := h _ cov
  rw [insertA_trans, insertA_trans, ← insertA_sup, codim, codim, rk_insert_iso, rk_insert_iso,
    insertA_inl, insertA_inr, ← mass, ← mass_iso f, ← codim, ← Sb.boxPlus, codim_pair, Sb.rk_tRight_sub, mass_pair,
    ← sub_mul, mul_div_cancel_right₀ _ hy.ne']
  rfl

lemma Separate.codim_loss {p : ι → Tile D x} (h : Separate p)
    (s : Finset ι) (b : ι → Band) :
    codim (loss p s b) = extra p s * ∏ i ∈ s, D.pay (p i).w (b i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [loss, codim, Sb.rk_bot, extra]
  | @insert i s hi ih =>
    have m := D.space (p i).pos
    have pos : 0 < mass (D.cell (p i).w) := by rw [m]; exact (p i).pos
    rw [loss, sup_insert, ← loss, sup_comm, Tile.kern,
      codim_peel _ _ pos (h.lives_off (h.on_loss _ _) hi), ih, codim, ← mass, m,
      prod_insert hi, extra_insert _ hi, ← Deck.pay]
    ring

abbrev Tickets := ℕ → Band

variable [Fintype ι] [Fintype κ]

/-- Aggregate kernels on an arrangement of rows. -/
def bill (s : ι → Slat D x) (b : ι → Tickets) : x.space.Cut :=
  univ.sup fun i ↦ (range (s i).count).sup fun j ↦ ((s i).at_ j).kern (b i j)

lemma bill_le {s : ι → Slat D x} {b : ι → Tickets} {X : x.space.Cut} :
    bill s b ≤ X ↔ ∀ i j, j < (s i).count → ((s i).at_ j).kern (b i j) ≤ X := by
  simp [bill]

lemma bill_map (s : ι → Slat D x) (e : x.Emb y) (b : ι → Tickets) :
    bill (fun i ↦ (s i).map e) b = cyl[e] (bill s b) := by
  simp only [bill, Slat.map, Tile.kern_map, insertA_finset_sup]

lemma bill_reindex (s : ι → Slat D x) (e : κ ≃ ι) (b : ι → Tickets) :
    bill (s ∘ e) (b ∘ e) = bill s b := by
  apply eq_of_forall_ge_iff
  intro X
  rw [bill_le, bill_le, ← e.forall_congr_right]
  rfl

def pairSlats (s : ι → Slat D x) (r : κ → Slat D y) :=
  Sum.elim (fun i ↦ (s i).map (inl x y)) (fun i ↦ (r i).map (inr x y))

lemma bill_pair (s : ι → Slat D x) (r : κ → Slat D y) (b : ι ⊕ κ → Tickets) :
    bill (pairSlats s r) b = Sb.boxPlus (bill s (b ∘ Sum.inl)) (bill r (b ∘ Sum.inr)) := by
  have l : bill (pairSlats s r) b =
      cyl[inl x y] (bill s (b ∘ Sum.inl)) ⊔ cyl[inr x y] (bill r (b ∘ Sum.inr)) := by
    apply eq_of_forall_ge_iff
    intro X
    rw [_root_.sup_le_iff, ← bill_map, ← bill_map, bill_le, bill_le, bill_le, Sum.forall]
    rfl
  rw [l, insertA_inl, insertA_inr]
  rfl

/-- Row specification. -/
structure Layout where
  count : ℕ
  w : ℝ
  bonus : ℝ
  full : Band

def Layout.all (a : Layout) : Tickets := fun _ ↦ a.full

def Layout.cost (a : Layout) : ℝ := a.bonus * a.w ^ a.count

structure Fits (s : ι → Slat D x) (a : ι → Layout) : Prop where
  count i : (s i).count = (a i).count
  width i j : ((s i).at_ j).w = (a i).w
  sep {i j k l} : j < (a i).count → l < (a k).count → (i,j) ≠ (k,l) →
    ((s i).at_ j).e.Disjoint ((s k).at_ l).e
  space : mass x = ∏ i, (a i).cost

lemma Fits.pair {s : ι → Slat D x} {r : κ → Slat D y} {a : ι ⊕ κ → Layout}
    (h : Fits s (a ∘ Sum.inl)) (g : Fits r (a ∘ Sum.inr)) :
    Fits (pairSlats s r) a where
  count := by rintro (i|i); exact h.count _; exact g.count _
  width := by rintro (i|i) j; exact h.width ..; exact g.width ..
  sep := by
    rintro (i|i) j (k|k) l hj hl ne p q e
    · apply h.sep hj hl _ p q (Sum.inl.inj e)
      rintro ⟨⟩; exact ne rfl
    · cases e
    · cases e
    · apply g.sep hj hl _ p q (Sum.inr.inj e)
      rintro ⟨⟩; exact ne rfl
  space := by rw [mass_pair, Fintype.prod_sum_type, h.space, g.space]; rfl

lemma Fits.reindex {s : ι → Slat D x} {a : ι → Layout} (h : Fits s a) (e : κ ≃ ι) :
    Fits (s ∘ e) (a ∘ e) where
  count _ := h.count _
  width _ _ := h.width ..
  sep hj hl ne := h.sep hj hl fun eq ↦
    ne (Prod.ext (e.injective (congrArg Prod.fst eq)) (Prod.mk.inj eq).2)
  space := h.space.trans (e.prod_comp (fun i ↦ (a i).cost)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
