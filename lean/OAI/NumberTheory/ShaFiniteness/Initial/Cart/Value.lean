module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Helm
public import OAI.NumberTheory.EllipticRank.Rebase.Value

/-!
# MeshSaleN under rebasing

As in OAI.NumberTheory.EllipticRank.Rebase.Value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace SaleRow
variable {G : Scale} {κ : Sig G} {C : HX G κ} {X X' Y Y' : C.Obj}

def path (r : Trace X X') : (n : ℕ) → Trace (tuple n X) (tuple n X')
  | 0 => r
  | n+1 => couple r (path r n)

theorem anchored {N D : C.Zone X.wire} {e : D ≤ N}
    {r : Trace X (sheetObj X e)} {L U} (h : Anchor r L U) (n) :
    Anchor (path r n) (cut n L) (cut n U) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact h.prod ih

theorem stripe_sends {r : Trace X X'} {s : Trace Y Y'} {n : ℕ}
    {f : Fin (n+1) → (X ⟶ₕ Y)} {g : Fin (n+1) → (X' ⟶ₕ Y')}
    (h : ∀ i, Sends r s (f i) (g i)) :
    Sends (path r n) s (stripe f) (stripe g) := by
  induction n with
  | zero => exact h 0
  | succ _ ih => exact (h 0).copair (ih (fun i => h i.succ))

end SaleRow

namespace Span
open SaleRow
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z) {n : ℕ}

theorem valueN {c : Quote} (hs : b.paper.Live c.s) (hx : b.paper.Wide c.x) (hy : b.paper.Wide c.y)
    {A : Fin (n+1) → z.branch} (a : ∀ i, b.paper.CheapB (A i)) :
    z.height (b.paper.MMN c.s c.x c.y A) ≤ z.height (b.helmN c A).zone := by
  have e : Sends (couple (path (b.rx c.x) n) (b.rx c.y)) (b.rx c.s.mu)
      (z.rowN c.s c.x c.y A) (b.paper.rowN c.s c.x c.y A) := by
    unfold Plates.rowN
    refine (stripe_sends ?_).copair (b.sends_ev hs hy.width)
    exact fun i => ((b.sends_br hs (a i)).comp (b.sends_ev hs hx.width)).neg
  erw [Plates.MMN,e.porthole (b.fx (b.slim hs.mu)),
    ((anchored (b.ax (b.slim hx.width)) n).prod (b.ax (b.slim hy.width))).down_zone,inf_comm]
  let D := (zips b.L n).prod b.L
  change z.height ((b.helmN c A).zone ⊔ D) ≤ _
  have i := z.Q.ht_whereIn_plain (b.helmN c A).zone (Knobs.id _) D
  have d : z.Q.ht D = 0 :=
    (z.Q.ht_prod _ _).trans ((congrArg₂ (· + ·) (z.zips_flat b.syncL.ht n)
      b.syncL.ht).trans (add_zero _))
  erw [Zone.image_knob_id,d,add_zero] at i
  exact le_trans (le_add_of_nonneg_left (z.Q.ht_nonneg _)) i

theorem saleN [z.G.Small Quota] {q} (m : b.Mint q) : MeshSaleN b.paper n q := by
  intro j c hx hy A a
  have d : b.paper.Client c := m.quoted j
  exact b.helmN_paid (m.quoted j) m.pos m.big (m.paid j) a
    (b.valueN d.1 hx hy (fun i => (a i).cheap d hy))

end Span
end OAI.NumberTheory.RankCircuits.Square
