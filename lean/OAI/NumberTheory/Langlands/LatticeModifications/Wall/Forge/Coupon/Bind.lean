module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gain

/-!
# Binding a vertical coupon

Late in the till, a good coupon converts to fee tips with the asserted
book gains. To use those tips in a ward one also needs to check the
price window; this is a check on coupon sites.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge.Coupon

open AG Farm Insertion Filter

variable {Z J C : Type*} [Fintype J] [Fintype C] [Nonempty C]
variable {R : Roster} {S : Shape R}
variable {F : Forge Z J C} (q : F.Coupon)
  (D : Till S Z)

def binding (i : D.Stage) : Tip (VDivR (D.farm i).param) :=
  q.tip.map (D.fee i)

lemma binding_lower (i) (δ) :
    (q.binding D i).lower δ = D.fee i (q.tip.lower δ) :=
  Tip.lower_map ..

lemma binding_upper (i) (δ) :
    (q.binding D i).upper δ = D.fee i (q.tip.upper δ) :=
  Tip.upper_map ..

def Costs (z : Z) (u c : ℝ) : Prop :=
  0 ≤ u * (q.site z).shallow ∧ 0 ≤ u * (q.site z).deep ∧ u * q.apex z ≤ c

structure Bound (L : J → D.Horizon) (M : D.Horizon) (i : D.Stage) : Prop
    extends q.Book D L M i where
  site (y : D.Arc i) :
    (q.binding D i).map y.eval = (q.site (D.look i y)).map (D.money * ·)
  backs {cap} : (∀ y : D.Arc i, q.Costs (D.look i y) D.money (y.eval cap)) →
    (D.farm i).VTip (q.binding D i) (D.money * q.κ) (M i) cap

variable {q D} {L : J → D.Horizon} {M : D.Horizon} {τ : ℝ}

lemma Good.bind (g : q.Good D L M) (a : F.Good D L τ) (h : D.Good) :
    ∀ᶠ i in D.filter, q.Bound D L M i := by
  have sh := g.shallow a h
  have dp := g.deep a h
  filter_upwards [g.book a h,g.apex.global h,sh.global h,dp.global h,
    g.apex.paid.fee h,sh.paid.fee h,dp.paid.fee h] with i book wa ws wd ea es ed
  have eval (y : D.Arc i) :
      (q.binding D i).map y.eval = (q.site (D.look i y)).map (D.money * ·) :=
    congr (congrArg₂ Tip.mk (ea.2 y) (es.2 y)) (ed.2 y)
  have ok (y : D.Arc i) : ((q.binding D i).map y.eval).Good (D.money * q.κ) := by
    rw [eval]
    exact (g.toFair.site _).change_unit h.money_pos
  refine ⟨book, eval, ?_⟩
  intro cap bd
  have sl (y) := (bd y).1.trans_eq (es.2 y).symm
  have dl (y) := (bd y).2.1.trans_eq (ed.2 y).symm
  have ah (y) := (ea.2 y).trans_le (bd y).2.2
  exact ⟨mul_nonneg h.money_pos.le g.nonneg, ok,
    ⟨fun y => (sl y).trans (ok y).shallow_le,ah,wa⟩,
    ⟨sl,fun y => (ok y).shallow_le.trans (ah y),ws⟩,
    ⟨dl,fun y => (ok y).deep_le.trans (ah y),wd⟩⟩

variable {i : D.Stage}

/-- The local earning estimate, stated directly for the vertical tip. -/
lemma Bound.earns (h : q.Bound D L M i)
    {c : (D.farm i).Crop} (hc : c.Detailed)
    {s : Finset c.ι} (hs : ∀ r ∈ s, q.Eligible (D.look i (c.row r)))
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ' : 0 ≤ 1 - δ - δ^2) :
    δ * (t * (D.money * q.κ)) * (1 - δ - δ^2)^c.dim *
      ∑ r ∈ s, c.load (F.weight D L i) r ≤
      c.delta t (M i) ((q.binding D i).lower δ) ((q.binding D i).upper δ) := by
  rw [binding_lower,binding_upper]
  apply le_trans _ (h.gain c hc s hs ht hδ hδ')
  exact le_of_eq (by ring)

lemma award {K : Type*} [Fintype K] (q : K → F.Coupon)
    (h : ∀ k, (q k).Bound D L M i)
    {p : (D.farm i).Print K} (hp : ∀ k, p.tip k = (q k).binding D i)
    {κ} (hk : ∀ k, (q k).κ = κ)
    {c : (D.farm i).Crop} (hc : c.Detailed)
    (s : Finset c.ι)
    (hs : ∀ r ∈ s, ∃ k, (q k).Eligible (D.look i (c.row r))) :
    p.Award (D.money * κ) c (M i) (∑ r ∈ s, c.load (F.weight D L i) r) := by
  classical
  let wins (r : c.ι) (k : K) :=
    ∃ hr : r ∈ s, (hs r hr).choose = k
  intro t δ ht hd hδ
  let a := c.load (F.weight D L i)
  have split :
      ∑ r ∈ s, a r = ∑ k, ∑ r ∈ s with wins r k, a r := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r hr => by simp [wins,hr]
  rw [split,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hp,← hk k]
  refine (h k).earns hc ?_ ht hd hδ
  intro r hr
  obtain ⟨_,hw,rfl⟩ := Finset.mem_filter.mp hr
  exact (hs r hw).choose_spec

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge.Coupon
