module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.WireOffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Line

/-!
# Indoor conditions on insertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {I : Type} {U : UFrame I} {e a b : I → ℝ}

lemma Under.bound {d : ℝ} (h : Under U e (fun _ => d) b)
    {x} (k : ∀ᶠ i in U.f, b i + e i ≤ x) : d ≤ x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,z,w⟩ := ((h ε hε).and k).exists
  exact z.trans (add_le_add w le_rfl)

lemma Under.eventually {x y} (h : Under U e a b) (k : ∀ᶠ i in U.f, b i + e i ≤ x)
    (l : x < y) : ∀ᶠ i in U.f, a i ≤ y := by
  filter_upwards [h _ (sub_pos.mpr l),k] with i hi k
  linarith

namespace Stove

variable (s : Stove)

/-- Small input error. -/
def Mild (X : Badges) (e u : ℝ) := ∀ᶠ k in s.V.f, s.error X k ≤ e * u

/-- Small offset price and output error. -/
def Quiet (X : Badges) (e u a : ℝ) :=
  s.Mild X e u ∧ ∀ᶠ k in s.V.f, a * (s.c k).rank ((s.h k).book.v X) ≤ e * u

variable {s} {M : s.Press} {S : Shelf}

lemma Quiet.guide {Z e u a} (q : s.Quiet Z e u a) {x : ℝ} {d b : s.ι → ℝ}
    (h : Under s.V (fun k => d k + s.error Z k) (fun _ => x) b)
    (m : ∀ᶠ k in s.V.f, d k ≤ e * u)
    (c : ∀ᶠ k in s.V.f, b k ≤ e * u + a * (s.c k).rank ((s.h k).book.v Z)) :
    x ≤ (4 * e) * u := by
  apply h.bound
  filter_upwards [q.1,q.2,m,c] with k h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

lemma Burns.mul (hb : s.Burns S) {X Y Z} (cat : CatWords X Y Z) (hz : Z ⊆ S.inventory) :
    (s.line X).TracksTwo (s.line Y) (s.line Z) (s.m.b.mul X Y Z)
      (s.g.book.mul X Y Z) (fun k => (s.h k).book.mul X Y Z) :=
  ⟨hb.quotient.mul cat hz, hb.quotient_actual.mono fun _ q => q.mul cat hz⟩

lemma Burns.mul_waste [Mirror.MirrorKit] [SemiRotorKit.{0,0}] (hb : s.Burns S) (hm : s.Sees S M)
    {X Y Z} (cat : CatWords X Y Z) (hx : Used S X) (hy : Used S Y) (hz : Used S Z)
    {E} {L : Lamp M E} {A B} (h : (s.line Y).Shines L A B) :
    Under s.V (fun k => s.error X k + s.error Z k)
      (fun _ => s.G.waste (s.g.book.mul X Y Z) A)
      (fun k => (s.c k).waste ((s.h k).book.mul X Y Z) (B k)) :=
  (hb.mul cat hz.sub).waste hb (hb.full hx.sub) (hb.full hy.sub)
    (hb.line hm hx).shows (hb.line hm hz).shows h

def Headroom (o : Option ℝ) (z : ℝ) :=
  (o = none ∧ 0 ≤ z) ∨ ∃ t, o = some t ∧ 0 ≤ t ∧ t < z

lemma Wire.Full.shines_ok {X : s.Wire} (hx : X.Full) {o z} (h : Headroom o z)
    {E P} (L : Lamp M E) {p : Mor P (X.a ⊗ₒ E)} (hp : Insert.OK s.G.counter o p) :
    ∃ B, X.Shines L (s.G.map p ⊤) B ∧
      ∀ᶠ k in s.V.f, (s.c k).shortfall (B k) ≤ z := by
  rcases h with ⟨rfl,hz⟩ | ⟨t,rfl,ht,lt⟩
  · rw [(s.G.full_ok_none hp).eq]
    refine ⟨_, hx.shines L, .of_forall fun k => ?_⟩
    rwa [Palet.shortfall_top]
  · obtain ⟨B,q⟩ := X.shines L (s.D.map p (s.D.top _))
    refine ⟨_,q,(q.shortfall hx).eventually (.of_forall fun _ => ?_) lt⟩
    rw [add_zero]
    exact s.G.shortfall_ok ht hp

end Stove

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
