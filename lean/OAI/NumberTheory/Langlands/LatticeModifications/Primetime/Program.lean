module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Preview

/-!
# Era earnings

The program fixes the joint recipe and EP credit on the mixed side.
It is *on air* when, on every literal slot in the lease, we can specify
a cohort of the delta carrying the lease price and containing the honest
spread of that credit, with mixed cubical **clearance** through that cohort.
Issuance too: the qualifying drivers are existential for a pitch, but
robustly good for packed boxes and tested on both axes simultaneously.

This is a raw-slot input, not yet activation: we have neither the exact
pay of the honest spread nor movement licenses at general issues. Further
theorems on sweeping these slots and renewing license are needed upstream.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
  {n : ℕ}

/-- Unilateral driver quality, narrow aperture if lit. -/
structure Broadcast (p : Promoter v) (w : Qty) (b : ℚ) (l : Baton M) : Prop where
  stock : l.Stock p.s w
  bare : b = 0 → ∀ {n : ℕ}, p.d < n →
    ∀ {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P},
    l.Paid p.s w f →
    RunsFee p.s p.s.Open (bareOffice p.s.F v).duo (bareHead p.s.F) w 0
      (fun j => Op.ofStep (f j))
  active : p.lights → ∀ {n : ℕ}, p.d < n →
    ∀ {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P},
    l.Paid p.s w f →
    RunsFee p.s p.s.Open (along p.s.F p.aperture p.torches) p.head w b
      (fun j => Op.ofStep (f j))

variable [Serre.Available.{0}]

structure Program (s : Station I) (v : Viewer M) (Z : Type) where
  side : Bool → Promoter v
  lease : Bool → Qty → ℚ → Prop
  cross : Bool → Qty → ℚ → ℚ → Z → Prop
  allow : Bool → Qty → ℚ → ℚ → Z → ℝ → Prop
  xi : Bool → Qty → ℚ → Z → ℝ
  recipe : Recipe s.U v.lamp Z
  epic : Bool → Credit s.U v.lamp

namespace Program

variable {Z : Type} [GeneralizedBooleanAlgebra Z]
  (P : Program s v Z)

def wage (a : Bool) : Wage s.U v.lamp Z :=
  ⟨P.recipe, P.lease a, some (P.epic a)⟩

abbrev total := P.recipe.total

def actMap (z : Z) (x y : Qty) {A B} (f : Tape M A B) :=
  act (P.total z x A).β (P.total z y B).β (mealMap s.U v.lamp f)

abbrev Spots := ∀ (_a : Bool) (z : Z) (x : Qty) (_u : ℚ) (A : Batch M.N),
  Sb (P.total z x A).obj

structure Clears (S : P.Spots) (a : Bool) (x : Vtx n → Qty) (u : Vtx n → ℚ)
    (B : Cuisine.Box M n) : Prop where
  edges (h t e) : (P.wage a).Paid (x h) (u h) (x t) (u t) (B.edge h t e)
  carries (z h t e) :
    (P.actMap z (x h) (x t) (B.edge h t e)).push (S a z (x h) (u h) (B.obj h)) ≤
      S a z (x t) (u t) (B.obj t)
  clears (z : Z) (k : ℕ) :
    let X h := (P.total z (x h) (B.obj h)).obj
    let f h t e := P.actMap z (x h) (x t) (B.edge h t e)
    let hi h := S a z (x h) (u h) (B.obj h)
    demand X f hi (fun _ => ⊥) k ≤ supply X f hi (fun _ => ⊥) k

def Drives (S : P.Spots) (b : Bool) (w : Qty) (r : ℚ) (l : Baton M) :=
  ∀ {n : ℕ}, (P.side b).d < n →
    ∀ (a : Bool) (x : Vtx n → Qty) (u : Vtx n → ℚ),
    (a ≠ b → r = 0) →
    (∀ t, P.lease a (x t) (u t)) →
    (∀ h t, Edge h t → x t = x h + w ∧ u t = u h + r) →
    ∀ {Y : Fin n → I → Tokens} {Q : Battery M} {f : ∀ j, StepOp (Y j) Q},
      l.Paid (P.side b).s w f →
      ∀ {A m E c}, Packed s f A m x E c →
      P.Clears S a x u (strideBox f A E)

structure Airs (S : P.Spots) : Prop where
  covers {a x u} : P.lease a x u → ∀ {A m E c}, Slot (M := M) s A m x E c → ∀ z,
    (P.wage a).share z x u (.word A E) ≤ S a z x u (.word A E)
  exact_price {a x u} : P.lease a x u → ∀ {A m E c}, Slot (M := M) s A m x E c → ∀ z,
    (len _).sb (S a z x u (.word A E)) = c * P.xi a x u z
  carrier {a x u u'} : P.lease a x u → P.lease (!a) x u' →
    ∀ {A m E c}, Slot (M := M) s A m x E c → ∀ z, P.cross a x u u' z →
    S a z x u (.word A E) ≤ S (!a) z x u' (.word A E)
  drivers {b w r} : (P.side b).turn w r →
    ∃ l, Broadcast (P.side b) w r l ∧ P.Drives S b w r l
  capacity {a x u u'} : P.lease a x u → P.lease (!a) x u' →
    ∀ {A m E c}, Slot (M := M) s A m x E c → ∀ z δ, P.allow a x u u' z δ →
    (len _).sb (S a z x u (.word A E) ⊔ S (!a) z x u' (.word A E)) ≤ c * δ

def OnAir := ∃ S, P.Airs S

end Program

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
