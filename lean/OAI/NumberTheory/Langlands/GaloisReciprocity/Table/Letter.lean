module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Page
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Bill

/-!
# Billed readings on the broad zone

We need a few more travel laws than for delivery of forward markers, and restrict
to terrain frames. Row readings need full travel; column readings do not need
local travel. Static readings need backing instead.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Fwd.Delivery
open scoped Ac

/-- Local testing window. -/
structure Glass (t : Terrain) where
  p : t.good
  a : ℝ
  b : ℝ
  lt : a < b

variable {A : Arith} {P : PrimePlaces A} {t : Terrain} {L : ℝ}

abbrev dry (T : ETape P L) (i : Page t L) := Cell T i.w i.box

abbrev wet (T : ETape P L) (i : Page t L) (s : Glass t) :=
  Bay T i.w i.box s.p s.a s.b

variable [A.Full]

/-- Pitched letter. -/
structure Letter (t : Terrain) (T : ETape P L) where
  g (i : Page t L) : dry T i
  l (i : Page t L) (s : Glass t) (j : ℤ) : wet T i s

namespace Letter
variable {T : ETape P L} (x : Letter t T)

def Bill : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ L → ℓ < 2 * t.L →
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Page t L) (s : Glass t), i.box.val.band.len = ℓ →
      ∃ V, Receipt T i.w i.box s.p s.a s.b (x.g i).val (x.l i s 0).val V
        (ε * i.box.val.mass) (C * tariff i.w i.box.val)

structure Travels : Prop where
  larger {w} {B C : t.Frame L} (hb hc) : C ≤ B →
    (x.g ⟨C,w,hc⟩).val ≤ (x.g ⟨B,w,hb⟩).val
  rad (p) {u w} {B : t.Frame L} (hu hw) : u ≤ w →
    (T.radTG p u w).push (x.g ⟨B,w,hw⟩).val ≤ (x.g ⟨B,u,hu⟩).val

structure Currents : Prop where
  larger (s : Glass t) (j) {w} {B C : t.Frame L} (hb hc) : C ≤ B →
    (x.l ⟨C,w,hc⟩ s j).val ≤ (x.l ⟨B,w,hb⟩ s j).val
  cross (s : Glass t) (j) {k w} {B C : t.Frame L} (hb hc) :
    Cross s.p k B.val C.val s.a s.b →
    (x.l ⟨C,w,hc⟩ s j).val ≤ (x.l ⟨B,w,hb⟩ s (j+k)).val
  away (s : Glass t) (j) {q u w} {B : t.Frame L} (hu hw) : q ≠ s.p.val → u ≤ w →
    ((P.reduce s.p s.a s.b).map (T.radT q u w)).push (x.l ⟨B,w,hw⟩ s j).val ≤
      (x.l ⟨B,u,hu⟩ s j).val
  slide (i : Page t L) (p : t.good) (j) {a b c d} (h k) : a ≤ c → b ≤ d →
    ((P.place p).slide a b c d (T.T i.w).obj).push (x.l i ⟨p,a,b,h⟩ j).val ≤
      (x.l i ⟨p,c,d,k⟩ j).val

def Moves : Prop :=
  ∀ (i : Page t L) (p : t.good) (j) {a b c d} (h k), d - c = b - a →
    ∃ m : Win T i.w p a b → Win T i.w p c d, (∀ x, rk (m x) = rk x) ∧
      (∀ x y, m (x ⊓ y) = m x ⊓ m y) ∧
      (∀ x y, m (x ⊔ y) = m x ⊔ m y) ∧
      (∀ x, m (P.sp p a b (T.T i.w) x) = P.sp p c d (T.T i.w) x) ∧
      m (x.l i ⟨p,a,b,h⟩ j).val ≤ (x.l i ⟨p,c,d,k⟩ j).val

structure Backing (ρ : ℝ) (h : ∀ w, (T.T w).Cut) : Prop where
  clear {w} : 0 ≤ w → (T.T w).Clear (h w)
  length {w} : 0 ≤ w → rk (h w) = ρ * w
  rad (p) {u w} : 0 ≤ u → u ≤ w → (T.radTG p u w).push (h w) ≤ h u
  slot (i) : (x.g i).val ≤ h i.w
  window (i) (s : Glass t) (j) : (x.l i s j).val ≤ P.sp s.p s.a s.b (T.T i.w) (h i.w)

def Backed (ρ : ℝ) : Prop := ∃ h, x.Backing ρ h

end Letter

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
