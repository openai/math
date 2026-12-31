module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Coil

/-!
# Separator via coils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

namespace Coil
variable {u : Inlet H s.k} [Finite C] [Nonempty C] (c : Coil u C) (i : Ink T)
variable {m} (pz : Leaf T (Twin m) Z) (p : Leaf T A X)
variable (k : A → Fin s.d → ℤ)

structure Wound (sh lg : Shoal) : Prop where
  enough : m ≤ s.k
  cap : c.pen.cap = 1
  first : ∃ z, 0.006 ≤ c.throb i pz m (skewTo z)
  step (n) (_ : m ≤ n) (hn : n < s.k) :
    ∃ (r : Shoal) (w : ℝ), r.Room 1 w (w/2^n) (1/(n:ℝ)^2) ∧
      ∀ j, Halo r (fun z (_ : Fin 1) => u.pos j (Loop.inc hn z)) (fun z => c.beat i z j)
  raw j : (drumLoop T s.k).Stopped i (c.sound i s.k j) 0.0001
  halo (j) {B Y} (q : Leaf T B Y) {F} :
    (drumLoop T s.k).Kept (c.sound i s.k j) q F 0.0002 →
    let d := (drumLoop T s.k).pad q
    Halo sh (fun z (_ : Fin 1) => u.pos j z)
      (fun z => d.slide F pz (skewTo z)) ∧
    Halo lg (fun z a => u.pos j (z a))
      (fun z => d.slide F p (fun x => key (k x) z))
end Coil

/-- Inner target, for any supplied inlet; geometry, entropy, numbers. -/
def Winds (H : Axes R) :=
  ∀ m : ℕ, bigDial ≤ m →
   ∃ (l : Lens) (S : ℝ), l.gap ≤ 0.0005 ∧
   ∀ (s : Spin), s.Room → S ≤ s.u → ∀ (u : Inlet H s.k),
    ∀ {T : Press R} (i : Ink T) [i.Good], i.w = pingRate m →
    ∀ {A : Type} {X Z} (pz : Leaf T (Twin m) Z)
      (p : Leaf T A X) (k : A → Fin s.d → ℤ),
      (∀ a j, |(k a j : ℝ)| ≤ s.u^1000000) →
      ∃ sh lg, Tuning s l sh lg ∧ ∃ (C : Type) (_ : Finite C) (_ : Nonempty C) (c : Coil u C),
        c.Wound i pz p k sh lg
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
