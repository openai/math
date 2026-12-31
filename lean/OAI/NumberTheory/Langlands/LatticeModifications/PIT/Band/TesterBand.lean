module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement

/-!
# Band assay

A Koszul mover over a relief edge. Late layer gaps: layers 3 up, thus
seeing neither of the two initial vertices. The plate tests are on signed
words; allow in particular starting words of negative width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

namespace Band

variable {I D : Type} {M : Machine I} {n : ℕ}

/-- Away from the omitted edge. -/
def Away (v : Vtx (n+1)) :=
  Fin.tail v ≠ ⊥

/-- Number of mover steps. -/
def steps (v : Vtx (n+1)) :=
  level (Fin.tail v)

variable [AddCommGroup D]

/-- Yaw at vertex. d = relief, a = initial yaw, b = mover fee. -/
def yaw (d a b : D) (v : Vtx (n+1)) :=
  a + (if v 0 then -d else 0) + steps v • b

/-- Gains including relief step as first. -/
@[instance_reducible]
def gains (Y : Fin n → I → Tokens) : Fin (n+1) → I → Tokens :=
  Fin.cons (fun _ => ∅) Y

variable {Y : Fin n → I → Tokens} {E : Battery M}

/-- Include relief step as first. -/
def ops (f : ∀ j, Op (Y j) E) : ∀ j, Op (gains Y j) E :=
  Fin.cases (fun i =>
    (M.bench i).F.map ((tLUnit _).inv ≫ₐ (M.book i).unit ▷ₐ _)) f

/-- Starting band word, possibly with negative width. -/
structure Foot (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop where
  width : Near s (fun i => (A i).width) x
  allowed : Allowed s.U s.K s.F A
  badge : ∀ᶠ i in s.U.f,
    (s.K i).Marked (A i) (m i) ∧ (m i).For s.F ∧ s.Gate (m i)
  trim : s.trim A

/-- Late band Koszul assay: over all fitting words at starting width,
valid receipts away from omitted edge, small gap in layers ≥3. -/
def Late {p : Lamps M}
    (s : Station I) (scopeY : Range I) (u : Duplex p D)
    (d : D) (x : Qty) (a b : D) (f : ∀ j, Op (Y j) E) :=
  ∀ A m, Foot s x A m → scopeY A → Fits s A m (full Y) →
    let Z := fun i v => A i ∪ fill (gains Y) v i
    ∀ r : ∀ i, Vtx (n+1) → Slip M i,
      (∀ v, Away v → Auth s (fun i => Z i v) (fun i => r i v)) →
      ∀ k, 3 ≤ k → Small s p m (fun i =>
        toothSigned
          (fun v => u.hi (yaw d a b v)) (fun v => u.lo (yaw d a b v))
          (ops f) i (Z i) (r i) k)

/-- Label coverage except omitted edge. -/
def Covers (P : Qty → D → Prop)
    (n : ℕ) (d : D) (x : Qty) (a : D) (w : Qty) (b : D) :=
  ∀ v : Vtx (n+1), Away v → P (x + steps v • w) (yaw d a b v)

/-- Assay of a motion. -/
def Washes (s : Station I) (scopeY : Range I) (v : Viewer M) (u : Duplex v.lamp D)
    (fee : Entry I D) (q : Motion M n) (d : D) (x : Qty) (a : D) :=
  ∃ Y, Radii s q fee Y ∧
    ∃ f : ∀ j, Op (Y j) (ped q),
      Executes s q v f ∧ Late s scopeY u d x a fee.yaw f

end Band

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
