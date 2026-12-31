module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.Payload

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}


/-- Coordinate-pair presentation at year i by the operation f,
whiskered by auxiliary X. -/
def PlaysEdge {a b : Batch M.N} (g : Tape M a b)
    {Y} {E : Battery M} (f : Op Y E) (i : I) (X : M.N i) (A B : Tokens)
    (j : (a i).idx) (k : (b i).idx) :=
  ∃ u : Posture ((a i).term j) (deg A) (E i ⊗ₒ X),
  ∃ v : Posture ((b i).term k) (deg B) (E i ⊗ₒ X),
    u.Writes v (h := deg (Y i)) (Payload.wr (M.bench i).A (f.val i) X) ((g.val i).at j k)

abbrev Tapes (a : Vtx n → Batch M.N) := ∀ v w, Edge v w → Tape M (a v) (a w)

def PlaysBox {a : Vtx n → Batch M.N} (g : Tapes a)
    {Y : Fin n → I → Tokens} {E : Battery M} (f : ∀ k, Op (Y k) E)
    (i : I) (X : M.N i) (A : Vtx n → Tokens) (j : ∀ v, (a v i).idx) :=
  ∃ u : ∀ v, Posture ((a v i).term (j v)) (deg (A v)) (E i ⊗ₒ X),
    ∀ v w (e : Edge v w),
      let k := e.step.choose
      (u v).Writes (u w) (h := deg (Y k i)) (Payload.wr (M.bench i).A ((f k).val i) X)
        (((g v w e).val i).at (j v) (j w))

def boxFee {a : Vtx n → Batch M.N} (g : Tapes a) {p : Lamps M} (P Q : Vtx n → Plate p)
    (r : ∀ v, Receipts M (a v)) (k : ℕ) (i : I) :=
  gap _ (fun v w e => (g v w e).map p i)
    (fun v => (P v).claim (r v) i) (fun v => (Q v).claim (r v) i) k

def MassBound (s : Station I) (m : I → Marker) (X : Battery M) :=
  ∃ C, ∀ᶠ i in s.U.f, (M.bench i).rank (X i) * s.unit m i ≤ C

/-- Direct transduction of signed payments on SINGLE coordinates.
No validity/geometry required here; words at endpoints unconstrained.
Use in particular with `Roll.tiny_seam` (namespace Payroll). -/
class SingleLaw : Prop where
  singleEdge {I : Type} {M : Machine I} {s : Station I} {m} {p : Lamps M}
    {a b} {g : Tape M a b} {Y} {E X : Battery M} {f : Op Y E}
    {P Q : Plate p} {A B : I → Tokens} {r t : ∀ i, Slip M i}
    {R : Receipts M a} {T : Receipts M b} :
    (∀ i, (p i).Full) → MassBound s m X →
    Small s p m (fun i => seamSigned P Q f i (A i) (B i) (r i) (t i)) →
    (∀ᶠ i in s.U.f, ∃ j k, (∀ j', j' = j) ∧ (∀ k', k' = k) ∧
      R i j = r i ∧ T i k = t i ∧ PlaysEdge g f i (X i) (A i) (B i) j k) →
    Subtle s p (fun i => (g.map p i).push (P.claim R i)) (Q.claim T)

  singleCube {I : Type} {M : Machine I} {s : Station I} {m} {p : Lamps M}
    {n : ℕ} {a : Vtx n → Batch M.N} {g : Tapes a}
    {Y : Fin n → I → Tokens} {E X : Battery M} {f : ∀ k, Op (Y k) E}
    {P Q : Vtx n → Plate p} {A : I → Vtx n → Tokens} {r : ∀ i, Vtx n → Slip M i}
    {R : ∀ v, Receipts M (a v)} {k} :
    (∀ i, (p i).Full) → MassBound s m X →
    Small s p m (fun i => toothSigned P Q f i (A i) (r i) k) →
    (∀ᶠ i in s.U.f, ∃ j : ∀ v, (a v i).idx,
      (∀ v j', j' = j v) ∧ (∀ v, R v i (j v) = r i v) ∧ PlaysBox g f i (X i) (A i) j) →
    Thin s p (boxFee g P Q R k)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
