module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Spindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Turntable.Ballet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Sailing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Convoy.Soundings

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT

open _root_.CategoryTheory AG Space Filter Lamp Mint Ordnance

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)]
  [ReelBase R] [ReelLegend R]
  {σ τ : Type} [Finite τ]
  {A : Ordnance S} {r : S.Rotor} {B : Ordnance r.dst}
  {dA : Dial S σ} {dB : Dial r.dst τ}
  {f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)} {i : R.I}
  {a b : ℕ} {u v : List (Step R.n R.E)}

open Canal
variable [Finite σ]

abbrev rollFreight (r : S.Rotor) (A : Ordnance S) (B : Ordnance r.dst)
    (dA : Dial S σ) (dB : Dial r.dst τ) (f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) :=
  freight ((mate A B).alcove dB) (A.chamber dA).chart (r.rollChord A B f) (wheel r).current

variable [ChowCharge R.k] [Subsingleton R.I] [HomeAPI R]

variable {m : r.Match A (mate A B)}
    {h : (r.wheel i).Ahead u v} {le : v.length + a ≤ b}
    {q : Years r.dst a B.floor} {y : Years S b A.floor}
    (z : Spindle m dA dB f h le q y)

variable (a0 : A.WTReady) (b0 : (mate A B).WTReady)
    (dA0 : dA.Valid) (dB0 : dB.Valid)
    (inc : (r.symm.dial dB).Includes dA f)

namespace Spindle
variable (hall : (daily A dA i y).Hall (A.alcove dA))

def season :
    Season B A dB dA i (A.chamber dA) (r.rollChord A B f) .id a b :=
  Turntable.season q y z.door hall b0 a0 dB0 dA0

lemma compares [EAPI R.k] (e x) :
    (z.season a0 b0 dA0 dB0 hall).Compares (.scale ((R.p : ℚ)^wordDim v)) e e x
      (x.post (bounded.turned _ _ _ u v h.src h.dst le) rfl) :=
  Turntable.compares q y h le z.door hall b0 a0 dB0 dA0 e x (z.pay ..)


include inc
lemma boarding [Wheelways R] [DarkAPI R] [VNearAPI R.k] [ChartedAPI R.k] :
    (z.season a0 b0 dA0 dB0 hall).left.Boarding (rollFreight r A B dA dB f) :=
  on_deck (Wheelways.passage r h A B a0 b0 m inc).1 z.digs
    (Wheelways.runs m _ _) (wheel r).paired (Wheelways.narrow m.mild _)

end Spindle

variable [Wheelways R] [DarkAPI R] [VNearAPI R.k] [ChartedAPI R.k]
    [CrossTurn R] [EAPI R.k]

include m a0 b0 dA0 dB0 inc
theorem roll_convoy
    (good : ∀ b, ∀ᶠ y : Years S b A.floor in atTop, (daily A dA i y).Hall (A.alcove dA))
    (e : (S.profile i).Aux → ℕ) :
    Convoy B A dA i LinearMap.id (rollFreight r A B dA dB f)
      (.scale ((R.p : ℚ)^wordDim v)) e e (v.length + ·)
      (fun x => x.post (bounded.turned _ _ _ u v h.src h.dst le_rfl) rfl) := by
  intro a q t
  obtain ⟨y,⟨z⟩,k,l⟩ :=
    ((spindles (m := m) (h := h) (le := le_rfl) (q := q) a0 b0 inc).and
      ((good _).and (eventually_ge_atTop t))).exists
  exact ⟨z.season a0 b0 dA0 dB0 k,le_rfl,l,
    z.boarding a0 b0 dA0 dB0 inc k,z.compares a0 b0 dA0 dB0 k e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
