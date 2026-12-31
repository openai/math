module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Receipts
public import OAI.NumberTheory.Langlands.StarRAM
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDiamond
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal

/-!
# The frame arena

A family of receipts for a bank of splits; interactions
are via star RAM, exact diamond telescoping and raw tag caps.
The target Pass obtains for universal tolerances.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open CategoryTheory.Langlands

open scoped BigOperators Classical
open Filter
open scoped Ac

variable {n S : Type} [Fintype n] [Fintype S]

/-- Read one voice using just its score. -/
def row (j : n) (s : S → ℝ) (e : n × S) :=
  if e.1 = j then s e.2 else 0

section
variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] {L : Type}

/-- Single split in an arena. -/
def Echo (b : Tempo) (j : n)
    (x : Reed C L) (y : Bow C L S) (z : Bow C L (n × S)) : Prop :=
  z.unit = x.unit * y.unit ∧
  ∃ f : Mor z.obj (x.obj ⋆ₒ y.obj),
    f.staram.rel x.cost y.cost z.cost ∧
    ∀ l s, f.push (z.tag l (row j s)) = diamond b.H (x.tag l) (y.tag l s)
end

universe u

variable {I : Type u} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)] [∀ i, StarTensor (C i)]
  [∀ i, WindowTensor (C i)]

variable (C)

structure Arena (S : Type) [Fintype S] (U : UFrame I) (d : ℕ) (G R : ℝ)
    (x y : n → ℝ) (z : ℝ) where
  b : I → Tempo
  L : I → Type
  [fin : ∀ i, Fintype (L i)]
  valid : ∀ᶠ i in U.f, (b i).Valid ∧ Nonempty (L i)
  p : Pitches L S
  q : n → Pitches L S
  fast : n → (i : I) → Reed (C i) (L i)
  slow : n → (i : I) → Bow (C i) (L i) S
  whole : (i : I) → Bow (C i) (L i) (n × S)
  fast_bill (j) : Fast U b d p G (fast j) (x j)
  slow_bill (j) : Slow U b d (q j) (slow j) (y j)
  whole_bill : Whole U b d p q G R whole z
  echo (j) : ∀ᶠ i in U.f, Echo (b i) j (fast j i) (slow j i) (whole i)

attribute [instance] Arena.fin

/-- A tolerance works at a slot dimension and number of slots. -/
def Tame (d k : ℕ) (T : Tolerance) :=
  ∀ {I : Type u} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)] [∀ i, StarTensor (C i)]
    [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
    {n S : Type} [Fintype n] [Nonempty n] [Fintype S] [Nonempty S]
    {U : UFrame I} {R : ℝ} {x y : n → ℝ} {z : ℝ},
    Fintype.card S = k →
    (∀ j, x j ∈ Set.Icc 0 1) → (∀ j, y j ∈ Set.Icc 0 1) → z ∈ Set.Icc 0 1 →
    1 ≤ R → R ≤ (1 + T.δ) ^ (d * k) →
    (∀ G, 0 < G → Nonempty (Arena C S U d G R x y z)) →
    Pass T x y z

/-- A reservoir for assembling the universal list of tolerances. -/
structure Reservoir where
  available : ℕ → ℕ → Set Tolerance
  adequate (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ T ∈ available d k, T.ε ≤ ε

/-- Singer receipts claimed. -/
structure Proficient (r : Reservoir) : Prop where
  tame {d k} (hd : 0 < d) (hk : 0 < k) (T) : T ∈ r.available d k → Tame.{u} d k T

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
