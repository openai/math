module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu.Seasoned
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Tamper
public import OAI.NumberTheory.Langlands.LatticeModifications.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Apron

/-!
Request for cooking on a twin rise. No station-dependent data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

abbrev Serves (h : L.Fit) (K : Type) :=
  Serving (l.setting (Bool × Unit)) h.shape.duo l.field K

def bank {K} (u : Snack K → ℝ) : Catkin.Bank K :=
  ⟨u none, tip u⟩

def slate (h : L.Fit) {I : Type} [Fintype I] {K} (g : I → Serves h K) : Catkin.Slate L K :=
  fun y d => bank (table (S := h.shape) (F := l.field) (D := l.setting (Bool × Unit)) g
     (fun i => y i.1) (l.ballot (Bool × Unit) (fun i => d i.1)))

open MGL

structure Meal {h : L.Fit} {fan : Fan h.shape} {O : Layer h.shape}
    (w : fan.Wrap) (hh : (1 : ℕ∞) ≤ O.level)
    {I : Type} (b : I → Wall.Badge h.shape (l.roster Unit).home) (K : Type) where
  m : Menu w hh K
  Ω : Jordan (Offset.Haar S.n F S.b)
  η : ℝ
  H : ℝ
  D : I → Set (AutoSpace S.n F)
  N : I → Subgroup l.J
  apron (i) : l.Apron (tamper (b i)) (N i) (D i) Ω η
  g : I → Serves h K

namespace Meal
variable {h : L.Fit} {fan : Fan h.shape} {w : fan.Wrap} {O : Layer h.shape}
  {hh : (1 : ℕ∞) ≤ O.level} {I : Type} {b : I → Wall.Badge h.shape (l.roster Unit).home}
  {K : Type} [Fintype K] [Fintype I]

variable (M : Meal w hh b K)

def share := M.η * (Offset.Haar S.n F S.b).real M.Ω

def target (d : fan.Dial) := M.share * M.m.target d

def margin (s : Spark l) := s.v * M.m.κ

def charge (s : Spark l) (d : fan.Dial) (e : ℝ) :=
  e * M.margin s * (1-e-e^2) ^ (h.shape.dim + h.shape.dim) * M.target d

structure Prepared (s : Spark l) (r : ℝ) : Prop where
  η : 0 ≤ M.η
  H : 0 ≤ M.H
  κ : 0 ≤ M.m.κ
  menu : M.m.Prepared b
  serves (i) : (M.g i).Prepared s.t s.v M.m.κ r M.H (b i).twin (M.apron i).A
  seasoned : ∃ C, ∀ i, M.m.Seasoned (b i) (M.g i) C

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal
