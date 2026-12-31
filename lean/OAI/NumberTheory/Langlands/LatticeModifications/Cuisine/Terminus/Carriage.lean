module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Par
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Insurance

/-!
# Paid train carries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide XP Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {σ : Theme I} {τ : Theme J}
variable {x : Years K σ} {y : Years K τ}
variable {U : UFrame I} {V : UFrame J}
variable {F : Face} {t : Twin} {p : x.Buttons} {s : ℕ → ℕ} {m : σ.Records}
variable {α : Type}

variable [GeneralizedBooleanAlgebra Z]
variable {H : Face} {n : τ.Records}
variable {D : Map α} {a : Cart x U F m Z α} {b : Cart y V H n Z α}
local notation "X" => x.harbor U F m
local notation "Y" => y.harbor V H n

namespace Train

variable {c : ℝ} (f : Train D a b c)
include f

theorem left : Stop D a := f.elim fun _ g => g.left

theorem right : Stop D b := f.elim fun _ g => g.right

theorem awards (i : α) (r : Wage.Rates Z) :
    Awarded X (a.wage D i) r ↔ Awarded Y (b.wage D i) r := by
  obtain ⟨_,g⟩ := f
  exact awarded_iff g.left.purse g.right.purse (g.left.circulates i) (g.right.circulates i)
    (Classical.choice g.bridge) g.pass (g.tie i)

theorem pays (i : α) {r r' : Wage.Rates Z}
    (par : ∀ q z, D.pose i q z → Par c q z r r') :
    (a.wage D i).Pays (m.station U F) r ↔ (b.wage D i).Pays (n.station V H) r' := by
  obtain ⟨_,g⟩ := f
  exact pays_iff g.left.purse g.right.purse (g.left.circulates i) (g.right.circulates i)
    (Classical.choice g.bridge) g.pass (g.tie i) (fun q z h =>
      ⟨_,g.volume _ (D.width i q z h), par q z h⟩)

theorem pays_adjust (i : α) (r : Wage.Rates Z) :
    (a.wage D i).Pays (m.station U F) r ↔
      (b.wage D i).Pays (n.station V H) (adjust (fun _ => c) r) := by
  obtain ⟨_,g⟩ := f
  exact pays_adjust_iff g.left.purse g.right.purse (g.left.circulates i) (g.right.circulates i)
    (Classical.choice g.bridge) g.pass (g.tie i) g.volume

theorem covers (i j : α) (R : Z → Qty → ℚ → ℚ → Prop) :
    Coverage X a.recipe (a.wage D i) (a.wage D j) R ↔
      Coverage Y b.recipe (b.wage D i) (b.wage D j) R := by
  obtain ⟨_,g⟩ := f
  exact coverage_iff g.left.purse g.right.purse (Classical.choice g.bridge) g.pass R
    (g.left.circulates i) (g.right.circulates i) (g.tie i)
    (g.left.circulates j) (g.right.circulates j) (g.tie j)

end Train

open scoped Wage

section
variable {l : Lot K I}

def Earn (l : Lot K I) (w : Wage l.U l.v.lamp Z) (q : Qty) (z : ℚ) (Ω : Z) (r : ℝ) :=
  ∀ {a y d c}, Ship l q a y d c → len _ (w.earns Ω q z a) = c * r

theorem Bank.earn {wide} {w : Wage l.U l.v.lamp Z} (X' : Bank l t w.recipe wide)
    {q} (width : wide q) (z : ℚ) (Ω : Z) {ρ r : ℝ} (abs : X'.vol q * ρ = r) :
    Earn l w q z Ω r ↔ TracksValue l w.recipe Ω q (w.cut q z) ρ := by
  let := X'.ci
  obtain ⟨_,g,-⟩ := X'.live
  constructor
  · intro h a y d c s
    have rev := g.earns width s
    rw [tally_wage X'.av rev, h s, X'.worth.price s, mul_assoc, abs]
  intro h a y d c s
  have rev := g.earns width s
  rw [← tally_wage X'.av rev, h s, X'.worth.price s, mul_assoc, abs]

end

theorem Train.earn {c} (f : Train D a b c) (i : α) {q z} (pose : D.pose i q z)
    (Ω : Z) (r : ℝ) :
    Earn X (a.wage D i) q z Ω r ↔ Earn Y (b.wage D i) q z Ω (c * r) := by
  obtain ⟨_,g⟩ := f
  let l := g.left.purse
  have w := D.width i q z pose
  have eq : l.vol q * (r / l.vol q) = r :=
    mul_div_cancel₀ _ (l.pos (l.white w)).ne'
  rw [l.earn w z Ω eq, g.right.purse.earn w z Ω
    (ρ := r / l.vol q) (r := c * r) (by rw [g.volume q w, mul_assoc, eq])]
  exact tracksValue_iff l.toDock g.right.purse.toDock (Classical.choice g.bridge) g.pass Ω w
    ((g.left.circulates i).steady pose) ((g.right.circulates i).steady pose)
    ((g.tie i).compares pose)

/-- Sparse tests to establish a single earned value. -/
theorem Bank.earn_of_sparse {l : Lot K I} {wide} {w : Wage l.U l.v.lamp Z}
    (L : Bank l t w.recipe wide) (W : Circulates l t wide w)
    {q z} (pose : w.pose q z) (Ω : Z) (r : ℝ)
    (tests : ∀ c : ℝ, 0 < c → ∃ a y d, Ship l q a y d c ∧
      len _ (w.earns Ω q z a) = c * r) :
    Earn l w q z Ω r := by
  let := L.ci
  have ww := W.wide pose
  have eq : L.vol q * (r / L.vol q) = r :=
    mul_div_cancel₀ _ (L.pos (L.white ww)).ne'
  apply (L.earn ww z Ω eq).mpr
  refine (L.regular Ω ww (W.steady pose) (steady_bot _ _ _)).formula L.toGeo ?_
  intro _ c pos
  obtain ⟨_,_,_,ship,earn⟩ := tests c pos
  refine ⟨_,_,_,ship,?_⟩
  obtain ⟨_,g,-⟩ := L.live
  rw [tally_wage L.av (g.earns ww ship),earn,L.worth.price ship,mul_assoc,eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
