module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Monic
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Saddle

/-!
# Peak geometry price ingredients

The ceremony uses strictly symbolic joint geometry and DOES NOT yet
ask for tester-defined readings. This includes its balance request,
possibly empty. The constants in this API matter when making many
requests (uniformity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab Wall Supply

/-- A unary measurement bill: linear combination of scripts. -/
structure Invoice {σ : Type} {L : Lab σ} (d : Direction L) where
  I : Type
  s : Finset I
  script : I → d.desk.Script
  weight : I → ℂ

namespace Invoice
variable {σ : Type} {L : Lab σ} {d : Direction L}

def Eligible (p : Invoice d) := ∀ i ∈ p.s, d.Eligible (p.script i)

/-- Read any function of a script linearly. -/
def read (p : Invoice d) (f : d.desk.Script → ℂ) : ℂ :=
  ∑ i ∈ p.s, p.weight i * f (p.script i)

/-- Empty bill. -/
def empty (d : Direction L) : Invoice d := ⟨Unit,∅,fun _ => [],0⟩

theorem empty_eligible : (empty d).Eligible := fun _ h => False.elim (Finset.notMem_empty _ h)

@[simp] lemma read_empty (f) : (empty d).read f = 0 := Finset.sum_empty

end Invoice

/-- Joint bill: finitely additive on subunions of a finite set. -/
structure Bill (d : Desk) where
  J : Type
  t : Finset J
  script : Set J → d.Script

/-- Cheapo control of all subunions. -/
structure Budget where
  tag : RateTag
  r : ℝ

namespace Bill

variable {σ : Type} {L : Lab σ}

structure Valid (d : Direction L) (b : Bill d.desk)
    (B : Budget) (y : d.desk.ι → ℝ) : Prop where
  cheap (s : Set b.J) : s ⊆ b.t → d.Cheap (b.script s) B.tag B.r y
  blend (s t : Set b.J) : s ∪ t ⊆ b.t → Disjoint s t →
    d.desk.Blend (b.script (s ∪ t)) (b.script s) 1 (b.script t)

variable {d : Direction L} {Q : Desk}

/-- How a unary invoice is mapped to a joint bill.
Each script designates a subset of the joint finite set. -/
structure Entry (b : Bill Q) (p : Invoice d) where
  mark : p.I → Set b.J

variable {b : Bill Q} {p : Invoice d}

def Entry.weight (e : b.Entry p) (j : b.J) : ℂ :=
  ∑ i ∈ p.s, (e.mark i).indicator (fun _ => p.weight i) j

structure Entry.Good (e : b.Entry p) (f : d.desk.Hom Q) : Prop where
  eligible : p.Eligible
  sub (i) : i ∈ p.s → e.mark i ⊆ b.t
  agree (i) : i ∈ p.s → Q.Agree (f.script (p.script i)) (b.script (e.mark i))

end Bill

variable {r : Roster} {S : Shape r} {F G J : Face}
  {X : Counter S G} {Y : Counter S J} {m : Mount S F}

/-- Alignment of one pair of invoices with discrepancy budget δ.
Scripts of the joint partition are all payable from an aperture of one
unit of the X horizontal direction. This is how we will budget the
*valuation* discrepancy, up to a factor depending just on B and the
total dimension. -/
def Balanced {s : Saddle m X Y} {hx hy C} (g : s.Good hx hy C)
    (p : Invoice X.dir) (q : Invoice Y.dir) (B : Budget) (δ : ℝ) : Prop :=
  (p = .empty _ ∧ q = .empty _) ∨
  ∃ (b : Bill m.Q.desk) (l : b.Entry p) (r : b.Entry q),
    Bill.Valid m.Q.dir b B (m.Q.hor (m.inlet G (qr hx))) ∧
    l.Good (g.left.good.deskHom g.mount.healthy) ∧
    r.Good (g.right.good.deskHom g.mount.healthy) ∧
    ∀ j ∈ b.t, ‖l.weight j - r.weight j‖ ≤ δ

/-- Peak arithmetic ingredients. Parameters μ (monic budget),
B (charge budget), d and C enter uniform constants. -/
structure Ceremony (s : Saddle m X Y) (hx : G → ℚ) (hy : J → ℚ)
    (d : ℕ) (C : ℚ) (μ : ℝ) (B : Budget) (δ : ℝ)
    (p : Invoice X.dir) (q : Invoice Y.dir) : Prop where
  good : s.Good hx hy C
  μ_pos : 0 < μ
  monic : m.Monic d hx μ
  nonneg : 0 ≤ δ
  balanced : Balanced good p q B δ

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
