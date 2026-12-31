module

public import OAI.NumberTheory.Langlands.LMS.Data
public import OAI.NumberTheory.Langlands.RegMul
public import OAI.Topology.Langlands.TestFamily.Saturation

/-!
# Test family for Gaussian extension

In each candidate we have the sorts (site, starting row).
For testing we actually use one combined sort, a tuple `TestPad`
of two centered points for each sort.
Tests can access countably many such tuples (the 'context') plus
one further tuple. A single test is simple (e.g., distance equality);
for example by reflecting many tests at once we can ask for a point
with given distances to countably many given points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open Topology.Langlands

open EN

variable {V : Type} {n : V → ℝ}
  {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : Stage C n} {T : Stage D n}

namespace Candidate

variable (k : Candidate S)

structure TestPad where
  pt (b : Bool) (p : RefSite V) (A : Row C) : k.Pt p A
  centered (b p A) : (k.sys p).Centered (pt b p A)

abbrev Arg := ℕ × Bool

inductive Query (S : Stage C n)
  | seed (p : RefSite V) {A} (z : S.sys p A) (hz : (S.sys p).Centered z) (d : ℝ)
  | act (p : RefSite V) {A B : Row C} (e : Row.Iso A B) (i : Arg) (d : ℝ)
  | sun (p : RefSite V) (A : Row C) (i : Arg)
  | mul (p : RefSite V) (A B : Row C) (i j : Arg)
  | J (p : RefSite V) (A : Row C) (i : Arg) (r : ℝ)
  | height (A : Row C) (h : EReal)
  | split (p : RefSite V) (A B : Row C) (i : Arg) (d : ℝ)


def see : Query S → (ℕ → k.TestPad) → k.TestPad → Prop
  | .seed p z _ d, _, y =>
    dist (y.pt false p _) (k.j.map p z) = d
  | .act p e i d, x, y =>
    dist (y.pt false p _) ((k.sys p).act (k.reg.iso e) ((x i.1).pt i.2 p _)) = d
  | .sun p A i, x, y =>
    y.pt false p A = k.T.sun p ((x i.1).pt i.2 .gen A)
  | .mul p A B i j, x, y =>
    y.pt false p (A * B) =
      (k.sys p).regMul k.reg ((x i.1).pt i.2 p A) ((x j.1).pt j.2 p B)
  | .J p A i r, x, y =>
    k.T.J p (y.pt false .gen A) ((x i.1).pt i.2 p A) = r
  | .height A h, _, y =>
    k.T.ht.h (y.pt false .gen A) ≤ h
  | .split p A B i d, x, y =>
    dist ((x i.1).pt i.2 p (A * B))
      ((k.sys p).regMul k.reg (y.pt false p A) (y.pt true p B)) = d

end Candidate

@[instance_reducible]
def tests (S : Stage C n) : TestFamily (Candidate S) where
  X := Candidate.TestPad
  Test := Candidate.Query S
  Tag := Bool → RefSite V → Row C → Gauge
  see := Candidate.see
  fit _ t x := ∀ b p A, (t b p A).Fits (x.pt b p A)

/-- In a candidate, distinguish a nonempty set of pads
with positive test reflection. -/
structure Hull (k : Candidate S) where
  names : Set k.TestPad
  nonempty : names.Nonempty
  reflects : S.tests.Reflects k names

variable {k : Candidate S}

/-- Distinguished points in the hull. -/
def Hull.Named (H : Hull k) (p : RefSite V) {A} (x : k.Pt p A) : Prop :=
  ∃ m ∈ H.names, ∃ b, m.pt b p A = x

theorem tests_hull (hc : S.tests.Compact) :
    ∃ k : Candidate S, Nonempty (Hull k) := by
  obtain ⟨k, t, h, hne⟩ := hc.exists_reflects
  exact ⟨k, ⟨⟨t, hne, h⟩⟩⟩

end OAI.NumberTheory.Langlands.LMS.Stage
