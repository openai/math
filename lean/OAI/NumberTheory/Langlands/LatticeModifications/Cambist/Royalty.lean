module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Debit
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lounge

/-!
# A fixed pitch, Cantillation and carrier toll condition
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Supply PIT Cuisine Tide Stereo

/-- Chamber face and bay on one side of a twin. -/
abbrev side (t : Twin) (b : Bool) := if b then t.fy else t.fx

variable {t : Twin}

def bay (s : Strait t) : (b : Bool) → Bay (side t b)
  | false => s.left
  | true => s.right

/-- Lease at slope `a`; active side `b`; total width `x`; XP yaw `z`. -/
abbrev lease (s : Strait t) (a : ℚ) (b : Bool) (x : Qty) (z : ℚ) :=
  Aim s.Wide (bay s b) a x z

/-- Lane slot selector. -/
def slot (t : Twin) (b : Bool) := if b then t.y else t.x

abbrev slots (t : Twin) (b : Bool) : Finset ℕ := {slot t b}

lemma lane_bay (s : Strait t) (b : Bool) :
    lane (bay s b) = slots t b := by cases b <;> rfl

lemma avenue {s : Strait t} (h : s.Sound) (b : Bool) :
    Avenue t.face s.Wide (bay s b) (bay s (!b)) := by
  cases b
  · exact strait_avenue h
  · exact (strait_avenue h).symm

open Wall FieldSetup

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p}


section numeric
variable (g : Rise l Unit)
  (m : Brocade (g.shape g.base))
  (f : S.FanMap)
  (w : S.clock.Panel → ℝ) (j : ℚ)

open Ribbon

/-- Debit on total clock span. -/
def debit (v : S.clock.Panel → ℝ) (z : ℝ) :=
  Ribbon.debit (q := Filigree.peak g) (b := g.neutral () false)
    m f.mass w j v z

def raw (w : S.clock.Panel → ℝ) (j : ℚ) (v : S.clock.Panel → ℝ) :=
  S.clock.contact w (S.clock.signed v) j

def span (S : FieldSetup K) (F : Face) (c : Col → S.clock.Color) (x : Qty) :=
  S.clock.span (S.clock.polar (fun i : F => c i) (fun i => x i))

def area (Ω : Worth.Mask S) := (Offset.Haar S.n K S.b).real Ω

/-- Mask royalty at spoke width `v`, unary yaw `z`. -/
def royalty (v : S.clock.Panel → ℝ) (z : ℝ) (Ω : Worth.Mask S) :=
  area Ω * (raw w j v - debit g m f w j v z)

/-- Planner income. -/
def xi (F : Face) (c : Col → S.clock.Color)
    (x : Qty) (z : ℚ) (Ω : Worth.Mask S) :=
  royalty g m f w j (span S F c x) z Ω

lemma continuous_royalty (v : S.clock.Panel → ℝ) (Ω : Worth.Mask S) :
    Continuous (fun z => royalty g m f w j v z Ω) :=
  continuous_const.mul (continuous_const.sub
    (debit_continuous _ _ _ continuous_const continuous_const continuous_id))

lemma continuous_xi (F : Face) (c : Col → S.clock.Color)
    (x : Qty) (Ω : Worth.Mask S) :
    Continuous (fun z => xi g m f w j F c x z Ω) :=
  (continuous_royalty ..).comp Rat.continuous_coe_real

end numeric

/-- Orientation from the other side toward side `b`, reversing the offset
if side `b` is X. -/
def toward (b : Bool) (f : Offset S.n K) := if b then f else f⁻¹

/--
Sufficient carrier condition. Direction `b→!b` means that the paid
range at the (higher) charge `z` on `b` should be included in that at
charge `z'` on `!b`. Slides **from** the other plaque.

We request slides over the closure of the mask.
-/
def cross (w : S.clock.Panel → ℝ) (j : ℚ)
    (p : Bool → S.FanMap) (b : Bool) (z z' : ℚ) (Ω : Worth.Mask S) :=
  (∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (∀ i, θ ≤ w i) ∧
    j ≤ ((z : ℝ) - z') * θ) ∧
  ∀ f ∈ closure (Ω : Set _), (p (!b)).Slides (p b) (toward b f)

lemma cross_add {w : S.clock.Panel → ℝ} {j p b z z' Ω} (d : ℚ) :
    cross w j p b (z + d) (z' + d) Ω ↔ cross w j p b z z' Ω := by
  simp [cross]

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
