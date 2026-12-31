module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Schedule

/-!
# Flight

A particularly simple advancing motion. We can test on words and lift
using horizontal windlasses: the motion acts through passive steps and an
inventory fitting before the given markers. This is also useful for moving
the test along a lens, since it suffices to test only one context per
pose and mass. A single-role restriction allows inclusion in an edict
retaining an exterior lane of roles for the tester.

We use external fee parameters; the same movement can work at multiple
fees and for multiple stations (e.g., on an axis and on the joint palette).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube

variable {I : Type}

structure Flight (M : Machine I) (n : ℕ) where
  q : Motion M n
  Y : Fin n → I → Tokens
  f (j) : StepOp (Y j) (ped q)

variable {M : Machine I} {n : ℕ} {D ι : Type}

/-- Exact fee, no year variation. -/
def fare (I : Type) (w : Qty) (b : D) : Entry I D :=
  ⟨w, fun _ => w, b⟩

namespace Flight

variable (φ : Flight M n)

abbrev ped : Battery M := PIT.ped φ.q

abbrev all : I → Tokens := full φ.Y

def launch (w : Qty) (b : D) : Launch M D :=
  ⟨n, fare I w b, φ.q⟩

def load (v : Vtx n) : Batch M.N :=
  fun i => .single ((φ.q i).atV v)

def path {v v' : Vtx n} (e : v ≤ v') : MX M (φ.load v) (φ.load v') :=
  fun i j _ _ => (φ.q i).walk j e

/-- Cube, after placement. -/
@[instance_reducible]
def box (v : Viewer M) (a : Batch M.N) : Box M n where
  obj z := a.mul (φ.load z)
  edge _ _ e := ((φ.path e.le).wl a).tape v.mask

/-- Cube of word steps with the same flight. -/
def tour (A : Vtx n → I → Tokens) (E : Battery M) :=
  strideBox φ.f A E

/-- Flight eligible at a station. -/
structure Valid (s : Station I) (w : Qty) : Prop where
  sound : ∀ᶠ i in s.U.f, (φ.q i).Sound
  performs : Performs s φ.q φ.f
  setup : Schedule.SetUp s (fare I w ()) φ.Y φ.ped
  plain : ∀ᶠ i in s.U.f, ∀ j, (φ.Y j i).Plain
  gain : ∀ᶠ i in s.U.f, ∀ z, (φ.q i).gain z = deg (fill φ.Y z i)
  single : ∃ j : I → ℕ, ∀ᶠ i in s.U.f, ∀ t ∈ φ.all i, t.addr.role = j i

/-- License as unary movement at pitch. -/
def Runs [AddCommGroup D] (s : Station I) (o : Office M D) (h : Heading D ι)
    (w : Qty) (b : D) : Prop :=
  RunsFee s s.Open o.duo h w b (fun j => Op.ofStep (φ.f j))

/-- Reserve clear of inventory A, using roles r. -/
structure Free (U : UFrame I) (r : Roles I) (A : I → Tokens) : Prop where
  apart : ∀ᶠ i in U.f, Disjoint (A i) (φ.all i)
  roles : ∀ᶠ i in U.f, ∀ t ∈ φ.all i, t.addr.role ∈ r i

end Flight

/-- A policy on eligible flights, typically the flights running at
an axis station as unary motions for a prescribed width and fee.
In the bare case (also the axis opposite a paid one) use fee zero and
in the paid case fee = yaw advance. -/
structure Route (M : Machine I) where
  pitch : Qty → ℚ → Prop
  admits : Qty → ℚ → {n : ℕ} → Flight M n → Prop

/-- Route constructor: advance of the horizontal appointment is given
by the underlying fee (zero in the bare case). -/
def route [AddCommGroup D] (s : Station I) (o : Office M D) (h : Heading D ι)
    (pitch : Qty → ℚ → Prop) (axisFee : ℚ → D) : Route M where
  pitch := pitch
  admits w b _ φ := φ.Valid s w ∧ o.endorsed s s.Open h (fare I w (axisFee b)) φ.q

def Route.Works (r : Route M) (w : Qty) (b : ℚ) (φ : Flight M n) :=
  r.pitch w b ∧ r.admits w b φ

/-- Eligible flights are cofinal. Can ask for additional properties
(e.g., passing a wage test). -/
def Abundance (U : UFrame I) (r : Route M)
    (good : Qty → ℚ → {n : ℕ} → Flight M n → Prop := fun _ _ _ _ => True) :=
  ∀ w b, r.pitch w b → ∀ d, ManyRoles U d → ∀ A, RoleSpare U A →
    ∃ n, ∃ φ : Flight M n, r.admits w b φ ∧ φ.Free U d A ∧ good w b φ

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
