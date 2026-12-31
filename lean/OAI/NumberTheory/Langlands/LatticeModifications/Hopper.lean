module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Frost

/-!
# Hoppers: domains with linear depth

Unary-slot saturation sharpening for ordinary slots. The width here
is exactly that of `WageShelfLaw`; the new depth management is for
arbitrarily small **pressure heights** within that width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

namespace Station

variable {l : S.Scope p} {I : Type*} {y}
  (r : Station I l y) (U : UFrame I) (A : Badges) (n : ℕ) (d : ℝ)

/-- Tier with controlled anchoring depth and denominators.
`clear` applies also after any offset, since the vertex reps
don't depend on the adelic label. -/
structure Hop (i : I) (x : r.poses A i) : Prop where
  allows : r.Allows A n i x
  anchored : x.Anchored d n
  clear (z s) : ((x.pair z).site s).plate.Clear n d

def hopper : Set (U.Sky (r.poses A)) :=
  U.sees {x | r.Hop A n d x.1 x.2}

lemma isClopen_hopper : IsClopen (r.hopper U A n d) :=
  U.isClopen_sees _

variable {r U A n d} {m : ℕ} {e : ℝ}

lemma Hop.mono {i x} (h : r.Hop A n d i x) (hn : n ≤ m) (hd : e ≤ d) :
    r.Hop A m e i x :=
  ⟨h.allows.mono hn, h.anchored.mono hd hn, fun z s => ((h.clear z s).mono hn).mono_depth hd⟩

lemma hopper_mono (hn : n ≤ m) (hd : e ≤ d) :
    r.hopper U A n d ⊆ r.hopper U A m e :=
  U.sees_mono fun _ h => Hop.mono h hn hd

lemma hopper_subset_home (hd : 0 < d) :
    r.hopper U A n d ⊆ r.Home U A := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
  let k := max n m
  have : ((k : ℝ) + 1)⁻¹ ≤ d := by
    rw [← one_div]
    refine le_trans ?_ hm.le
    gcongr
    exact le_max_right ..
  refine Set.Subset.trans ?_ (Set.subset_iUnion _ k)
  apply U.sees_mono
  rintro _ ⟨h, a, -⟩
  exact ⟨h.mono (le_max_left ..), a.mono this (le_max_left ..)⟩

end Station

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}

/-- Arbitrarily good lower performance at small heights on hoppers of linear depth.
Quantifiers to `hv` as in `ShelfSingle`, with the slot ordinary. -/
def Fleet.Hopper (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    (D : ∀ i, Vox R p (C i)) {v : Viewport U} {P A},
    (∀ i, f.has (D i)) →
    (∃ k, A.slots = {k}) →
    r.Valid U A → (∀ z ∈ A.slots, (y z).Ordinary) → r.Live U P A →
    (∀ i, v.width i = 1) →
    ∀ hv,
    ∀ x < r.s0.wage r.x P A, ∃ n, ∃ d > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * x ≤ rk (((r.capsule D (f.gears S.chassis) P A).dialTone hv v).env
        (r.hopper U A n (d*t)) fun _ => t)

end OAI.NumberTheory.Langlands.LatticeModifications
