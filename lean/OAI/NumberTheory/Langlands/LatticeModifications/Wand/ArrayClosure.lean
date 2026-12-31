module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.ArrayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Trim
import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Geometry
import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Extract

/-!
# From hopper to microscopic arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open CategoryTheory.Langlands

open Filter _root_.Topology
open scoped Ac

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

variable [GenericKit.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

variable [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
    {f : Fleet R p} [U.CI]

/-- Width goes to zero after fixing the tier, before fixing the array budget and
going far out in the microscopic filter. Require revenue at height ρu
within window u. -/
theorem arrays (hopper : f.Hopper l)
    (r : Station I l y) (D : ∀ i, Vox R p (C i)) {P : Reserve} {A : Badges}
    (has : ∀ i, f.has (D i)) (slot : ∃ k, A.slots = {k})
    (hr : r.Valid U A) (ord : ∀ z ∈ A.slots, (y z).Ordinary) (live : r.Live U P A)
    (hv : (r.capsule D (f.gears S.chassis) P A).Valid U)
    {ρ w : ℝ} (pos : 0 < ρ) (le : ρ ≤ 1) (lt : w < r.s0.wage r.x P A) :
    ∀ᶠ n in atTop, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ B in atTop, ∀ᶠ i in U.f,
      ∃ L, ∃ x : Fin L → r.poses A i,
        Batch r A (r.capsule D (f.gears S.chassis) P A) ρ w n u B i x := by
  obtain ⟨a, wa, ha⟩ := exists_between lt
  let v := Viewport.one U
  have one (i) : v.width i = 1 := rfl
  let c := r.capsule D (f.gears S.chassis) P A
  obtain ⟨m,d,hd,h⟩ := hopper r D has slot hr ord live one hv a ha
  filter_upwards [raise hr m (mul_pos hd pos)] with n hn
  filter_upwards [eventually_nhdsGT_zero_mul_left pos h, self_mem_nhdsWithin] with u fee up
  have bound := (mul_lt_mul_of_pos_left wa (mul_pos pos up)).trans_le fee
  filter_upwards [extract c hv v one (mul_le_of_le_one_left up.le le) bound] with B hb
  filter_upwards [hn, hb] with i good hi
  obtain ⟨L,x,hx,cost,earns⟩ := hi
  refine ⟨L, x, fun j => good u up.le _ ?_, cost, earns⟩
  rw [mul_assoc]
  exact hx j

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
