module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hopper

/-!
# Depth-controlled arrays for the Wand

Unary ordinary-slot hopper in physical rather than envelope form.
`arrays` in `ArrayClosure` supplies the batches defined here.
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

/-- Depth coefficient at tier n; also used as an absolute depth for tag agreement. -/
def gauge (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma gauge_pos (n) : 0 < gauge n := by unfold gauge; positivity

/-- Controlled pose at width u, including on offset sites. -/
structure Ready (r : Station I l y) (A : Badges) (n : ℕ) (u : ℝ) (i : I)
    (x : r.poses A i) : Prop where
  allows : r.Allows A n i x
  anchored : x.Anchored (gauge n * u) n
  label (b : Badge) (hb : b ∈ A) :
    (x.site (r.s i) b (Finset.mem_image_of_mem _ hb)).label ∈ S.levels n
  clear (b : Badge) (hb : b ∈ A) :
    (x.site (r.s i) b (Finset.mem_image_of_mem _ hb)).plate.Clear n (gauge n * u)
  shallow (b : Badge) (hb : b ∈ A) :
    (x.site (r.s i) b (Finset.mem_image_of_mem _ hb)).plate.Shallow (gauge n)

variable [GenericKit.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

/-- Cost and revenue of an array; all measured at a single index. -/
structure Batch (r : Station I l y) (A : Badges)
    (c : Capsule C (r.poses A)) (ρ w : ℝ) (n : ℕ) (u B : ℝ)
    (i : I) {L : ℕ} (x : Fin L → r.poses A i) : Prop where
  ready (j) : Ready r A n u i (x j)
  cost : L * c.mass i ≤ B * c.unit i
  earns : ρ * u * w * c.unit i ≤
    rk (Finset.univ.sup fun j => genTail u (ρ * u) (c.cut i (x j)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
