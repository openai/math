module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CapsuleScan
public import OAI.NumberTheory.Langlands.LatticeModifications.ScopeScan
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Reading all sky clearances with one scanner

The special choice of gauge extends the tests that hold ultimately
for any fixed quantile, uniformly in lattice threshold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule
open Filter
open scoped Ac

set_option autoImplicit false

universe u

variable [GenericKit.{0}]
  {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}
  (c : Capsule C sites) (v : Viewport U)

abbrev dials (i : I) := ℝ × Sb (c.bus v i)
abbrev Dials := Σ i, c.dials v i

def ray (H : ℝ) (q : c.Dials v) :=
  c.scan q.1 (v.W q.1) (v.width q.1 * H) q.2.1 q.2.2

lemma ray_mem {H : ℝ} (hH : 0 ≤ H) {q : c.Dials v} (hw : v.width q.1 * H ≤ v.W q.1)
    (ha : 0 < q.2.1) (x) :
    c.ray v H q x ∈ Set.Icc 0 (v.width q.1 * H) :=
  c.scan_mem (mul_nonneg (v.width_pos _).le hH) hw ha

def scope (H : ℝ) : ScopeScan sites (c.dials v) where
  value i q x := c.ray v H ⟨i,q⟩ x / v.width i
  test :=
    { sets := {s | ∀ α ∈ Set.Ioc (0:ℝ) (1/4), ∀ᶠ i in U.f, ∀ T : Sb (c.bus v i), ⟨i,α,T⟩ ∈ s}
      univ_sets := fun _ _ => .of_forall fun _ _ => Set.mem_univ _
      sets_of_superset := fun hs sub _ ha => (hs _ ha).mono fun _ h t => sub (h t)
      inter_sets := fun h g _ ha =>
        ((h _ ha).and (g _ ha)).mono fun _ e t => ⟨e.1 t, e.2 t⟩ }

variable [Serre.Available.{u}]

abbrev Beacon (hv : c.Valid U) (a : (c.sound v).Pic (c.bus v)) (H : ℝ)
    (V : UFrame (c.Dials v)) :=
  (c.scope v H).Reads (c.book hv v).book.surface a Set.univ H V

variable {c v} {hv : c.Valid U} {a : (c.sound v).Pic (c.bus v)} {H : ℝ}
  {V : UFrame (c.Dials v)}

lemma Beacon.follows (h : c.Beacon v hv a H V) {P : c.Dials v → Prop}
    (hp : ∀ α ∈ Set.Ioc (0:ℝ) (1/4), ∀ᶠ i in U.f, ∀ T : Sb (c.bus v i), P ⟨i,α,T⟩) :
    ∀ᶠ q in V.f, P q :=
  h.test hp

lemma Beacon.range (h : c.Beacon v hv a H V) (hH : 0 ≤ H) :
    ∀ᶠ q in V.f, ∀ x, c.ray v H q x ∈ Set.Icc 0 (v.width q.1 * H) :=
  h.follows fun _ ha => (v.wide H).mono fun _ hw _ => c.ray_mem v hH hw ha.1

lemma Beacon.high (h : c.Beacon v hv a H V)
    {s : Set (Σ i, sites i)} {d b : ℝ}
    (hit : (c.book hv v).book.surface.Covers a (U.sees s) (fun _ => d))
    (hd : d ≤ H) (hb : b < d) :
    ∀ᶠ q in V.f, ∀ x, ⟨q.1,x⟩ ∈ s → v.width q.1 * b ≤ c.ray v H q x :=
  ((h.law (Set.subset_univ _) hd).mp hit b hb).mono fun _ g _ hx =>
    (le_div_iff₀' (v.width_pos _)).mp (g _ hx)

lemma Beacon.fails (h : c.Beacon v hv a H V)
    {s : Set (Σ i, sites i)} {d : ℝ}
    (miss : ¬ (c.book hv v).book.surface.Covers a (U.sees s) (fun _ => d))
    (hd : d ≤ H) :
    ∃ b < d, ∀ᶠ q in V.f, ∃ x, ⟨q.1,x⟩ ∈ s ∧ c.ray v H q x < v.width q.1 * b := by
  obtain ⟨b, hb, g⟩ := h.low (Set.subset_univ _) hd miss
  refine ⟨_, hb, g.mono ?_⟩
  rintro q ⟨x, hx, lt⟩
  exact ⟨x, hx, (div_lt_iff₀' (v.width_pos _)).mp lt⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac
set_option autoImplicit false

universe u

class BeaconAPI : Prop where
  exists_beacon [GenericKit.{0}] [Serre.Available.{u}]
      {I : Type u} {U : UFrame I} [U.CI]
      {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
      [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
      {sites : I → Type} (c : Capsule C sites) (v : Viewport U)
      (hv : c.Valid U) (a : (c.sound v).Pic (c.bus v)) (H : ℝ) (hH : 0 < H) :
      ∃ V, c.Beacon v hv a H V

namespace Capsule

export BeaconAPI (exists_beacon)

end Capsule
end OAI.NumberTheory.Langlands.LatticeModifications
