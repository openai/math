module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Guild
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Loupe
public import OAI.NumberTheory.Langlands.LatticeModifications.Venue
public import OAI.NumberTheory.Langlands.Jordan

/-!
# Plinths: assay locations for local boxes

Single-slot rectangular boxes sweeping over one offset footprint.
Both marking and pivot can vary. The origin for depth measurements
can be fixed, e.g. at deep depths in a crossing.

Use `X : Plinth r.v k` for slot number `k` at a station `r`.
`X.zone i d` is a box at relative depth `d`; we will generally
use `d = R • z` for some scale `R`, `z ∈ X.cone`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open FieldSetup MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

/-- Offset shift of the label at the center of a box. -/
def FieldSetup.Scope.Quake.Loupe.addr {q : l.Quake} {w : S.Reading}
    (r : q.Loupe w) (g : Offset S.n F) : AutoSpace S.n F :=
  (Offset.adel g)⁻¹ • r.center.label

/- Conditions for rectangular-box geometry: compatibly native or
using both outgoing readings at a crossing. -/
namespace FieldSetup.QuakeShape

def Parallel (a : S.QuakeShape) (w : S.Reading) : Prop :=
  ∃ i j, a.Adjacent i j ∧ w (.inl i) = false ∧ w (.inl j) = true ∧
    ∀ k, k ≠ .inl i → k ≠ .inl j → w k = false

def Accepts (a : S.QuakeShape) (w : S.Reading) (side : Bool) : Prop :=
  (∃ b, (b = side ∨ a.Ordinary) ∧ w = fun _ => b) ∨ a.Parallel w

end FieldSetup.QuakeShape

@[ext]
structure Plinth (v : I → Venue l y) (k : ℕ) where
  reading : S.Reading
  /-- Origin for depth. -/
  base : S.clock.Osc → ℝ
  /-- Archimedean offset mask; needn't include the identity. -/
  mask : Jordan (Offset.Haar S.n F S.b)
  /-- Pivot and base marking. Need only be available eventually. -/
  root : ∀ i, Option (((v i).quake k).Loupe reading)

namespace Plinth

variable {v : I → Venue l y} {k} (X : Plinth v k)

def reindex (f : J → I) : Plinth (v ∘ f) k where
  reading := X.reading
  base := X.base
  mask := X.mask
  root j := X.root (f j)

def area : ℝ := (Offset.Haar S.n F S.b).real X.mask

lemma area_nonneg : 0 ≤ X.area := MeasureTheory.measureReal_nonneg

abbrev cone := (y k).cone X.reading p

/-- `cost` is a lower bound on acceptable initial depth slack (in a crossing).
For an ordinary shape no fixed slack is needed. -/
def SetBack (cost : ℝ) : Prop :=
  ((y k).Ordinary ∧ X.base = 0) ∨ (y k).Clear X.reading p cost X.base

lemma setBack_mono {X : Plinth v k} {c c' : ℝ} (h : X.SetBack c) (hle : c' ≤ c) :
    X.SetBack c' :=
  h.imp_right (fun hc => hc.mono_margin hle)

/-- Box with specified offset set. -/
def zoneOn (i : I) (Ω : Set (Offset S.n F)) (d : S.clock.Osc → ℝ) :
    Set ((v i).quake k).Pair :=
  {x | ∃ r ∈ X.root i, x ∈ r.shell (X.base + d) ∧ x.label ∈ r.addr '' Ω}

def zone (i d) := X.zoneOn i X.mask d

lemma mem_zoneOn {i Ω d x} {r} (hr : r ∈ X.root i) :
    x ∈ X.zoneOn i Ω d ↔ x ∈ r.shell (X.base + d) ∧ x.label ∈ r.addr '' Ω := by
  change X.root i = some r at hr
  simp [zoneOn, hr]

lemma mem_zone {i d x} {r} (hr : r ∈ X.root i) :
    x ∈ X.zone i d ↔ x ∈ r.shell (X.base + d) ∧ x.label ∈ r.addr '' X.mask :=
  X.mem_zoneOn hr

lemma zoneOn_mono (i : I) {Ω Ω' : Set (Offset S.n F)} {d d'}
    (hΩ : Ω ⊆ Ω') (hd : d' ≤ d) : X.zoneOn i Ω d ⊆ X.zoneOn i Ω' d' := by
  rintro x ⟨r, hr, hx, hl⟩
  refine ⟨r, hr, r.antitone_shell ?_ hx, Set.image_mono hΩ hl⟩
  gcongr

lemma zone_anti (i) : Antitone (X.zone i) :=
  fun _ _ hd => X.zoneOn_mono i Set.Subset.rfl hd

end Plinth

end OAI.NumberTheory.Langlands.LatticeModifications
