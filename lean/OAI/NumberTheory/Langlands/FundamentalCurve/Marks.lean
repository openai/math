module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Envelope
public import Mathlib.Topology.Sets.Compacts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display TopologicalSpace

variable {X : Type} [TopologicalSpace X]

/-- Designation. -/
def Pattern.baseOn (s : Compacts X) : Pattern X := Pattern.base s s.isCompact

/-- Designated support. -/
def Pattern.foot (b : Pattern X) : Compacts X := ⟨b.carrier, b.isCompact⟩

@[simp] theorem Pattern.coe_foot (b : Pattern X) : (b.foot : Set X) = b.carrier := rfl
@[simp] theorem Pattern.foot_baseOn (s : Compacts X) : (baseOn s).foot = s := rfl

theorem Pattern.baseOn_le (b : Pattern X) : baseOn b.foot ≤ b := ⟨le_rfl, b.nonneg⟩

variable {k : Type} [CommRing k]

/-- The ideals marking orders on a site. In Paper 2 these include the unary ideals
on the stack, on Y, on the separated curve, and the graph ideals on the squares.
The pattern space X is respectively compact-place points or poses. -/
structure Marks (X : Type) [TopologicalSpace X] (D : Display k) where
  ord : Pattern X → D.Eqn

namespace Marks

variable {D E : Display k}

@[ext] theorem ext {M N : Marks X D} (h : ∀ b, M.ord b = N.ord b) : M = N := by
  cases M; cases N; cases funext h; rfl

variable (M : Marks X D)

/-- Pull back a marking along a display map. -/
def restrict (f : DisplayMap E D) : Marks X E where
  ord b := (M.ord b).restrict f

theorem restrict_ord (f : DisplayMap E D) (b) :
    (M.restrict f).ord b = (M.ord b).restrict f := rfl

/-- Height-zero ideal. -/
def m (s : Compacts X) : D.Eqn := M.ord (.baseOn s)

/-- Invertibility open of the order. -/
def patch (s : Compacts X) : D.Patch := (M.m s).patch

theorem restrict_m (f : DisplayMap E D) (s) :
    (M.restrict f).m s = (M.m s).restrict f := rfl

theorem restrict_patch (f : DisplayMap E D) (s) :
    (M.restrict f).patch s = (M.patch s).restrict f := rfl

/-- Basic order laws (no fractions). The last field is a useful derived law. -/
structure Law : Prop where
  zero : M.ord 0 = ⊤
  anti : Antitone M.ord
  add (a b) : M.ord (a + b) = M.ord a * M.ord b
  envelope {b T x} : x ∈ (M.ord b).on T → ∃ U, b.Envelope U ∧ x ∈ (M.ord U).on T
  sandwich (T) {b U : Pattern X} (h : b.Envelope U) :
    ∃ d ∈ (M.ord b).on T, ∀ x ∈ (M.ord U).on T, d ∣ x
  patch (b) : (M.ord b).patch = M.patch b.foot

/-- At test T the orders contain regular elements. -/
def Regular (T : D.Test) : Prop :=
  ∀ b, ∃ d ∈ (M.ord b).on T, IsRegular d

/-- Chart condition. -/
structure Chart (T : D.Test) : Prop where
  regular : M.Regular T
  reach (Y : D.Test) : Nonempty (Y ⟶ T)

variable {M}

open CategoryTheory

namespace Law

variable (h : M.Law)
include h

theorem m_anti : Antitone M.m :=
  fun _ _ e => h.anti ⟨e, fun _ => le_rfl⟩

theorem ord_le_m (b) : M.ord b ≤ M.m b.foot :=
  h.anti b.baseOn_le

theorem m_bot : M.m ⊥ = ⊤ := h.zero

theorem m_sup (s t) : M.m (s ⊔ t) = M.m s * M.m t := by
  have e : Pattern.baseOn (s ⊔ t) = Pattern.baseOn s + Pattern.baseOn t :=
    Pattern.ext' rfl fun _ => (zero_add _).symm
  exact (congrArg M.ord e).trans (h.add _ _)

theorem m_mul (b : Pattern X) {s} (h' : s ≤ b.foot) : M.m s * M.ord b = M.ord b := by
  have e : Pattern.baseOn s + b = b :=
    Pattern.ext' (Set.union_eq_self_of_subset_left h') fun _ => zero_add _
  exact (h.add _ _).symm.trans (congrArg M.ord e)

theorem m_idem (s) : M.m s * M.m s = M.m s :=
  h.m_mul _ le_rfl

theorem patch_anti : Antitone M.patch := Eqn.patch_mono.comp_antitone h.m_anti

theorem patch_bot : M.patch ⊥ = ⊤ := by simp [Marks.patch, h.m_bot]

theorem patch_sup (s t) : M.patch (s ⊔ t) = M.patch s ⊓ M.patch t := by
  rw [Marks.patch, h.m_sup, Eqn.patch_mul]; rfl


theorem restrict (f : DisplayMap E D) : (M.restrict f).Law where
  zero := congrArg (·.restrict f) h.zero
  anti _ _ hh := Eqn.restrict_mono (h.anti hh) _
  add _ _ := congrArg (·.restrict f) (h.add _ _)
  envelope := h.envelope
  sandwich T := h.sandwich (f.obj T)
  patch _ := congrArg (·.restrict f) (h.patch _)

end Law

end Marks
end OAI.NumberTheory.Langlands.FundamentalCurve
