module

public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs

/-!
# Input to Local Rank

One slot: a ray, a finite
family of center patches (one patch suffices for several of the
MS uses). For product rays use one such family per slot. The
ultrafilter conventions allow centers just given on an ultrafilter
set.

Anchoring: in the native, fastest chart; never need the family
to have any specified reduction in the *other* chart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter FieldSetup

section
open _root_.MeasureTheory
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]

/-- Masks; needn't be Borel. -/
structure Patch (μ : Measure G) where
  carrier : Set G
  null : μ (frontier carrier) = 0
  compact : IsCompact (closure carrier)

namespace Patch
variable {μ : Measure G}

instance : SetLike (Patch μ) G where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

variable [OpensMeasurableSpace G] (s : Patch μ)

/-- Interior and frontier, indexed together to parametrize an outer cover. -/
def piece : Bool → Jordan μ
  | false => ⟨interior s, {
      measurableSet := isOpen_interior.measurableSet
      null := measure_mono_null frontier_interior_subset s.null
      compact := s.compact.of_isClosed_subset isClosed_closure (closure_mono interior_subset)
      }⟩
  | true => ⟨frontier s, {
      measurableSet := isClosed_frontier.measurableSet
      null := measure_mono_null isClosed_frontier.frontier_subset s.null
      compact := by
        rw [isClosed_frontier.closure_eq]
        exact s.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
      }⟩

lemma cover {g : G} (h : g ∈ s) : ∃ t, g ∈ s.piece t := by
  by_cases h' : g ∈ interior (s : Set G)
  · exact ⟨false,h'⟩
  · exact ⟨true,subset_closure h,h'⟩

lemma area_false : μ.real (s.piece false) = μ.real s :=
  congrArg ENNReal.toReal (measure_interior_of_null_frontier s.null)

lemma area_true : μ.real (s.piece true) = 0 := by
  change (μ (frontier s.carrier)).toReal = 0
  rw [s.null, ENNReal.toReal_zero]

end Patch
end

/-- Positive depths, the comparison constraints between legs weak,
and no comparisons within one leg except the factor-of-`p` constraint. -/
structure Depths {Leg : Type} {c : ClockData Leg} (p : ℝ) (l : List Leg)
    (z : c.Osc → ℝ) : Prop where
  pos (i) : 0 < z i
  leg {i j} (h : ClockData.Earlier l i j) (u v) :
    z ⟨.inl j,v⟩ ≤ z ⟨.inl i,u⟩
  cut (i j u v) : z ⟨.inl j,v⟩ ≤ p * z ⟨.inl i,u⟩

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} (r : Station I l y)

/-- One slot's geometric input. Read on the limiting fastest order. -/
structure Bunch (k : ℕ) where
  lead : Badge
  z : S.clock.Osc → ℝ
  count : ℕ
  root (i : I) (p : Fin count) :
    Option (((r.v i).quake k).Loupe (fun _ => r.s0.side lead.col))
  mask (p : Fin count) : Patch (Offset.Haar S.n F S.b)

structure Bouquet where
  slot (k : ℕ) : Bunch r k

variable {r}

namespace Bunch

variable {k : ℕ} (b : Bunch r k)

def empty : Bunch r k :=
  ⟨default, 0, 0, fun _ => Fin.elim0, Fin.elim0⟩

def side := r.s0.side b.lead.col

def area : ℝ := ∑ a : Fin b.count, (Offset.Haar S.n F S.b).real (b.mask a)

lemma area_nonneg : 0 ≤ b.area :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.measureReal_nonneg

structure Ready (U : UFrame I) (A : Badges) : Prop where
  fast : r.Fast U A k b.lead
  depths : Depths p ((y k).order b.side) b.z
  centered : ∃ n : ℕ, ∃ d > 0, ∀ᶠ i in U.f, ∀ a, ∃ x ∈ b.root i a,
    x.center.Tier n ∧ (x.center.string b.side).Anchored d n

/-- Strict leg depth inequalities, including at the cut. -/
def Strict : Prop :=
  S.clock.Drop p (ClockData.Earlier ((y k).order b.side)) 0 b.z

def room (t : ℝ) (i : I) : Set ((r.v i).quake k).Pair :=
  {x | ∃ a, ∃ y ∈ b.root i a, x ∈ y.shell (t • b.z) ∧ x.label ∈ y.addr '' b.mask a}

end Bunch

namespace Bouquet

variable (b : Bouquet r)

def Ready (U : UFrame I) (A : Badges) : Prop :=
  ∀ k ∈ A.slots, (b.slot k).Ready U A

def Strict (A : Badges) : Prop :=
  ∀ k ∈ A.slots, (b.slot k).Strict

def z (A : Badges) : S.Pegboard A.slots → ℝ :=
  fun i => (b.slot i.1).z i.2

def area (A : Badges) : ℝ := ∏ k ∈ A.slots, (b.slot k).area

lemma area_nonneg (A) : 0 ≤ b.area A :=
  Finset.prod_nonneg fun _ _ => Bunch.area_nonneg _

/-- RHS of force:simplex, concatenating all dimensions. -/
def simplex (A : Badges) (j : ℝ) : ℝ :=
  r.s0.sigma A * b.area A * simplexVol (b.z A) j

/-- Adequate starting depth parameter. No cost except at crossings.
At crossings we charge a one-off: need to be able to fit under
the starting depths some vector in the open cone with margins
exceeding the tariff. -/
def Start (A : Badges) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ k ∈ A.slots, ¬(y k).Ordinary → ∃ v,
    S.clock.Drop p (ClockData.Earlier ((y k).order (b.slot k).side)) (r.v0.tariff k) v ∧
    v ≤ t • (b.slot k).z

lemma start_ordinary (A : Badges) (h : ∀ k ∈ A.slots, (y k).Ordinary)
    {t : ℝ} (ht : 0 ≤ t) : b.Start A t :=
  ⟨ht, fun k hk h' => (h' (h k hk)).elim⟩

/-- The domain at absolute depths `t • z`. If `pin`, the fastest
offset in each slot is fixed at the identity. -/
def domain (A : Badges) (t : ℝ) (pin : Bool) (i : I) : Set (r.poses A i) :=
  {x | x.Inside r.x (r.micro i) A ∧
    ∀ k : A.slots, x.pair k ∈ (b.slot k).room t i ∧ (pin → x.offset (b.slot k).lead = 1)}

lemma domain_pin (A t pin i) :
    b.domain A t true i ⊆ b.domain A t pin i :=
  fun _ hx => ⟨hx.1, fun k => ⟨(hx.2 k).1, fun _ => (hx.2 k).2 rfl⟩⟩

lemma domain_unpin (A t pin i) :
    b.domain A t pin i ⊆ b.domain A t false i :=
  fun _ hx => ⟨hx.1, fun k => ⟨(hx.2 k).1, by simp⟩⟩

end Bouquet

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
