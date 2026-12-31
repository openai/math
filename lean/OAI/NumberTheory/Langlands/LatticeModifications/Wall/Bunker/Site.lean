module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
public import OAI.NumberTheory.Langlands.AG.Parameter.Gauge

/-!
# Common sites for vertical measurements

`Bunker.Site` records real-valued vertical readings at every stage,
compatibly, positively and apart on disjoint supports.
Values are **in depth units**, so `eval i scalar = B.depth i`.
See also `Policy.SitePolicy` (for geometric policy bunkers):
every touch extends to a site; in particular, sites detect positivity.

-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {R : Roster} {S : Shape R}
variable (B : Bunker S)

@[ext]
structure Site where
  eval (i) : B.Fee i →ₗ[ℝ] ℝ
  gauge (i) : Parameter.Gauge (B.depth i) (eval i)
  compat {i j f} : f ∈ B.moves i j → ∀ d, eval j (f.fee d) = eval i d

/-- Posting a model fee on common sites. -/
def fee (i) : B.Fee i →ₗ[ℝ] (B.Site → ℝ) :=
  LinearMap.pi fun x => x.eval i

/-- Fees, coming from some model in a filtered bunker. -/
def costs : Submodule ℝ (B.Site → ℝ) := ⨆ i, LinearMap.range (B.fee i)

/-- Recover a model representative when it exists. -/
def rep (i) (a : B.Site → ℝ) : B.Fee i := Function.invFun (B.fee i) a

/-- Successful recovery. -/
def Has (i) (a) := B.fee i (B.rep i a) = a

/-- Filter of refinements. -/
def skyfilter : Filter B.I := ⨅ i, 𝓟 {j | B.Below i j}

lemma fee_apply (i) (d) (x) : B.fee i d x = x.eval i d := rfl

lemma fee_mem (i) (d) : B.fee i d ∈ B.costs :=
  (le_iSup (fun i => LinearMap.range (B.fee i)) i) ⟨d, rfl⟩

lemma fee_scalar (i) :
    B.fee i (VDivR.scalar _) = fun _ => B.depth i :=
  funext fun x => (x.gauge i).scalar

lemma has_fee (i) (d) : B.Has i (B.fee i d) :=
  Function.invFun_eq ⟨d, rfl⟩

lemma eventually_below (i) : ∀ᶠ j in B.skyfilter, B.Below i j :=
  le_principal_iff.mp (iInf_le (fun i => 𝓟 {j | B.Below i j}) i)

variable {B} {i j : B.I} {f : (B.M i).Transplant (B.M j)}
variable {a : B.Site → ℝ} {d : B.Fee i}

lemma fee_move (hf : f ∈ B.moves i j) (d) : B.fee j (f.fee d) = B.fee i d :=
  funext fun x => x.compat hf d

lemma nonneg_fee (hd : VDivR.Effective d) : 0 ≤ B.fee i d :=
  fun x => (x.gauge i).nonneg hd

lemma Below.fee (h : B.Below i j) (d) : ∃ e, B.fee j e = B.fee i d :=
  let ⟨_, hf⟩ := h
  ⟨_, fee_move hf d⟩

lemma Below.range (h : B.Below i j) :
    LinearMap.range (B.fee i) ≤ LinearMap.range (B.fee j) := by
  rintro _ ⟨d, rfl⟩
  exact h.fee d

lemma Has.above (ha : B.Has i a) (h : B.Below i j) : B.Has j a :=
  Function.invFun_eq (h.range ⟨_, ha⟩)

lemma Has.mem (ha : B.Has i a) : a ∈ B.costs := ha ▸ B.fee_mem i _

lemma Has.add {b} (ha : B.Has i a) (hb : B.Has i b) : B.Has i (a+b) :=
  Function.invFun_eq ⟨_, (map_add _ _ _).trans (congrArg₂ _ ha hb)⟩

lemma Has.sub {b} (ha : B.Has i a) (hb : B.Has i b) : B.Has i (a-b) :=
  Function.invFun_eq ⟨_, (map_sub _ _ _).trans (congrArg₂ _ ha hb)⟩

lemma Has.smul (ha : B.Has i a) (r : ℝ) : B.Has i (r • a) :=
  Function.invFun_eq ⟨_, (map_smul _ _ _).trans (congrArg _ ha)⟩

namespace Filtered

variable (p : B.Filtered)
include p

lemma neBot : B.skyfilter.NeBot := by
  have := p.inhabited
  refine iInf_neBot_of_directed ?_ fun i => principal_neBot_iff.mpr ⟨i, p.refl i⟩
  intro i j
  obtain ⟨k, a, b⟩ := p.upper i j
  exact ⟨k, principal_mono.mpr (fun _ => p.trans a), principal_mono.mpr (fun _ => p.trans b)⟩

lemma mem_costs : a ∈ B.costs ↔ ∃ i d, B.fee i d = a := by
  have := p.inhabited
  refine Submodule.mem_iSup_of_directed _ ?_
  intro i j
  obtain ⟨k, a, b⟩ := p.upper i j
  exact ⟨k, a.range, b.range⟩

lemma eventually_has (ha : a ∈ B.costs) : ∀ᶠ i in B.skyfilter, B.Has i a := by
  obtain ⟨i, d, rfl⟩ := p.mem_costs.mp ha
  exact (B.eventually_below i).mono fun _ h => (B.has_fee i d).above h

end Filtered

/-- A compactness lemma also allowing partial assignment of gauges. -/
lemma limit_site (rows : ∀ i, Nonempty (B.M i).param.Rows) {I : Type*} {U : Ultrafilter I}
    (v : ∀ i, I → B.Fee i →ₗ[ℝ] ℝ)
    (g : ∀ i, ∀ᶠ n in U, Parameter.Gauge (B.depth i) (v i n))
    (h : ∀ ⦃i j f⦄, f ∈ B.moves i j → ∀ d, ∀ᶠ n in U, v j n (f.fee d) = v i n d) :
    ∃ x : B.Site, ∀ i d, Tendsto (fun n => v i n d) U (𝓝 (x.eval i d)) := by
  choose u gg t using fun i => (rows i).some.tendsto_gauge _ (g i)
  exact ⟨⟨u, gg, fun hf d =>
    tendsto_nhds_unique_of_eventuallyEq (t _ _) (t _ _) (h hf d)⟩, t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
