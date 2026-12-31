module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cargo
import OAI.NumberTheory.Langlands.AG.IsoAbove.IsoEtale

/-!
# Launching a skiff
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {S : Shape R}
variable {O : Layer S}

namespace Brooke

abbrev shape (M : Farm O) {a : M.space ⟶ O.space}
    (s : IsPullback M.spIncl M.special.map a O.spIncl) : Hull O :=
  ⟨M.space, M.special.space, a, M.special.map, M.spIncl, s.flip⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [ChartChow R.k] [Gauge R]

lemma deposit (M : Farm O) {a : M.space ⟶ O.space}
    (s : IsPullback M.spIncl M.special.map a O.spIncl)
    (e : a ≫ O.t = M.t) (d : ℕ) (θ : M.Current d) :
    M.deposit d θ = (shape M s).dry _ θ := by
  have t : IsPullback (toPt _) M.spIncl R.origin (a ≫ O.t) :=
    (shape M s).tick_pb
  have t' : IsPullback (toPt _) M.spIncl R.origin M.t := by rwa [e] at t
  have hh : (tick R).base t = (tick R).base t' := by simp only [e]
  rw [Farm.deposit, ← Gauge.farm M t', ← hh]

end Brooke

open Brooke
namespace Farm.Skiff.Valid

variable [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k] [Good (pt R.k)]
variable {P : Payload R.k} {M : Farm O} {W : M.Skiff P} (h : W.Valid)

abbrev hull := shape M h.cart

lemma full : h.hull.Full W.pair where
  layer := h.layer
  charted := h.fertile.chart
  special := h.fertile.spdim
  payload := h.payload
  proper := h.proper
  fst := rfl
  iso := h.iso

variable [Orientation R.k]

lemma dry_current [Brooke.Gauge R] :
    h.hull.dry (D O P) W.current = M.deposit (S.dim + P.dim) W.current :=
  (Brooke.deposit M h.cart h.param _ _).symm

include h
omit [Orientation R.k] in
lemma neZero : NeZero O.level := ⟨h.high.ne'⟩

variable [Sound R] [ChartDimAPI R.k]
variable [MiniEtaleAPI R.k]
variable [ECyAPI R.k]

lemma holds : h.hull.Holds W.pair W.current := by
  let := h.neZero
  refine ⟨h.full, ?_⟩
  exact Classical.epsilon_spec
    (p := fun θ => ECy.push W.pair θ = O.cargo P) (h.full.push.1.2 _)

lemma eval_push {U : Space R.k} {u : U ⟶ M.space}
    (hu : PQPChart u) (hg : Set.range (ptMap (u ≫ W.base)) ⊆ O.generic) :
    PQPChart (u ≫ W.pair) ∧
      ECy.eval u W.current = ECy.eval (u ≫ W.pair) (O.cargo P) := by
  have r : Set.range (ptMap (u ≫ W.pair)) ⊆ (Hull.quay O P).generic := by
    rintro _ ⟨x,rfl⟩
    change ptMap _ _ ∈ O.generic
    rw [← ptMap_comp]
    exact hg ⟨x,rfl⟩
  have hc : PQPChart (u ≫ W.pair) :=
    ⟨hu.domain,h.iso.etale_comp (Hull.quay O P).open_generic hu.etale r⟩
  refine ⟨hc,?_⟩
  let := hu.good
  rw [← h.holds.norm, ECy.eval_push h.proper hc (h.iso.cart_comp r), push_id]

variable [ChowPointAPI R.k] [ChartPullFlat R.k] [Brooke.Gauge R] [Tide R] [TitheAPI R]

lemma launch : W.Facts := by
  let := h.neZero
  have fc := cargo_facts h.layer h.payload
  have he : W.current.Effective :=
    h.full.push.2 W.current (by rw [h.holds.norm]; exact fc.1)
  refine ⟨h.holds.norm,h.full.push.1.1,he,?_,fun hv => TitheAPI.minted h.fertile he hv⟩
  intro _ U u hu hg
  obtain ⟨hc,e⟩ := h.eval_push hu hg
  exact e.trans (fc.2 hc)

end Farm.Skiff.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
