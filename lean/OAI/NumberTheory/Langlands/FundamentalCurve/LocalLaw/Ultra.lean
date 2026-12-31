module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Small ultrafilter helpers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma ultra_lift {p : X → Y} (hp : IsProperMap p) {u : Ultrafilter ι} {x : ι → X} {y : Y}
    (h : Tendsto (fun i => p (x i)) u (𝓝 y)) :
    ∃ z, p z = y ∧ Tendsto x u (𝓝 z) :=
  hp.ultrafilter_le_nhds_of_tendsto (𝒰 := u.map x) (tendsto_map'_iff.mpr h)

lemma ultra_exists [CompactSpace X] (u : Ultrafilter ι) (x : ι → X) :
    ∃ z, Tendsto x u (𝓝 z) :=
  ⟨_, (u.map x).le_nhds_lim⟩

lemma ultra_continuous {f : X → Y}
    (h : ∀ x (u : Ultrafilter X), (u : Filter X) ≤ 𝓝 x → Tendsto f u (𝓝 (f x))) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (tendsto_iff_ultrafilter ..).mpr (h x)

def finUltra (ι : Type*) : Ultrafilter (Finset ι) := Ultrafilter.of atTop

lemma mem_finUltra (i : ι) : ∀ᶠ s in (finUltra ι : Filter (Finset ι)), i ∈ s :=
  Ultrafilter.of_le _ ((eventually_ge_atTop ({i} : Finset ι)).mono fun _ h =>
    h (Finset.mem_singleton_self _))

lemma subset_finUltra (s : Finset ι) : ∀ᶠ t in (finUltra ι : Filter (Finset ι)), s ⊆ t :=
  Ultrafilter.of_le _ (eventually_ge_atTop s)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
