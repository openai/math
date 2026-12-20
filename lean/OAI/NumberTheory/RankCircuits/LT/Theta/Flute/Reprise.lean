module
public import OAI.NumberTheory.RankCircuits.LT.Base.Dispatch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT


namespace Flute
open Filter Topology
variable {I M X : Type*}

/-- Move a cofinite conclusion to all indices outside an arbitrary
sufficiently large finite head. -/
lemma after_head {P : I → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ s : Finset I in atTop, ∀ i, i ∉ s → P i := by
  classical
  filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with s hs i hi
  by_contra! e
  exact hi (hs (by simpa))

lemma after_head_prod {P : X × I → Prop} {l : Filter X}
    (h : ∀ᶠ xi in l ×ˢ cofinite, P xi) :
    ∀ᶠ s : Finset I in atTop, ∀ᶠ x in l, ∀ i, i ∉ s → P (x,i) := by
  obtain ⟨u,hu,v,hv,sub⟩ := mem_prod_iff.mp h
  filter_upwards [after_head (P:=fun i => i ∈ v) hv] with s hs
  filter_upwards [hu] with x hx i hi
  exact sub (a:=(x,i)) ⟨hx,hs i hi⟩

variable [CommMonoid M]

lemma to_head {f : I → M} {s : Finset I} (h : ∀ i, i ∉ s → f i = 1) :
    ∏ᶠ i, f i = ∏ i ∈ s, f i :=
  finprod_eq_prod_of_mulSupport_subset f
    fun i hi => not_not.mp (fun e => hi (h i e))

lemma head {f : I → M} (h : ∀ᶠ i in cofinite, f i = 1) :
    ∀ᶠ s : Finset I in atTop, ∏ᶠ i, f i = ∏ i ∈ s, f i :=
  (after_head h).mono fun _ => to_head

lemma continuous_finprod [TopologicalSpace X] [TopologicalSpace M] [ContinuousMul M]
    {f : X → I → M} (hc : ∀ i, Continuous (fun x => f x i))
    (h : ∀ x : X, ∀ᶠ yi in 𝓝 x ×ˢ cofinite, f yi.1 yi.2 = 1) :
    Continuous (fun x => ∏ᶠ i, f x i) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs⟩ := (after_head_prod (h x)).exists
  have : Continuous (fun x => ∏ i ∈ s, f x i) := by fun_prop
  refine this.continuousAt.congr ?_
  filter_upwards [hs] with y hy
  exact (to_head hy).symm


lemma places {K : Type} [Field K] [NumberField K] {f : Place K → M}
    (h : ∀ᶠ v in cofinite, f v = 1) :
    ∏ᶠ v, f v = ∏ᶠ r, ∏ v : Spot K r, f v.place := by
  classical
  let e : (Σ r, Spot K r) ≃ Place K :=
    ⟨fun rv => rv.2.place, fun v => ⟨v.row,v.spot⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← finprod_comp_equiv e]
  obtain ⟨s,hs⟩ := (after_head (Place.cofinite_iff.mp h)).exists
  rw [to_head (s:=s.sigma fun _ => Finset.univ), Finset.prod_sigma]
  · exact (to_head (s:=s) (fun r hr => Finset.prod_eq_one fun v _ => hs _ hr v)).symm
  · rintro ⟨r,v⟩ hrv
    exact hs r (by simpa using hrv) v
