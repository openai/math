module

public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top

/-!
# Gluing discontinuous stalkwise data

Local assignments of arbitrary raw sections, agreeing modulo regular ones,
have a gluing obstruction in H¹. This will be used for principal parts
on curves and for Chern classes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

open Filter Topology OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X]
variable (A : AbSh.{0, 0} (TopSite X))
open Site

private theorem germ_iff {B : (TopSite X).pt → Type}
    (s t : ∀ x, B x) (x : X) :
    G.global s x = G.global t x ↔ ∀ᶠ y in 𝓝 x, s y = t y := by
  constructor
  · let hx : (TopSite X).ptOver (⊤ : TopologicalSpace.Opens X) x := ⟨trivial⟩
    rw [G.global_eq_germ s hx, G.global_eq_germ t hx, G.germ_eq_iff]
    rintro ⟨(W : TopologicalSpace.Opens X), z, _, _, _, _, h⟩
    filter_upwards [W.isOpen.mem_nhds z.down] with y hy using h y ⟨hy⟩
  · intro e
    obtain ⟨U, sU, oU, hx⟩ := mem_nhds_iff.mp e
    let hx' : (TopSite X).ptOver (⟨U, oU⟩ : TopologicalSpace.Opens X) x := ⟨hx⟩
    rw [G.global_eq_germ s hx', G.global_eq_germ t hx']
    exact G.germ_congr fun _ h => sU h.down

private theorem delta_zero (s : A.D0) (x : X) :
    A.δ0 s x = 0 ↔ A.sheets.RegAt x s := by
  rw [AbSh.δ0_apply, sub_eq_zero]
  have co (t : A.D0) (ht : A.sheets.RegAt x t) :
      A.sheets.coact x (t x) = G.global t x := by
    obtain ⟨U, hx, g⟩ := ht
    rw [G.global_eq_germ t (⟨hx⟩ : (TopSite X).ptOver U x)]
    exact A.sheets.coact_good g _
  refine ⟨?_, fun h => (co s h).symm⟩
  intro e
  obtain ⟨t, ht, eq⟩ := A.sheets.exists_regAt (s x)
  refine ht.congr ((germ_iff t s x).mp ?_)
  rw [e, ← co t ht, eq]

/-- Coherence condition on a family of raw sections (not related to
the coherent sheaf property). -/
def Coherent (s : X → A.D0) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, A.sheets.RegAt y (s x - s y)

def cocycle (s : X → A.D0) : A.D1 := fun x => A.δ0 (s x) x

def ob (s : X → A.D0) : A.H 1 := A.clLow (cocycle A s)

variable {A} {s t : X → A.D0}

theorem Coherent.closed (h : Coherent A s) : A.δ1 (cocycle A s) = 0 := by
  funext x
  have g : G.global (cocycle A s) x = G.global (A.δ0 (s x)) x := by
    rw [germ_iff]
    filter_upwards [h x] with y hy
    rw [← delta_zero, map_sub, Pi.sub_apply, sub_eq_zero] at hy
    exact hy.symm
  rw [AbSh.δ1_apply, g]
  have := congrFun (A.δ1_δ0 (s x)) x
  rw [AbSh.δ1_apply] at this; exact this

theorem Coherent.ob_zero (h : Coherent A s) :
    ob A s = 0 ↔ ∃ w, ∀ x, A.sheets.RegAt x (s x - w) := by
  rw [ob, AbSh.clLow_eq_zero h.closed]
  refine exists_congr fun w => ?_
  rw [eq_comm, funext_iff]
  refine forall_congr' fun x => ?_
  rw [← delta_zero, map_sub, Pi.sub_apply, sub_eq_zero]
  rfl

theorem Coherent.add (h : Coherent A s) (g : Coherent A t) :
    Coherent A (s + t) := by
  intro x
  filter_upwards [h x, g x] with y hy gy
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact hy.add gy

theorem Coherent.ob_add (h : Coherent A s) (g : Coherent A t) :
    ob A (s + t) = ob A s + ob A t := by
  have e : cocycle A (s + t) = cocycle A s + cocycle A t := by
    funext x; simp [cocycle]
  rw [ob, e, AbSh.clLow_add h.closed g.closed]
  rfl

variable {k : Type} [Field k] [A.Scalar k]

theorem Coherent.smul (h : Coherent A s) (a : k) : Coherent A (a • s) := by
  intro x
  filter_upwards [h x] with y hy
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
  exact (A.smulMap a).map.regAt hy

theorem Coherent.ob_smul (h : Coherent A s) (a : k) :
    ob A (a • s) = a • ob A s := by
  have e : cocycle A (a • s) = (A.smulMap a).d1 (cocycle A s) := by
    funext x
    exact congrFun ((A.smulMap a).δ0_d0 (s x)) x
  rw [ob, e, ← (A.smulMap a).H_clLow h.closed, AbSh.smulMap_H]
  rfl

theorem coherence_relation (A : AbSh.{0, 0} (TopSite X)) [A.Scalar k]
    {I : Type*} (v : I → X → A.D0) (h : ∀ i, Coherent A (v i))
    (t : Finset I) (c : I → k) (rel : ∑ i ∈ t, c i • ob A (v i) = 0) :
    ∃ w, ∀ x, A.sheets.RegAt x ((∑ i ∈ t, c i • v i x) - w) := by
  classical
  have H (u : Finset I) :
      Coherent A (∑ i ∈ u, c i • v i) ∧
        ob A (∑ i ∈ u, c i • v i) = ∑ i ∈ u, c i • ob A (v i) := by
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have z : Coherent A 0 := fun x => .of_forall fun _ => by
        rw [Pi.zero_apply, Pi.zero_apply, sub_self]
        exact A.sheets.regAt_zero _
      refine ⟨z, z.ob_zero.mpr ⟨0, fun x => ?_⟩⟩
      rw [Pi.zero_apply, sub_self]; exact A.sheets.regAt_zero x
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have g := (h i).smul (c i)
      rw [g.ob_add ih.1, (h i).ob_smul, ih.2]
      exact ⟨g.add ih.1, rfl⟩
  simpa only [Finset.sum_apply, Pi.smul_apply] using
    (H t).1.ob_zero.mp ((H t).2.trans rel)

/-- Independence modulo coboundaries implies a finite family. -/
theorem finite_of_independent {R : RingSh.{0, 0} (TopSite X)} (M : ModSh.{0, 0, 0} R)
    (α : k →+* R.Sections)
    (fin : letI := M.scalar α; FiniteDimensional k (M.H 1))
    {I : Type*} (v : I → X → M.Raw)
    (coh : ∀ i x, ∀ᶠ y in 𝓝 x, M.RegAt y (v i x - v i y))
    (test : ∀ (t : Finset I) (c : I → k) (w : M.Raw),
      (∀ x, M.RegAt x ((∑ i ∈ t, (fun y => α (c i) y ()) • v i x) - w)) → ∀ i ∈ t, c i = 0) :
    Finite I := by
  let := M.scalar α
  have : FiniteDimensional k (M.H 1) := fin
  suffices h : LinearIndependent k (fun i => ob M.ab (v i)) from h.finite
  rw [linearIndependent_iff']
  intro t c rel
  obtain ⟨w, hw⟩ := coherence_relation M.ab v coh t c rel
  exact test t c w hw

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
