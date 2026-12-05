module

public import OAI.Yamabe.Continuation.ScalarSpan
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OAI

/-!
# Spanning a bundle by fixed probes: the frame argument

Generic algebra/analysis for verifying the scalar span criterion on sections.
Suppose that in a vector bundle with involution `s` we have a family of
invariant sections ("probes") generating each fixed fiber pointwise.
For finitely many probes `u i`, consider the fiber operator

`y ↦ y - s y + ∑ i, g (u i) y • u i`

(`g` a bundle metric). It is bijective if and only if the `u i` span
the fixed subspace. Thus, by compactness, there are finitely many probes
making this operator bijective on all fibers. Inverting on sections
gives continuous coefficient maps from fixed sections to scalar fields,
making the probe map split surjective as required.

The hypotheses on section spaces are packaged in `Frame.Sections`;
we verify them separately using the Sobolev spaces API.
-/

public section
noncomputable section

namespace Yamabe.Continuation.StratumInduction.Lifting

open Set Filter Topology

namespace Frame

open Function

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section algebra

variable {n : ℕ} (s : E →L[ℝ] E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (u : Fin n → E)

@[expose]
def op : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - s + ∑ i, (g (u i)).smulRight (u i)

theorem op_apply (y : E) :
    op s g u y = y - s y + ∑ i, g (u i) y • u i := by
  simp [op]

variable {s g u}

theorem expand (hs : Involutive s) (hu : ∀ i, s (u i) = u i)
    {y z : E} (hy : s y = y) (he : op s g u z = y) :
    s z = z ∧ (∑ i, g (u i) z • u i) = y := by
  let w := ∑ i, g (u i) z • u i
  have hw : s w = w := by simp [w, hu]
  rw [op_apply] at he
  change z - s z + w = y at he
  have h : s z - z = z - s z := by
    apply add_right_cancel (b := w)
    rw [he, ← hy]
    conv_rhs => rw [← he]
    simp only [map_add, map_sub, hw, hs z]
  have h2 : (2:ℝ) • (s z - z) = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact sub_add_sub_cancel .. |>.trans (sub_self _)
  have hz := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  exact ⟨hz, by simpa [hz, w] using he⟩

theorem span_of_bijective (hs : Involutive s) (hu : ∀ i, s (u i) = u i)
    (hb : Bijective (op s g u)) :
    ∀ y, s y = y → y ∈ Submodule.span ℝ (range u) := by
  intro y hy
  obtain ⟨z, hz⟩ := hb.surjective y
  rw [← (expand hs hu hy hz).2]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

theorem bijective_of_span [FiniteDimensional ℝ E]
    (hs : Involutive s) (hg : ∀ y, g y y = 0 → y = 0)
    (hu : ∀ i, s (u i) = u i)
    (hspan : ∀ y, s y = y → y ∈ Submodule.span ℝ (range u)) :
    Bijective (op s g u) := by
  suffices hi : Injective (op s g u) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨hfix, h0⟩ := expand hs hu (map_zero _) hy
  let a := g.flip y
  have h : ∑ i, g (u i) y * g (u i) y = 0 := by
    simpa [a] using congrArg a h0
  have hk : Submodule.span ℝ (range u) ≤ a.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => mul_self_nonneg _)).mp h i (Finset.mem_univ _)
    exact mul_self_eq_zero.mp hi
  exact hg y (hk (hspan y hfix))

end algebra

variable {I : Type}

theorem finite_span [FiniteDimensional ℝ E]
    {s : E →L[ℝ] E} {v : I → E}
    (hit : ∀ y, s y = y → ∃ i, v i = y) :
    ∃ (n : ℕ) (is : Fin n → I),
      ∀ y, s y = y → y ∈ Submodule.span ℝ (range (v ∘ is)) := by
  let M := (s - ContinuousLinearMap.id ℝ E).ker
  let b := Module.finBasis ℝ M
  choose is his using fun j => hit (b j) (sub_eq_zero.mp (b j).property)
  refine ⟨_, is, fun y hy => ?_⟩
  let z : M := ⟨y, sub_eq_zero.mpr hy⟩
  change M.subtype z ∈ _
  rw [← b.sum_repr z, map_sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, his i⟩)

variable {X : Type} [TopologicalSpace X]

theorem frames [CompactSpace X] [FiniteDimensional ℝ E]
    {s : X → E →L[ℝ] E} {g : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x, Involutive (s x)) (hg : ∀ x y, g x y y = 0 → y = 0)
    (u : X → I → E) (hu : ∀ x i, s x (u x i) = u x i)
    (hit : ∀ x y, s x y = y → ∃ i, u x i = y)
    (ho : ∀ (n : ℕ) (is : Fin n → I),
      IsOpen {x | Bijective (op (s x) (g x) (u x ∘ is))}) :
    ∃ (n : ℕ) (is : Fin n → I), ∀ x, Bijective (op (s x) (g x) (u x ∘ is)) := by
  let ready (t : Set X) := ∃ (n : ℕ) (is : Fin n → I), ∀ x ∈ t,
    ∀ y, s x y = y → y ∈ Submodule.span ℝ (range (u x ∘ is))
  suffices ready univ by
    obtain ⟨n, is, h⟩ := this
    exact ⟨n, is, fun x =>
      bijective_of_span (hs x) (hg x) (fun _ => hu x _) (h x (mem_univ x))⟩
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, Fin.elim0, fun _ => False.elim⟩
  · rintro t r h ⟨n, is, h'⟩
    exact ⟨n, is, fun x hx => h' x (h hx)⟩
  · rintro t r ⟨n, is, h⟩ ⟨m, js, h'⟩
    refine ⟨n+m, Fin.append is js, ?_⟩
    rintro x (hx|hx) y hy
    · refine Submodule.span_mono ?_ (h x hx y hy)
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castAdd m, by simp⟩
    · refine Submodule.span_mono ?_ (h' x hx y hy)
      rintro _ ⟨i, rfl⟩
      exact ⟨i.natAdd n, by simp⟩
  · intro x _
    obtain ⟨n, is, h⟩ := finite_span (hit x)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((ho n is).mem_nhds
        (bijective_of_span (hs x) (hg x) (fun _ => hu x _) h)),
      n, is, fun x hx => span_of_bijective (hs x) (fun _ => hu x _) hx⟩

variable {H R : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Hypotheses on the section spaces. -/
@[expose]
def Sections (ev : X → H →L[ℝ] E) (evR : X → R → ℝ)
    (s : X → E →L[ℝ] E) : Prop :=
  (∀ u v, (∀ x, ev x u = ev x v) → u = v) ∧
  (∀ x, Involutive (s x)) ∧
  (∃ act : R →L[ℝ] H →L[ℝ] H,
    ∀ r u x, ev x (act r u) = evR x r • ev x u) ∧
  ∃ g : X → E →L[ℝ] E →L[ℝ] ℝ,
    (∀ x y, g x y y = 0 → y = 0) ∧
    (∀ u, ∃ b : H →L[ℝ] R, ∀ v x, evR x (b v) = g x (ev x u) (ev x v)) ∧
    ∀ (n : ℕ) (u : Fin n → H),
      let T x := op (s x) (g x) (ev x ∘ u)
      IsOpen {x | Bijective (T x)} ∧
      ((∀ x, Bijective (T x)) → ∃ L : H →L[ℝ] H, ∀ v x, T x (ev x (L v)) = ev x v)

theorem Sections.span [CompactSpace X] [FiniteDimensional ℝ E] [CompleteSpace R]
    {Z Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ev : X → H →L[ℝ] E} {evR : X → R → ℝ} {s : X → E →L[ℝ] E}
    (h : Sections ev evR s)
    {D : Set R} (hd : Dense D)
    (ι : Y →L[ℝ] H) (π : H →L[ℝ] Y) (hπ : ∀ y, π (ι y) = y)
    (fixed : ∀ y x, s x (ev x (ι y)) = ev x (ι y))
    {U : Set Z} {p : I → ℝ → Z → Y}
    (times : ∀ i, ∀ r ∈ D, ∃ j, ∀ t, ∀ z ∈ U, ∀ x,
      ev x (ι (p j t z)) = evR x r • ev x (ι (p i t z)))
    (hit : ∀ t, ∀ z ∈ U, ∀ x v, s x v = v → ∃ i, ev x (ι (p i t z)) = v) :
    HasScalarSpan U p := by
  obtain ⟨hext, hs, ⟨act, hact⟩, g, hg, dual, inv⟩ := h
  let a : R →L[ℝ] Y →L[ℝ] Y := (π.postcomp Y) ∘L (ι.precomp H) ∘L act
  refine ⟨R, _, _, inferInstance, a, D, hd, ?_, ?_⟩
  · intro i r hr
    obtain ⟨j, hj⟩ := times i r hr
    exact ⟨j, fun t z hz => (hπ _).symm.trans
      (congrArg π (hext _ _ fun x => (hj t z hz x).trans (hact r _ x).symm))⟩
  · intro t z hz
    let v i := ι (p i t z)
    obtain ⟨n, is, his⟩ := frames hs hg (fun x => ev x ∘ v)
      (fun x i => fixed _ x) (hit t z hz) (fun n is => (inv n (v ∘ is)).1)
    obtain ⟨L, hL⟩ := (inv n (v ∘ is)).2 his
    choose b hb using fun j => dual (v (is j))
    refine ⟨n, is, fun j => b j ∘L L ∘L ι, fun y => ?_⟩
    change ∑ j, π (act (b j (L (ι y))) (v (is j))) = y
    rw [← map_sum]
    refine Eq.trans (congrArg π (hext _ _ fun x => ?_)) (hπ y)
    rw [map_sum]
    simp only [hact, hb]
    exact (expand (hs x) (fun _ => fixed _ x) (fixed y x) (hL (ι y) x)).2

end Frame
end Yamabe.Continuation.StratumInduction.Lifting

end

end

end OAI
