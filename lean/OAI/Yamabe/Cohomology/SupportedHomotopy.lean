module

public import OAI.Yamabe.Cohomology.ThomClass
public import OAI.Yamabe.Cohomology.ThomHomotopies
import OAI.Yamabe.Cohomology.HomotopyInvariance

namespace OAI

/-!
# Supported homotopy invariance

Homotopy invariance of pullback, with support control. Allows deforming
stalk-supported cocycles through translations (to move Thom points); also
local perturbations (for nonlinear naturality).
-/

noncomputable section

public section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology Yamabe.Fredholm
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem CohomologousOn.homotopy (f g : C(X,Y)) (h : C(I × X, Y))
    (h0 : ∀ x, h (0,x) = f x) (h1 : ∀ x, h (1,x) = g x)
    {a : cochainComplex Y} (ha : (cochainComplex Y).d a = 0)
    {K : Set X} (hk : ∀ t x, h (t,x) ∈ supp a → x ∈ K) :
    CohomologousOn K (cochainComplex.pull f a) (cochainComplex.pull g a) := by
  apply CohomologousOn.symm
  refine ⟨cochainComplex.slant (cochainComplex.pull h a), (cochainComplex.supp_slant _).trans ?_, ?_⟩
  · rintro _ ⟨⟨t,x⟩, hx, rfl⟩
    exact hk t x (supp_pull _ _ hx)
  · let H : f.Homotopy g := ⟨h,h0,h1⟩
    have hm := cochainComplex.d_slant_pull H a
    rw [ha, map_zero, map_zero, add_zero] at hm
    exact hm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open ThomCocycle

/-- Recenter Thom representative at zero. -/
theorem ThomCocycle.pull_thom_center (o : LinearOrientation E) (x : E) (f : C(X,E)) :
    cochainComplex.pull (center f x) (thom o 0) = cochainComplex.pull f (thom o x) :=
  thom_translate o 0 x _ _ fun z => sub_zero (f z - x)

/-- Thom points can be moved along a segment. -/
theorem thom_move (o : LinearOrientation E) (x y : E) :
    CohomologousOn (segment ℝ x y) (thom o x) (thom o y) := by
  rw [← cochainComplex.pull_id (thom o x), ← cochainComplex.pull_id (thom o y),
    ← pull_thom_center o x, ← pull_thom_center o y]
  let p (t : I) := (1 - (t : ℝ)) • x + (t : ℝ) • y
  let h : C(I × E, E) := .mk (fun q => q.2 - p q.1) (by unfold p; fun_prop)
  apply CohomologousOn.homotopy _ _ h _ _ (d_thom ..)
  · intro t z hz
    have hz0 : z - p t = 0 := supp_thom _ _ hz
    exact ⟨_, _, sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, (sub_eq_zero.mp hz0).symm⟩
  · intro z; simp [h,p,ThomCocycle.center]
  · intro z; simp [h,p,ThomCocycle.center]

omit [FiniteDimensional ℝ E] in
/-- A relative little-o perturbation near the zero set is harmless on
pullbacks of cocycles supported at zero, up to a boundary supported on
that set. -/
theorem CohomologousOn.pull_near (f g : C(X,E))
    (hgf : ∀ x, g x = 0 → f x = 0)
    (ho : ∀ x, f x = 0 → (fun y ↦ g y - f y) =o[𝓝 x] f)
    {a : cochainComplex E} (ha : (cochainComplex E).d a = 0) (hs : supp a ⊆ {0}) :
    CohomologousOn (f ⁻¹' {0}) (cochainComplex.pull f a) (cochainComplex.pull g a) := by
  obtain ⟨h,h0,h1,hz⟩ := near_homotopy f g ho
  let g' : C(X,E) := h.comp ((ContinuousMap.const X 1).prodMk (.id X))
  have hg : cochainComplex.pull g' a = cochainComplex.pull g a := by
    refine GermEq.ext fun x => ?_
    by_cases hx : f x = 0
    · exact GermEq.pull_congr (f := g') (h1 x hx) a
    · have hn : x ∉ supp (cochainComplex.pull g' a) :=
        fun hx' => hx (hz 1 x (hs (show g' x ∈ supp a from supp_pull g' _ hx')))
      have hm : x ∉ supp (cochainComplex.pull g a) :=
        fun hx' => hx (hgf x (hs (supp_pull _ _ hx')))
      exact (notMem_supp.mp hn).trans (notMem_supp.mp hm).symm
  rw [← hg]
  exact CohomologousOn.homotopy f g' h h0 (fun _ => rfl) ha
    (fun t x hx => hz t x (hs hx))

end Yamabe.Cohomology.AlexanderSpanier

end

end

end OAI
