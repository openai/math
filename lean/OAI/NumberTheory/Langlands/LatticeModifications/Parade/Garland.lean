module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Pennant
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.BracketDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Bracket

/-!
# Enframing earlier arrays

If requested, may grow to bracket **all** rays.
Any later-compatible expansion retains these properties.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Supply Filter Topology

variable {L : Type} {c : ClockData L}
  {P : c.Color → Prop} {j : ℕ} {f g v : Face} {a b t : Col → c.Color}

structure Frames (f : Face) (a : Col → c.Color) (g : Face) (b : Col → c.Color) : Prop where
  keeps : Keeps f a g b
  bracket i : i ∈ f → c.Bracket b g (a i)

theorem Frames.trans (h : Frames f a g b) (e : Keeps g b v t) :
    Frames f a v t :=
  ⟨h.keeps.trans e, fun i hi => (h.bracket i hi).extend
    fun n hn => ⟨n, e.subset hn, (e.agree n hn).symm⟩⟩

theorem Frames.pre (h : Frames f a g b) (e : Keeps v t f a) :
    Frames v t g b :=
  ⟨e.trans h.keeps, fun i hi => (e.agree i hi) ▸ h.bracket i (e.subset hi)⟩

variable [Finite L]

theorem Arrayed.enframe (A : Arrayed P j f a) (avoid : Face)
    (ha : ∀ i ∈ f, ∃ δ : ℚ, 0 < δ ∧ ∀ k, P (c.neighbor (a i) δ k)) :
    ∃ g b, Arrayed P j g b ∧ Disjoint (g \ f) avoid ∧ Frames f a g b := by
  choose s hs hs' using ha

  let p (w : f × c.Jump) := c.neighbor (a w.1) (s _ w.1.property) w.2
  obtain ⟨g, b, arr, keep, av, hit⟩ := A.encases p (fun w => hs' _ w.1.property _) avoid
  exact ⟨_, _, arr, av, keep, fun i hi => ⟨_, hs i hi, fun k => hit (⟨i,hi⟩,k)⟩⟩

theorem Arrayed.grow (A : Arrayed P j f a) (avoid : Face)
    (ha : IsOpen {x | P x}) :
    ∃ g b, Arrayed P j g b ∧ Disjoint (g \ f) avoid ∧ Frames f a g b :=
  A.enframe avoid fun i hi => c.exists_neighbor (ha.mem_nhds (A.column i hi))

theorem Frames.reach (h : Frames f a g b) {i} (hi : i ∈ f) :
    Function.Surjective (c.polar fun i : g => b i) ∧
      ∃ x : g → ℝ, (∀ j, 0 < x j) ∧
        c.polar (fun j : g => b j) x = c.len (a i) := by
  obtain ⟨w, _, pos, _, eq⟩ := (h.bracket i hi).continuous_lift
  have lift y : c.polar (fun j : g => b j) (fun j => w y j) = y := by
    ext k
    rw [← eq y k]
    exact Finset.sum_attach g (fun i => w y i * c.len (b i) k)
  exact ⟨fun y => ⟨_,lift y⟩, _, fun j => pos j j.property, lift _⟩


theorem Frames.lift (h : Frames f a g b) :
    ∃ T : (f → ℝ) →ₗ[ℝ] (g → ℝ), (∀ x, 0 < x → ∀ i, 0 < T x i) ∧
      ∀ x, c.polar (fun i : g => b i) (T x) = c.polar (fun i : f => a i) x := by
  choose w hw e using fun i : f => (h.reach i.property).2
  let T : (f → ℝ) →ₗ[ℝ] (g → ℝ) := ∑ i, LinearMap.smulRight (LinearMap.proj i) (w i)
  have eq x : T x = ∑ i, x i • w i := by
    simp [T, LinearMap.sum_apply]
  refine ⟨T, ?_, fun x => ?_⟩
  · intro x hx i
    obtain ⟨h1,j,hj⟩ := Pi.lt_def.mp hx
    rw [eq,Finset.sum_apply]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (h1 k) (hw k i).le)
      ⟨j, Finset.mem_univ j, mul_pos hj (hw j i)⟩
  · simp only [eq, map_sum, map_smul, e]
    ext k
    rw [Finset.sum_apply]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
