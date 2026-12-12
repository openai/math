module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSh
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Graded

/-! # Grading on stalks

The aggregate smooth forms can have infinitely many nonzero degrees
on spaces of unbounded dimension. This problem disappears on stalks
of (locally finite dimensional) manifolds.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  {x : X} {U V : Opens X}

private lemma proj_exists (x : X) (i : ℤ) :
    ∃ f : stalk x →+ stalk x,
      ∀ {U : Opens X} (hx : x ∈ U) (α : Form X U), f (germ hx α) = germ hx (proj i α) := by
  choose U hx α ha using germ_surj (x:=x)
  let f := fun a => germ (hx a) (proj i (α a))
  have hf {V : Opens X} (hx' : x ∈ V) (β : Form X V) :
      f (germ hx' β) = germ hx' (proj i β) :=
    (germ_eq _ _).mpr (((germ_eq _ _).mp (ha _)).mono fun _ h => h.proj i)
  have h0 : f 0 = 0 := by
    simpa using hf (show x ∈ (⊤ : Opens X) from trivial) 0
  refine ⟨⟨⟨f,h0⟩,?_⟩,hf⟩
  intro a b
  change f (a+b) = f a + f b
  obtain ⟨A,hA,α,rfl⟩ := germ_surj a
  obtain ⟨B,hB,β,rfl⟩ := germ_surj b
  have h : x ∈ A ⊓ B := ⟨hA,hB⟩
  rw [← germ_restr inf_le_left h, ← germ_restr inf_le_right h, ← map_add, hf, hf, hf,
    map_add, map_add]

lemma stalk_graded [CManifold X] (x : X) : (stalk x).Graded := by
  choose p hp using proj_exists x
  refine GA.graded_of_projection ?_ p ?_
  · intro G hG
    obtain ⟨n,e,he⟩ := CManifold.exists_dim x
    apply top_unique
    intro a _
    obtain ⟨U,hx,α,rfl⟩ := germ_surj a
    have h : x ∈ U ⊓ e.openSource := ⟨hx,he⟩
    rw [← germ_restr inf_le_left h,
      ← sum_proj (restr (show U ⊓ e.openSource ≤ U from inf_le_left) α)
        (Finset.Icc 0 (2*n)) (fun _ hy => ⟨n,⟨e,hy.2⟩, Finset.Subset.refl _⟩),
      map_sum]
    exact G.sum_mem (fun i _ => hG i ((hasDeg_proj ..).germ h))
  · intro i a ha j
    obtain ⟨U,hx,α,h,rfl⟩ := germ_surj_deg ha
    rw [hp, h.proj_eq]
    simp only [eq_comm (a:=j)]
    split <;> simp

end Form
end OAI.NumberTheory.Transcendence.Analytic
