module

public import OAI.NumberTheory.ShaFiniteness.Flags.Spread
public import OAI.NumberTheory.ShaFiniteness.Flags.Coalesce

/-!
# Convexity of layer extension on simple flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

variable {D : Set (Obj X)} {f : Obj X → ℝ}

/-- A simple flag with cuts in D. -/
structure SimpleOn (D : Set (Obj X)) (x : X) : Prop where
  simple : Simple x
  mem (t : ℝ) : cut x t ∈ D

theorem Simple.on_univ (hx : Simple x) : SimpleOn univ x :=
  ⟨hx, fun _ => trivial⟩

theorem SimpleOn.shift (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (shift x a) :=
  ⟨hx.simple.shift a, fun t => by rw [cut_shift]; exact hx.mem _⟩

variable [CutTheory X]

theorem SimpleOn.top_mem (hx : SimpleOn D x) : ⊤ ∈ D := by
  obtain ⟨t,ht⟩ := hx.simple.top_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.bot_mem (hx : SimpleOn D x) : ⊥ ∈ D := by
  obtain ⟨t,ht⟩ := hx.simple.bot_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.dil (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (dil a x) := by
  refine ⟨hx.simple.dil a, fun t => ?_⟩
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha, cut_zero]
    split
    · exact hx.top_mem
    · exact hx.bot_mem
  · rw [cut_dil ha]; exact hx.mem _

theorem SimpleOn.inf (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊓ y) :=
  ⟨hx.simple.inf hy.simple, fun t => by
    rw [cut_inf]; exact hD.infClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.sup (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊔ y) :=
  ⟨hx.simple.sup hy.simple, fun t => by
    rw [cut_sup]; exact hD.supClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (l : List ℝ) :
    SimpleOn D (Fold.run l (x,y)).1 ∧ SimpleOn D (Fold.run l (x,y)).2 := by
  induction l with
  | nil => exact ⟨hx,hy⟩
  | cons r l ih =>
    exact ⟨(ih.1.shift r).inf (ih.2.shift (-r)) hD, (ih.1.shift r).sup (ih.2.shift (-r)) hD⟩

theorem SimpleOn.spread_run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (l : List ℝ) :
    spread f (Fold.run l (x,y)).1 + spread f (Fold.run l (x,y)).2 ≤ spread f x + spread f y := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    obtain ⟨a,b⟩ := hx.run hy hD l
    have h₁ := a.shift r
    have h₂ := b.shift (-r)
    apply (h₁.simple.spread_inf_sup h₂.simple hf
      (fun t => hs _ (h₁.mem t) _ (h₂.mem t))).trans
    rw [a.simple.spread_shift hf, b.simple.spread_shift hf]
    exact (le_of_eq (by ring)).trans ih

variable [ScoreTheory X]

theorem SimpleOn.cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) : SimpleOn D (cadd x y) := by
  obtain ⟨l,e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := (hx.run hy hD l).1
  rw [e] at h
  exact h.dil 2

theorem Simple.cadd (hx : Simple x) (hy : Simple y) : Simple (cadd x y) :=
  (hx.on_univ.cadd hy.on_univ isSublattice_univ).simple

theorem SimpleOn.chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (t : I) : SimpleOn D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _) hD

theorem Simple.chord (hx : Simple x) (hy : Simple y) (t : I) : Simple (chord x y t) :=
  (hx.on_univ.chord hy.on_univ isSublattice_univ t).simple

theorem SimpleOn.spread_cadd_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) :
    spread f (OAI.NumberTheory.HeckeWeil.AR.cadd x y) ≤ spread f x + spread f y := by
  obtain ⟨l,e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := hx.spread_run hy hD hf hs l
  rw [e] at h
  rw [cadd_eq, spread_dil hf (by norm_num), two_mul]
  exact h

/-- The layer extension of a submodular function is convex on simple flags.
Only requires submodularity on a sublattice covering the inputs. -/
theorem SimpleOn.spread_chord_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (t : I) :
    spread f (OAI.NumberTheory.HeckeWeil.AR.chord x y t) ≤ (1 - (t : ℝ)) * spread f x + t * spread f y := by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact (hx.dil _).spread_cadd_le (hy.dil _) hD hf hs

theorem SimpleOn.le_spread_cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≥ f a + f b) :
    spread f x + spread f y ≤ spread f (OAI.NumberTheory.HeckeWeil.AR.cadd x y) := by
  have h := hx.spread_cadd_le hy hD (f := fun a => - f a)
    (by simp [hf]) (fun a ha b hb => by linarith [hs a ha b hb])
  rw [spread_neg, spread_neg, spread_neg] at h
  linarith

theorem SimpleOn.le_spread_chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≥ f a + f b) (t : I) :
    (1 - (t : ℝ)) * spread f x + t * spread f y ≤ spread f (OAI.NumberTheory.HeckeWeil.AR.chord x y t) := by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact (hx.dil _).le_spread_cadd (hy.dil _) hD hf hs

end OAI.NumberTheory.ShaFiniteness
