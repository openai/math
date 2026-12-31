module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Drop
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin

/-!
# Positioning shapes on a slate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Supply Moray Stereo

variable {k : Type} [Field k] [NumberField k]
  {S : FieldSetup k} {p : Nat.Primes} {l : S.Scope p}
  {s : Slate S} {a : S.QuakeShape} {q : ℕ} {g : Rise l Unit}

lemma Polished.slots_of_pin (h : Polished s a q) {G : Face} {j} (sub : G ⊆ s.G j)
    (pin : (s.hub j).val ∈ G) :
    G.slots = {j} := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [← h.slots j]
    exact Finset.image_subset_image sub
  · rw [Finset.card_singleton]
    exact Finset.card_pos.mpr (Finset.Nonempty.image ⟨_, pin⟩ _)

namespace Fold

/-- Shape included, e.g., Y pose (slot 0) an earlier sublist of X pose (slot 1). -/
abbrev via_map (d : Fold s) (f : d.G → d.F)
    (hub : f ⟨_, d.pinG⟩ = ⟨_, d.pinF⟩)
    (col : ∀ i, s.X i.val = s.X (f i)) :
    Drop s where
  toFold := d
  lit _ _ safe := .of_map
    ⟨Nat.zero_ne_one, safe.slate.slots_of_pin d.subG d.pinG, safe.slate.slots_of_pin d.subF d.pinF⟩
    f hub (fun _ => rfl) col

lemma lit_of_paint (d : Fold s) (e : Event s g)
    {x : d.G → ℚ} {y : d.F → ℚ} (u : ∀ i, 0 < x i) (v : ∀ i, 0 < y i)
    (h : (s.t g).sched.paint d.G (fun i => x i) = (s.t g).sched.paint d.F (fun i => y i)) :
    Sponge.Rainbow (s.t g) (d.tune e) := by
  obtain ⟨vG, vGw, vGp, vGeq⟩ := wrap_pos u
  obtain ⟨vF, vFw, vFp, vFeq⟩ := wrap_pos v
  rw [← vFeq, ← vGeq] at h
  exact ⟨vG, vF, vGw, vFw, vGp, vFp _ d.pinF, h⟩

/-- Shape overlap in lengths by positive rational widths. -/
abbrev via_lengths (d : Fold s)
    {x : d.G → ℚ} {y : d.F → ℚ} (u : ∀ i, 0 < x i) (v : ∀ i, 0 < y i)
    (h : S.clock.polar (fun i : d.G => s.X i) (fun i => x i) =
      S.clock.polar (fun i : d.F => s.X i) (fun i => y i)) :
    Drop s where
  toFold := d
  lit e _ _ := d.lit_of_paint e u v (by rw [paint_polar, paint_polar, h])

end Fold

/-- Full shape on Y (compare Ribbon.drop). -/
abbrev Slate.full_left (s : Slate S) (F : Face) (sub : F ⊆ s.G 1)
    (pin : (s.hub 1).val ∈ F) : Drop s where
  toFold := ⟨_, _, le_rfl, (s.hub 0).property, sub, pin⟩
  lit e _ safe := by
    have pitch : S.clock.Pitch (fun i : s.G 0 => s.X i) (s.X (s.hub 1)) := by
      rw [safe.slate.color]
      exact safe.slate.pitch _
    obtain ⟨x, u, eq⟩ := safe.slate.counterpart sub ⟨_, pin⟩ pitch
      (fun _ => 1) (fun _ => zero_le_one) zero_lt_one
    exact Fold.lit_of_paint _ e u (fun _ => zero_lt_one) eq.symm

open Solo ArithmeticIntersections Arith

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

/-- Positive intersection suffices for thinning within a slot. -/
lemma Polished.thin_of_overlap (h : Polished s a q) {j : ℕ} {f G : Face} (sub : f ⊆ G)
    (full : G ⊆ s.G j) (pin : (s.hub j).val ∈ f)
    {x : f → ℝ} {y : G → ℝ} (pos : ∀ i, 0 < y i)
    (eq : S.clock.span (S.clock.polar (fun i : f => s.X i) x) =
      S.clock.span (S.clock.polar (fun i : G => s.X i) y))
    (P : Pulp W) (col : P.t.colors = s.X) :
    P.Thin f G :=
  ⟨sub,
    (h.slots_of_pin (sub.trans full) pin).trans (h.slots_of_pin full (sub pin)).symm,
    x, y, pos, by rw [P.panels_polar, P.panels_polar, col, eq]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
