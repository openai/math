module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.Probe.Spot
public import Mathlib.Order.Filter.Cocardinal
public import OAI.NumberTheory.Langlands.TriCat.Thick

/-!
# Pencils, positivity conditions (P4 windows:display)
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG Filter Topology

variable {ι κ : Type}

/-- A pencil in T. -/
abbrev Pencil (d : ι → ℕ) (T : DGCat.{0}) := Diag (shape ℚ d) T

namespace Pencil

variable {d : ι → ℕ} {e : κ → ℕ} {T : DGCat.{0}}

/-- Restriction along this pencil. -/
abbrev restrict (α : Pencil d T) (A : DGCat) : Strict (T ⇉ A) (cat ℚ d A) := α.pre A

/-- A pencil line in T. -/
abbrev beam (α : Pencil d T) (x : ι → ℚ) : T.Obj := α.ob (corner d x)

/-- Evaluation at pencil lines. -/
abbrev eyes (α : Pencil d T) (A : DGCat.{0}) [Stable A] (x : ι → ℚ) :
    (T ⇉ A).triCat ⥤ A.triCat := (vert A (K := T.bar) (beam α x)).h

lemma eyes_exact (α : Pencil d T) (A : DGCat.{0}) [Stable A] (x) :
    TriCat.Exact (eyes α A x) := (vert _ _).exact

/-- One-sided positivity at a single pair of pencil lines. -/
def Connects (X Y : T.Obj) : Prop :=
  ∀ i : ℤ, 0 < i → Subsingleton ((T.hom X Y).H i)

/-- One-sided positivity on neighborhoods of given real levels. -/
def LinkAt (α : Pencil d T) (x : ι → ℝ) (β : Pencil e T) (y : κ → ℝ) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
    ∀ u, real u ∈ U → ∀ v, real v ∈ V → Connects (beam α u) (beam β v)


/-- One-sided positivity linking two pencils and parameters.

It suffices that positivity holds at **all** pairs of spots for all
**positive** offsets `s`. This variant permits offsets of either sign or
zero, arbitrarily close to zero; and countably many real exceptions. -/
def Linked (α : Pencil d T) (z : ι → ℂ) (β : Pencil e T) (w : κ → ℂ) : Prop :=
  ∃ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ t in cocountable, LinkAt α (spot z (t+s)) β (spot w t)

variable {α : Pencil d T} {β : Pencil e T} {z : ι → ℂ} {w : κ → ℂ}

lemma linked_of_pos
    (h : ∀ s, 0 < s → ∀ t, LinkAt α (spot z (t+s)) β (spot w t)) :
    Linked α z β w := by
  have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  exact (pos.frequently.filter_mono nhdsWithin_le_nhds).mono
    fun s hs => Eventually.of_forall (h s hs)

lemma linked_of_same
    (h : ∀ t, LinkAt α (spot z t) β (spot w t)) :
    Linked α z β w := by
  apply frequently_nhds_iff.mpr
  intro U hU _
  exact ⟨0, hU, Eventually.of_forall (by simpa)⟩

/-- Criterion via an open condition on pairs of real levels. -/
lemma linked_of_open {s : Set ((ι → ℝ) × (κ → ℝ))} (hs : IsOpen s)
    (spot_mem : ∀ r t, t < r → (spot z r, spot w t) ∈ s)
    (pos : ∀ u v, (real u, real v) ∈ s → Connects (beam α u) (beam β v)) :
    Linked α z β w := by
  apply linked_of_pos
  intro a ha t
  have n := hs.mem_nhds (spot_mem (t+a) t (lt_add_of_pos_right _ ha))
  rw [nhds_prod_eq] at n
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp n
  exact ⟨U,hU,V,hV,fun u hu v hv => pos _ _ (h ⟨hu,hv⟩)⟩

/-- Product order criterion for a self-link. -/
lemma self_linked [Finite ι] (hz : z ∈ upper)
    (h : ∀ u v, (∀ i, u i < v i) → Connects (beam α u) (beam α v)) :
    Linked α z α z := by
  let s : Set ((ι → ℝ) × (ι → ℝ)) := ⋂ i, {p | p.1 i < p.2 i}
  apply linked_of_open (s := s)
  · exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).comp continuous_fst)
        ((continuous_apply i).comp continuous_snd)
  · intro r t h
    exact Set.mem_iInter.mpr fun i => sub_lt_sub_left
      (mul_lt_mul_of_pos_right h (hz i)) _
  · intro u v huv
    apply h
    intro i
    have h' : (u i : ℝ) < v i := Set.mem_iInter.mp huv i
    exact_mod_cast h'


variable [Stable T]

/-- Thick generation by all lines. -/
def Generates (α : Pencil d T) : Prop :=
  ∀ S : T.Obj → Prop, T.triCat.Thick S →
    (∀ x, S (beam α x)) → ∀ X, S X

/-- Positive generating pencil at a parameter. -/
structure At (α : Pencil d T) (z : ι → ℂ) : Prop where
  mem : z ∈ upper
  generates : Generates α
  linked : Linked α z α z

/-- Positive generating pencil at all parameters. -/
structure Positive (α : Pencil d T) : Prop where
  generates : Generates α
  linked (z : ι → ℂ) : z ∈ upper → Linked α z α z

lemma Positive.atParam (h : Positive α) (hz : z ∈ upper) : At α z :=
  ⟨hz,h.generates,h.linked z hz⟩

lemma positive [Finite ι] (gen : Generates α)
    (h : ∀ u v, (∀ i, u i < v i) → Connects (beam α u) (beam α v)) :
    Positive α :=
  ⟨gen,fun _ hz => self_linked hz h⟩

end Pencil
end OAI.NumberTheory.Langlands.Probe
