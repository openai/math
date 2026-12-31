module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Monotone rank scalings between objects

We use a wash to specialize interval measurements in Paper 5. A wash
is simply a `RankMono` on subobject posets. We can transport inequalities
about images and kernels of arrows when incidences are preserved, even
when the wash doesn't come from a functor on ambient abelian categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X Y Z : C} {X' Y' Z' : D}

abbrev Wash (X : C) (X' : D) := RankMono (Sb X) (Sb X')

namespace Wash

theorem length (w : Wash X X') : len D X' = w.scale * len C X := by
  simpa only [w.map_top, Sb.rk_top] using w.rk_apply ⊤

/-- Incidence bridge between washed objects, expressed using push inequalities. -/
def Follows (w : Wash X X') (v : Wash Y Y') (f : Mor X Y) (f' : Mor X' Y') : Prop :=
  ∀ U, f'.push (w U) ≤ v (f.push U)

theorem follows_zero (w : Wash X X') (v : Wash Y Y') : Follows w v 0 0 :=
  fun _ => by simp

theorem follows_aid (w : Wash X X') : w.Follows w (aid X) (aid X') :=
  fun _ => by simp

namespace Follows

variable {w : Wash X X'} {v : Wash Y Y'} {f : Mor X Y} {f' : Mor X' Y'}

theorem seq (h : w.Follows v f f') {z : Wash Z Z'} {g g'} (k : v.Follows z g g') :
    w.Follows z (f ≫ₐ g) (f' ≫ₐ g') :=

  fun U => by
    rw [Mor.seq_push, Mor.seq_push]
    exact (g'.push_mono (h U)).trans (k _)

theorem inc (h : w.Follows v f f') {U V} (p : f.push U ≤ V) :
    f'.push (w U) ≤ v V :=
  (h U).trans (v.monotone p)

theorem pull (h : w.Follows v f f') (V) : w (f.pull V) ≤ f'.pull (v V) :=
  Mor.push_le_iff.mp (h.inc (Mor.push_le_iff.mpr le_rfl))

theorem range (h : w.Follows v f f') : f'.range ≤ v f.range := by
  simpa only [w.map_top, Mor.push_top] using h ⊤

theorem gap_push (h : w.Follows v f f') (U V) :
    gap (f'.push (w U)) (v V) ≤ v.scale * gap (f.push U) V :=
  (gap_mono_left (h U) _).trans (v.gap_le ..)

theorem rk_le (h : w.Follows v f f') :
    (len D).rk f' ≤ v.scale * (len C).rk f := by
  change rk f'.range ≤ _ * rk f.range
  rw [← v.rk_apply]
  exact rk_mono h.range

end Follows

/-- Express failure of incidence by a single gap (plus a fixed shift).
Useful to deduce lower bounds from spectral order on gap tests. -/
theorem gap_push_graph (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    gap (f.push U) V = gap (U.prod V) f.graph - rk V := by
  let m : Mor (bip X Y) Y := (bip.fst ≫ₐ f) - bip.snd
  have ker : m.pull ⊥ = f.graph := Sb.ext fun _ => by
    simp [m, sub_eq_zero]
  have image : m.push (U.prod V) = f.push U ⊔ V := by
    apply Sb.ext
    intro y
    simp only [Mor.mem_push, Sb.mem_prod, Sb.mem_sup, m, Mor.sub_apply, Mor.seq_apply]
    constructor
    · rintro ⟨p,⟨hu,hv⟩,rfl⟩
      exact ⟨_, ⟨_, hu, rfl⟩, _, V.neg_mem hv, (sub_eq_add_neg _ _).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,z,hz,rfl⟩
      refine ⟨bip.pair x (-z), ?_⟩
      simp [hx, V.neg_mem hz]
  rw [← ker, ← m.gap_gc, image, gap_eq, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]

end Wash

end OAI.NumberTheory.Langlands.LatticeModifications
