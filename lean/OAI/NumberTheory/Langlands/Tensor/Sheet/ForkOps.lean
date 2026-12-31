module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Fork
public import OAI.NumberTheory.Langlands.Tensor.BasicOps
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
# Moving forks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Sheet

variable {X Y A ι : Type} {s : Finset X}

theorem support_place_subset [DecidableEq Y] {x : Sheet X A}
    (hx : x.support ⊆ s) (φ : X → Y) :
    (x.place φ).support ⊆ s.image φ := by
  rw [support_place]; exact Finset.image_subset_image hx

theorem direct_congr [Countable ι] (hs : s.Nonempty) {x y : ι → Sheet X A} {hx hy}
    (he : ∀ i, x i = y i) :
    direct s hs x hx = direct s hs y hy := by
  have : x = y := funext he
  subst y
  rfl

theorem place_direct [DecidableEq Y] [Countable ι] (hs : s.Nonempty)
    {x : ι → Sheet X A} (hx : ∀ i, (x i).support ⊆ s) (φ : X → Y) :
    (direct s hs x hx).place φ =
      direct (s.image φ) (hs.image _) (fun i => (x i).place φ)
        (fun i => support_place_subset (hx i) φ) := by
  rw [direct, place_mk]
  unfold place
  erw [direct_mk]
  congr 1
  apply SFormat.ext
  · intro y i j
    simp only [SFormat.map_fmt, SFormat.direct_fmt, Format.map_direct]
  · exact fun _ => rfl

variable (hs : s.Nonempty) {x y : Sheet X A} (hx : x.support ⊆ s) (hy : y.support ⊆ s)

include hs hx hy

theorem support_fork : (fork s x y).support ⊆ s := by
  rw [fork_def hs hx hy]
  exact support_direct _ _ _ _

theorem place_fork [DecidableEq Y] (φ : X → Y) :
    (fork s x y).place φ = fork (s.image φ) (x.place φ) (y.place φ) := by
  rw [fork_def hs hx hy, place_direct, fork_def (hs.image _)
    (support_place_subset hx φ) (support_place_subset hy φ)]
  apply direct_congr
  rintro (_|_) <;> rfl

end OAI.NumberTheory.Langlands.Tensor.Sheet
