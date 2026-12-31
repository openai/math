module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesTrack

/-!
# Surfaces on an open exhaustion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Surface

open Filter

variable {X : Type*} [TopologicalSpace X] {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    (P : Surface X A)

/-- Constant-chart env. -/
abbrev plateau (D : Set X) (h : ℝ) := P.env D (fun _ => h)

namespace Rich
variable {P} {D : Set X}

lemma plateau_forms (h : P.Rich D) (o : IsOpen D) (c : ℝ) :
    P.Forms (P.plateau D c) D (fun _ => c) :=
  h.forms (Soft.const o c)

lemma persistent (h : P.Rich D) (o : IsOpen D) : Track (P.plateau D) :=
  P.track (h.plateau_forms o)

lemma plateau_sub (h : P.Rich D) (o : IsOpen D) {E} (e : IsOpen E) (sub : E ⊆ D) (c : ℝ) :
    P.plateau E c ≤ P.plateau D c :=
  ((h.subset sub).plateau_forms e c).extend (h.plateau_forms o c) sub

lemma plateau_iUnion [RankCC A] {d : ℕ → Set X} (h : P.Rich (⋃ i, d i))
    (o : ∀ i, IsOpen (d i)) (mon : Monotone d)
    (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, gap (P.plateau (⋃ i, d i) c) (P.plateau (d n) c) < ε := by
  have hi i := h.subset (Set.subset_iUnion d i)
  have f i := (hi i).plateau_forms (o i) c

  let g i := P.plateau (d i) c
  have mg : Monotone g := fun _ j ij => (hi j).plateau_sub (o _) (o _) (mon ij) c
  have bd : ∀ x ∈ Set.range g, x ≤ P.plateau (⋃ i, d i) c := by
    rintro _ ⟨i,rfl⟩
    exact h.plateau_sub (isOpen_iUnion o) (o i) (Set.subset_iUnion d i) c
  obtain ⟨a,u,ha⟩ := directed_rank_limit _ (Set.range_nonempty g)
    (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact ⟨_,⟨max i j,rfl⟩,mg (le_max_left ..),mg (le_max_right ..)⟩)
    (fun _ hx => rk_mono (bd _ hx))
    (RankCC.complete ⊥ _) (fun _ hx => ⟨bot_le,bd _ hx⟩)
  have le := (h.plateau_forms (isOpen_iUnion o) c).le (b := a)
    (covers_iUnion.mpr fun i => (f i).le_iff.mp (u ⟨i,rfl⟩))
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := ha ε he
  filter_upwards [eventually_ge_atTop i] with j hj
  exact ((gap_mono_left le _).trans (gap_anti_right (mg hj) _)).trans_lt hi

end Rich
end OAI.NumberTheory.Langlands.LatticeModifications.Surface
