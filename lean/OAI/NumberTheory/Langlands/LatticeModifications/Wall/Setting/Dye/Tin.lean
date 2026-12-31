module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye
public import OAI.NumberTheory.Langlands.Plaques.StoneFlood
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Stone events of dyes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Plaques Set MulOpposite

namespace Setting.Dye
variable {R : Roster} {D : Setting R} {α β : Type} {U : Subgroup R.JAll} {O : Set R.JAll}

/-- Activation condition (also allows large events). -/
structure Clear (x : D.Dye α) (U : Subgroup R.JAll) (O : Set R.JAll) : Prop where
  disjoint {i k} : i ≠ k → Disjoint (x.cut i) (x.cut k)
  large (i) : x.cut i ∈ D.plaques.large
  fixed (i) : Fixed U (x.cut i)
  indep : Independent (O \ U) (⋃ i, x.cut i)

def hit (x : D.Dye α) (i) := D.plaques.extend (x.cut i)

variable {x : D.Dye α}

lemma Ok.clear (h : x.Ok U O) : x.Clear U O where
  disjoint e := h.disjoint e
  large i := D.plaques.sub (h.coin i).small
  fixed i := (h.coin i).fixed
  indep := h.total.indep

lemma Reads.hit [Finite α] {j shift} {g : α → Option β} {lo : D.Dye β}
    (h : x.Reads j shift g lo U) (hc : IsCompact (U : Set R.JAll)) (k) :
    lo.hit k = flood U ((op j⁻¹ • ·) ⁻¹' ⋃ i, ⋃ _ : g i = some k, x.hit i) := by
  rw [Dye.hit, h.cut k, D.plaques.extend_flood hc, D.plaques.extend_smul]
  simp_rw [D.plaques.extend_iUnion]
  rfl

open Classical in
def hue (x : D.Dye α) (d : D.plaques.Stone) : Option α :=
  if h : ∃ i, d ∈ x.hit i then some h.choose else none

lemma hue_ne_none {d} :
    x.hue d ≠ none ↔ ∃ i, d ∈ x.hit i := by
  unfold hue
  split <;> simp_all

namespace Clear
variable (h : x.Clear U O)
include h

lemma hue_iff {d i} :
    x.hue d = some i ↔ d ∈ x.hit i := by
  unfold hue
  split
  next hy =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact hy.choose_spec
    · intro hi
      by_contra e
      exact disjoint_left.mp
        (D.plaques.extend_disjoint (h.large _) (h.large _) (h.disjoint e))
        hy.choose_spec hi
  next hy => exact iff_of_false (by simp) (fun hi => hy ⟨i,hi⟩)

lemma hue_fixed (j) (hj : j ∈ U) (d) :
    x.hue (op j • d) = x.hue d := by
  refine Option.ext fun i => ?_
  rw [h.hue_iff,h.hue_iff]
  exact (D.plaques.extend_fixed (h.fixed _)).memFD hj d

lemma hue_unique {d j} (hj : j ∈ O)
    (hd : x.hue d ≠ none) (he : x.hue (op j • d) ≠ none) : j ∈ U := by
  obtain ⟨i,hi⟩ := hue_ne_none.mp hd
  obtain ⟨k,hk⟩ := hue_ne_none.mp he
  by_contra e
  have dis := (h.indep j ⟨hj,e⟩).mono (subset_iUnion _ i)
    (preimage_mono (subset_iUnion _ k))
  apply disjoint_left.mp (D.plaques.extend_disjoint (h.large _) (D.plaques.trans (h.large _) _) dis) hi
  rw [D.plaques.extend_smul]
  exact hk

lemma hue_lc [Finite α] : IsLocallyConstant x.hue := by
  have cl (i) : IsClopen (x.hit i) := D.plaques.clopen_extend (h.large i)
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro o
  cases o with
  | some i =>
    rw [show x.hue ⁻¹' {some i} = x.hit i from Set.ext fun _ => h.hue_iff]
    exact (cl i).isOpen
  | none =>
    have e : x.hue ⁻¹' {none} = (⋃ i, x.hit i)ᶜ := by
      ext d
      simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion]
      exact (not_iff_comm.mp hue_ne_none).symm
    rw [e]
    exact (isClosed_iUnion_of_finite fun i => (cl i).isClosed).isOpen_compl

end Clear
end Setting.Dye
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
