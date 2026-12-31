module

public import OAI.NumberTheory.Langlands.Transverse.Loom.Subwire
public import OAI.NumberTheory.Langlands.Depths.Slice
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Reading projections on a window

Hypotheses for any one window. It realizes tensor cylinder operations,
compatibly with tensor products (as after shifting the window to
`[-d,0]`); window modules have separating evaluators with profile laws;
realized bundles are flat of the window width, at all evaluators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse.Loom

open scoped Ac
open Depths

universe u

variable {B C : Ac.{u}} [Tensor B] [Abel C] [Depths C] [SemTensor C]
variable (w : Loom B C) {I : Type*} (d : ℝ) (ℓ : I → Length C ℝ)

/-- Window hypotheses; also use right exactness and DepthBounded. -/
structure Window : Prop where
  pos : 0 < d
  sep : Separating ℓ
  flat (X : B) (i : I) : (ℓ i).Flat d (w.F X)
  tensor (X Y : B) :
    ∃ e : IsoA (w.F X ⊗ₒ w.F Y) (w.F (X ⊗ₒ Y)),
      (∀ U, w.cyl Y U = e.hom.push (U.tensor ⊤)) ∧
      (∀ V, w.lcyl X V = e.hom.push ((⊤ : Sb (w.F X)).tensor V))

namespace Window

variable {w d ℓ} (h : w.Window d ℓ)
variable (X Y : B) (i : I)
include h

theorem killed : Killed d (w.F X) :=
  (h.flat _ (Classical.choice h.sep.nonempty)).killed

variable [TensorRightExact C] [∀ i, (ℓ i).DepthBounded]
variable {t ε : ℝ}

theorem cyl_K (he : 0 < ε) :
    w.cyl Y (K ε (w.F X)) = K ε (w.F (X ⊗ₒ Y)) := by
  obtain ⟨e,c,_⟩ := h.tensor X Y
  rw [c,h.sep.tensor_K (h.killed _) (h.flat _) he.le,e.push_eq_pull,pull_K _ e.inv_monic]

theorem cyl_slice (ht : 0 ≤ t) (he : 0 < ε) (U : Sb (w.F X)) :
    w.cyl Y (slice t ε U) = slice t ε (w.cyl Y U) := by
  obtain ⟨e,c,_⟩ := h.tensor X Y
  rw [slice,cyl_inf,h.cyl_K _ _ he,c,h.sep.tensor_dCut (h.killed _) (h.flat _) ht,
      push_dCut,c,slice]

theorem sb_cyl (U : Sb (w.F X)) :
    (ℓ i).sb (w.cyl Y U) = (ℓ i).sb U * (ℓ i).profile (w.F Y) 0 := by
  obtain ⟨e,c,_⟩ := h.tensor X Y
  rw [c,(ℓ i).sb_push_monic e.hom_monic,(h.sep.law i).cyl (h.killed _) (h.flat _ _)]

theorem profile_cyl (U : Sb (w.F X)) (t : ℝ) :
    (ℓ i).profile (w.cyl Y U).obj t = (ℓ i).profile U.obj t * (ℓ i).profile (w.F Y) 0 := by
  obtain ⟨e,c,_⟩ := h.tensor X Y
  obtain ⟨k⟩ := h.sep.iso_tensor (h.killed X) (h.flat Y) U
  rw [c, ← (ℓ i).profile_iso (Depths.iso_push e.hom_monic _).some,
    ← (ℓ i).profile_iso k,(h.sep.law i).profile_flat ((h.killed _).sub _) (h.flat _ _)]

theorem overlap (U : Sb (w.F X)) (V : Sb (w.F Y)) :
    (ℓ i).sb (w.cyl Y U ⊓ w.lcyl X V) ≤ (ℓ i).profile V.obj 0 * (ℓ i).sb U := by
  obtain ⟨e,c,l⟩ := h.tensor X Y
  rw [c,l, ← e.hom_monic.push_inf,(ℓ i).sb_push_monic e.hom_monic,
    ← (ℓ i).sb_push_monic (tBraid _ _).hom_monic,
    (tBraid _ _).hom_monic.push_inf,Sb.braid_push_tensor,Sb.braid_push_tensor,inf_comm]
  exact (h.sep.law i).overlap_le h.pos.le (h.flat ..) (h.flat ..) _ _

def short (he : 0 < ε) : w.Shrink where
  cut X := K ε (w.F X)
  sends _ := sends_K _ _
  stable X Y := h.cyl_K X Y he

variable (he : 0 < ε)
variable {X Y}

theorem short_len (he' : ε ≤ d) :
    ℓ i ((h.short he).loom.F X) = ε * (ℓ i).profile (w.F X) 0 := by
  change (ℓ i).sb (K ε _) = _
  rw [(ℓ i).sb_K,(h.flat _ _).linear_profile,min_eq_left he',max_eq_left he.le]

theorem short_cyl (Y : B) (U : Sb ((h.short he).loom.F X)) :
    (ℓ i).sb ((h.short he).loom.cyl Y U) = (ℓ i).sb U * (ℓ i).profile (w.F Y) 0 := by
  let s := h.short he
  change (ℓ i).sb (s.loom.cyl Y U) = _
  erw [← (ℓ i).sb_push_monic (s.monic _),s.push_cyl,h.sb_cyl,
      (ℓ i).sb_push_monic (s.monic _)]
  rfl

def piece (t : ℝ) (U : Sb (w.F X)) : Sb ((h.short he).loom.F X) :=
  ((h.short he).i X).pull (slice t ε U)

theorem push_piece (U : Sb (w.F X)) :
    ((h.short he).i X).push (h.piece he t U) = slice t ε U := by
  rw [piece,Mor.push_pull,Shrink.range,inf_of_le_left]; exact slice_le_K ..

theorem sb_piece (U : Sb (w.F X)) :
    (ℓ i).sb (h.piece he t U) = (ℓ i).sb (slice t ε U) := by
  erw [← (ℓ i).sb_push_monic ((h.short he).monic _),push_piece]

theorem piece_cyl (ht : 0 ≤ t) (Y : B) (U : Sb (w.F X)) :
    (h.short he).loom.cyl Y (h.piece he t U) = h.piece he t (w.cyl Y U) := by
  apply ((h.short he).monic _).push_injective
  erw [Shrink.push_cyl,push_piece,push_piece,h.cyl_slice _ _ ht he]

theorem piece_map (f : Mor X Y) (U : Sb (w.F X)) :
    ((h.short he).loom.F.map f).push (h.piece he t U) ≤ h.piece he t ((w.F.map f).push U) := by
  apply ((h.short he).monic _).push_le_push.mp
  erw [Shrink.map,push_piece,push_piece]
  exact push_slice_le ..

theorem piece_balance (ht : 0 ≤ t) (V : Sb (w.F Y)) (U : Sb ((h.short he).loom.F X)) :
    (ℓ i).sb ((h.short he).loom.cyl Y U ⊓ (h.short he).loom.lcyl X (h.piece he t V))
      ≤ (ℓ i).profile V.obj t * (ℓ i).sb U := by
  erw [← (ℓ i).sb_push_monic ((h.short he).monic _),((h.short he).monic _).push_inf,
    Shrink.push_cyl,Shrink.push_lcyl,push_piece]
  refine (h.overlap ..).trans ?_
  erw [profile_slice _ ht he,(ℓ i).sb_push_monic ((h.short he).monic _)]
  exact le_rfl

end Window
end OAI.NumberTheory.Langlands.Transverse.Loom
