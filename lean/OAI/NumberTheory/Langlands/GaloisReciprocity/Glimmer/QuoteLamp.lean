module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Lamp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Coupon
public import OAI.Analysis.Langlands.Age.Profile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Quote split into lamp patches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)


open Pressure ArithmeticIntersections

variable (F : GField)

/-- Pattern of whole-label doses. -/
def bars (g : b.J) : Profile F.G :=
  (b.song F (b.pad F g)).toProfile

namespace Valid

open Analysis.Langlands

variable [Annuli.Pricer] {b} (hb : b.Valid)
include hb

lemma pattern {mask n} (hd : b.Descends mask F n) : b.Pattern (b.bars F) := by
  intro g z
  rw [bars, Age.toProfile_apply_of_nonneg (hb.song_compact F _) (hb.song_nonneg F _)]
  exact hb.song_pad F hd g z

lemma song_eq_sup (k) (t : NNReal) :
    t • (b.song F k).toProfile =
      Finset.univ.sup (fun j => t • (b.note F (k,j)).toProfile) := by
  have hle (j) : t • (b.note F (k,j)).toProfile ≤
      Finset.univ.sup (fun j => t • (b.note F (k,j)).toProfile) :=
    Finset.le_sup (f := fun j => t • (b.note F (k,j)).toProfile) (Finset.mem_univ j)
  apply le_antisymm
  · intro z
    rw [Profile.smul_apply,Age.toProfile_apply_of_nonneg (hb.song_compact F _)
      (hb.song_nonneg F _)]
    by_cases h : b.song F k z = 0
    · rw [h,mul_zero]
      exact Profile.nonneg ..
    obtain ⟨j,hj⟩ := b.band_exists (hb.song_occurs F h).2
    have hh := hle j z
    rw [Profile.smul_apply,Age.toProfile_apply_of_nonneg (hb.note_compact F _)
      (hb.note_nonneg F _),note,Age.cut_apply _ (b.band_ordConnected _),ite_eq_left hj] at hh
    exact hh
  · exact Finset.sup_le fun j _ z =>
      mul_le_mul_of_nonneg_left (Age.toProfile_mono (hb.note_compact F _) (hb.song_compact F _)
        (hb.note_le_song F _) z) t.coe_nonneg


variable {R : Arith} [R.Coherent] {S : Mixed.Spindle R} {P : Panel R b.J} {w : ℝ}
  (hs : Price.IsSlots (S.X w) 1 w (S.slot w F))

omit hb [Annuli.Pricer] in
private lemma tensor_fin {I : Type} (s : Finset I) (x : I → (S.X w).Cut) (y : P.E.Cut) :
    (s.sup x).tensor y = s.sup (fun i => (x i).tensor y) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Sb.sup_tensor,ih]

include hs

lemma quote_lamp {mask n} (hd : b.Descends mask F n)
    (ht : P.ByTag b.mark n) (r θ : ℝ) (f : ℝ → ℝ) :
    quote S (b.bars F) P r θ w f =
    (((S.X w).tensor P.E).height
      (⨆ i : b.Lamp F, ⨆ t,
        (S.slot w F ((r * (θ + f t)).toNNReal • (b.note F i).toProfile)).tensor
          ((P.raw (b.reader F i.1)).ge t))).toReal := by
  unfold quote bars
  have hm (g) : P.raw g = P.raw (b.reader F (b.pad F g)) :=
    ht (hd.tag (by rw [proj_reader]; rfl))
  apply congrArg (fun x => (((S.X w).tensor P.E).height x).toReal)
  simp only [hb.song_eq_sup,hs.slot_finset_sup,
    tensor_fin (P := P)]
  simp only [Finset.sup_univ_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun g => iSup_le fun t => iSup_le fun j => ?_
    rw [hm g]
    exact le_iSup_of_le (b.pad F g,j) (le_iSup_of_le t le_rfl)
  · refine iSup_le fun i => iSup_le fun t => le_iSup_of_le (b.reader F i.1)
      (le_iSup_of_le t (le_iSup_of_le i.2 ?_))
    rw [pad_reader]

end Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
