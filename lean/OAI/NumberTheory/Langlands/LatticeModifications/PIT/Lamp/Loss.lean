module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Invariance of short cost and charging kernel and cokernel

For yearly arrows. Whisker on either side scales.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {B : Bench} {X X' Y Y' Z : B.N}

namespace Lamp

variable (p : Lamp B)

theorem short_seq_le_right (f : B.Arr X Y) (g : B.Arr Y Z) :
    p.short (f ≫ₐ g) ≤ p.short g := by
  rw [short,short,p.eye.map_seq,Mor.seq_assoc]
  exact mul_le_mul_of_nonneg_left ((len p.C).rk_seq_le_right ..) p.pos.le

theorem short_iso_seq {f : B.Arr X Y} (hf : f.IsIso) (g : B.Arr Y Z) :
    p.short (f ≫ₐ g) = p.short g := by
  refine le_antisymm (p.short_seq_le_right ..) ?_
  obtain ⟨i,_,k⟩ := hf
  have h := p.short_seq_le_right i (f ≫ₐ g)
  rwa [← Mor.seq_assoc,k,Mor.aid_seq] at h

namespace Good

variable {p} (h : p.Good)

include h

theorem short_seq_le_left (f : B.Arr X Y) (g : B.Arr Y Z) :
    p.short (f ≫ₐ g) ≤ p.short f := by
  rw [h.short_thin,h.short_thin,p.eye.map_seq,Mor.seq_push]
  exact mul_le_mul_of_nonneg_left ((len p.C).sb_push_le ..) p.pos.le

theorem short_seq_iso (f : B.Arr X Y) {g : B.Arr Y Z} (hg : g.IsIso) :
    p.short (f ≫ₐ g) = p.short f := by
  refine le_antisymm (h.short_seq_le_left ..) ?_
  obtain ⟨i,k,_⟩ := hg
  have e := h.short_seq_le_left (f ≫ₐ g) i
  rwa [Mor.seq_assoc,k,Mor.seq_aid] at e

theorem short_wl (f : B.Arr X Y) (E) :
    p.short (B.A.wl E f) = p.short f * B.rank E := by
  rw [Active.wl,p.short_iso_seq,h.short_seq_iso,h.short_wr]
  · exact B.F.map_isIso (IsoA.inv_isIso _)
  · exact B.F.map_isIso (IsoA.hom_isIso _)

theorem ν_ker_wr (f : B.Arr X Y) (E) :
    p.ν (p.eye.map (B.A.wr f E)).ker.obj =
      p.ν (p.eye.map f).ker.obj * B.rank E := by
  rw [h.ν_ker,h.ν_ker,h.short_wr,h.ν_eval,h.ν_eval,B.rank_tensor]
  ring

theorem ν_ker_wl (f : B.Arr X Y) (E) :
    p.ν (p.eye.map (B.A.wl E f)).ker.obj =
      p.ν (p.eye.map f).ker.obj * B.rank E := by
  rw [h.ν_ker,h.ν_ker,h.short_wl,h.ν_eval,h.ν_eval,B.rank_tensor]
  ring

theorem ν_coker_wr (f : B.Arr X Y) (E) :
    p.ν (p.eye.map (B.A.wr f E)).range.quot =
      p.ν (p.eye.map f).range.quot * B.rank E := by
  rw [p.ν_coker,p.ν_coker,h.short_wr,h.ν_eval,h.ν_eval,B.rank_tensor]
  ring

theorem ν_coker_wl (f : B.Arr X Y) (E) :
    p.ν (p.eye.map (B.A.wl E f)).range.quot =
      p.ν (p.eye.map f).range.quot * B.rank E := by
  rw [p.ν_coker,p.ν_coker,h.short_wl,h.ν_eval,h.ν_eval,B.rank_tensor]
  ring

end Good

/-- Error charged at unit cost in the Lamp. -/
def damage (f : B.Arr X Y) : ℝ :=
  p.ν (p.eye.map f).ker.obj + p.ν (p.eye.map f).range.quot

theorem damage_nonneg (f : B.Arr X Y) : 0 ≤ p.damage f :=
  add_nonneg (p.ν_nonneg _) (p.ν_nonneg _)

theorem ker_le_damage (f : B.Arr X Y) :
    p.ν (p.eye.map f).ker.obj ≤ p.damage f :=
  le_add_of_nonneg_right (p.ν_nonneg _)

theorem coker_le_damage (f : B.Arr X Y) :
    p.ν (p.eye.map f).range.quot ≤ p.damage f :=
  le_add_of_nonneg_left (p.ν_nonneg _)

namespace Good

variable {p} (h : p.Good)

include h

theorem ν_loss (f : Mor X Y) :
    p.ν (p.eye.map (B.F.map f)).ker.obj =
      p.unit * p.cost.loss f := by
  rw [h.ν_ker,h.ν_eval,Supply.Cost.loss,mul_sub]
  change _ = _ - p.unit * (p.short (B.F.map f) / p.unit)
  rw [mul_div_cancel₀ _ h.unit_pos.ne']
  rfl

theorem ν_deficit (f : Mor X Y) :
    p.ν (p.eye.map (B.F.map f)).range.quot =
      p.unit * p.cost.deficit f := by
  rw [p.ν_coker,h.ν_eval,Supply.Cost.deficit,mul_sub]
  change _ = _ - p.unit * (p.short (B.F.map f) / p.unit)
  rw [mul_div_cancel₀ _ h.unit_pos.ne']
  rfl

theorem damage_passive (f : Mor X Y) :
    p.damage (B.F.map f) = p.unit * (p.cost.loss f + p.cost.deficit f) := by
  rw [damage,h.ν_loss,h.ν_deficit,mul_add]

theorem short_iso {f : B.Arr X Y} (hf : f.IsIso) :
    p.short f = p.ν (p.eval X) ∧ p.short f = p.ν (p.eval Y) := by
  constructor
  · rw [← Mor.aid_seq f,h.short_seq_iso _ hf,h.short_id,h.ν_eval]
  · rw [← Mor.seq_aid f,p.short_iso_seq hf,h.short_id,h.ν_eval]

theorem damage_iso {f : B.Arr X Y} (hf : f.IsIso) : p.damage f = 0 := by
  rw [damage,h.ν_ker,p.ν_coker,← (h.short_iso hf).1,← (h.short_iso hf).2,sub_self,zero_add]

theorem damage_iso_seq {f : B.Arr X Y} (hf : f.IsIso) (g : B.Arr Y Z) :
    p.damage (f ≫ₐ g) = p.damage g := by
  rw [damage,h.ν_ker,p.ν_coker,damage,h.ν_ker,p.ν_coker,p.short_iso_seq hf,
    ← (h.short_iso hf).1, ← (h.short_iso hf).2]

theorem damage_seq_iso (f : B.Arr X Y) {g : B.Arr Y Z} (hg : g.IsIso) :
    p.damage (f ≫ₐ g) = p.damage f := by
  rw [damage,h.ν_ker,p.ν_coker,damage,h.ν_ker,p.ν_coker,h.short_seq_iso _ hg,
    ← (h.short_iso hg).2,← (h.short_iso hg).1]

theorem damage_wr (f : B.Arr X Y) (E) :
    p.damage (B.A.wr f E) = p.damage f * B.rank E := by
  rw [damage,damage,h.ν_ker_wr,h.ν_coker_wr,add_mul]

theorem damage_wl (f : B.Arr X Y) (E) :
    p.damage (B.A.wl E f) = p.damage f * B.rank E := by
  rw [damage,damage,h.ν_ker_wl,h.ν_coker_wl,add_mul]

end Good

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
