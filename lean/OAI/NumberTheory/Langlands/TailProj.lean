module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import OAI.NumberTheory.Langlands.DepthCuts
public import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tail projections
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C]
variable {X Y Z : C} {d : ℝ}

structure TailProj (d : ℝ) (p : Mor X Y) : Prop where
  epic : p.Epic
  exact : ExactA (tau d X) p

namespace TailProj

variable {p : Mor X Y}

theorem ker (hp : TailProj d p) : p.ker = D d X :=
  hp.exact.range.symm.trans (tau_range _ _)

theorem killed (hp : TailProj d p) : Killed d Y := by
  rw [killed_iff_tau]
  apply hp.epic.cancel.mp
  rw [← tau_nat, hp.exact.seq_eq_zero, Mor.seq_zero]

theorem isIso (hp : TailProj d p) (hx : Killed d X) : p.IsIso :=
  Mor.isIso_iff.mpr ⟨hp.exact.monic_iff.mpr (killed_iff_tau.mp hx), hp.epic⟩

theorem post (hp : TailProj d p) {f : Mor Y Z} (hf : f.IsIso) : TailProj d (p ≫ₐ f) :=
  ⟨hp.epic.seq hf.epic, (ExactA.seq_mono hf.monic).mpr hp.exact⟩

theorem h_eq (hp : TailProj d p) (ℓ : Length C ℝ) : ℓ.h X d = ℓ Y :=
  ℓ.iso ((D d X).proj_epic.iso hp.epic ((D d X).ker_proj.trans hp.ker.symm))

end TailProj

theorem tailProj_down (A : FB C) {e : ℝ} (h : d ≤ e) : TailProj d (down A h) :=
  ⟨epic_down _ _, exact_tau_down _ _⟩

theorem killed_win (d : ℝ) (A : FB C) : Killed d (win d A) :=
  (tailProj_down A le_rfl).killed

end OAI.NumberTheory.Langlands
