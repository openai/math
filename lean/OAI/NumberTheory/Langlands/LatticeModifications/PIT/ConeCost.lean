module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
public import OAI.NumberTheory.Langlands.CubeGap

/-!
# Cost under amplification

Defect length observation for film follows Pillar.blur_defect (`../Pillar/Reports`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

namespace Film

variable (p : Film) {X : p.C}

theorem ν_sb (U : Sb X) :
    p.ν U.obj = p.factor * ((len p.C).sb U - (len p.C).sb ((p.depth X).push U)) := by
  rw [cost, ← Length.rk_incl_seq, p.natural, Length.rk_seq_monic _ _ U.incl_monic]
  rfl

theorem ν_defect (U V : Sb X) :
    p.ν (U.defect V) = p.factor *
      (len p.C (U.defect V) - len p.C (((p.depth X).push U).defect V)) := by
  rw [Sb.defect, ν_sb, ← Mor.seq_push, p.natural, Mor.seq_push]
  rfl

end Film

namespace Lamp

variable {B : Bench} {X Y : B.N}

theorem len_defect (p : Lamp B) {X : p.C} (U V : Sb X) :
    len p.C (U.defect V) = (len p.C).sb U - (len p.C).sb (U ⊓ V) := by
  rw [eq_sub_iff_add_eq]
  have h := (len p.C).sb_push_add V.proj U
  rw [Sb.ker_proj] at h; exact h

theorem ν_defect (p : Lamp B) {X : p.C} (U V : Sb X) :
    p.ν (U.defect V) = p.factor *
      (len p.C (U.defect V) - len p.C (((p.τ.app X).push U).defect V)) :=
  p.film.ν_defect ..

theorem ν_sb (p : Lamp B) {X : p.C} (U : Sb X) :
    p.ν U.obj = p.factor * ((len p.C).sb U - (len p.C).sb ((p.τ.app X).push U)) :=
  p.film.ν_sb ..

namespace Good

variable {p : Lamp B} (g : p.Good)
include g

theorem len_defect_wr (U V : p.Cut X) (E : B.N) :
    len p.C ((p.wr U E).defect (p.wr V E)) = len p.C (U.defect V) * B.rank E := by
  rw [len_defect, ← g.bright.wr_inf, g.bright.len_wr, g.bright.len_wr, ← sub_mul, ← len_defect]

theorem ν_defect_wr (U V : p.Cut X) (E : B.N) :
    p.ν ((p.wr U E).defect (p.wr V E)) = p.ν (U.defect V) * B.rank E := by
  rw [ν_defect, g.wr, ← g.bright.wr_push, g.len_defect_wr, g.len_defect_wr,
    ← sub_mul, ← mul_assoc, ← ν_defect]

theorem ν_wr (U : p.Cut X) (E : B.N) :
    p.ν (p.wr U E).obj = p.ν U.obj * B.rank E := by
  rw [ν_sb, g.wr, ← g.bright.wr_push, g.bright.len_wr, g.bright.len_wr,
    ← sub_mul, ← mul_assoc, ← ν_sb]

theorem ν_tensor (X E : B.N) :
    p.ν (p.eval (X ⊗ₒ E)) = p.ν (p.eval X) * B.rank E := by
  have c (Y : p.C) : p.ν Y = p.factor * (len p.C Y - (len p.C).sb (p.deep Y)) :=
    p.film.cost Y
  rw [c, c, g.deep_wr, g.bright.len_wr, p.eye.len_eval, Bench.rank_tensor, ← mul_assoc,
      ← p.eye.len_eval, ← sub_mul, ← mul_assoc]

theorem ν_eval (X : B.N) : p.ν (p.eval X) = p.unit * B.rank X := by
  rw [← p.ν_iso (p.eval.iso (tLUnit X)), g.ν_tensor]
  rfl

theorem short_wr (f : B.Arr X Y) (E : B.N) :
    p.short (B.A.wr f E) = p.short f * B.rank E := by
  have c {X Y} (f : B.Arr X Y) :
      p.short f = p.factor * len p.C ((p.eye.map f).range.defect (p.deep (p.eval Y))) := by
    rw [short, Length.rk, Mor.range_seq]
    rfl
  rw [c, c, ← g.bright.wr_range_map, g.deep_wr, g.len_defect_wr, ← mul_assoc]

theorem short_id (X : B.N) : p.short (aid (B.F X)) = p.unit * B.rank X := by
  rw [short, Bench.Eye.map_aid, Mor.aid_seq, Length.rk_proj, ← g.ν_eval]
  rfl

end Good

variable (p : Lamp B)

def thin (X : p.C) := (p.τ.app X).ker

theorem ν_thin (X : p.C) : p.ν X = p.factor * (len p.C).sb (p.thin X) :=
  p.film.cost_ker _

theorem ν_inf_thin {X : p.C} (S : Sb X) :
    p.ν S.obj = p.factor * (len p.C).sb (S ⊓ p.thin X) := by
  rw [ν_sb, thin, sub_eq_iff_eq_add'.mpr ((len p.C).sb_push_add _ S).symm]

theorem ν_quot {X : p.C} (S : Sb X) :
    p.ν S.quot = p.ν X -
      p.factor * (len p.C).sb ((p.deep X).proj.push S) := by
  have eq : p.deep S.quot = S.proj.push (p.deep X) := by
    rw [deep, deep, ← Mor.range_seq,
      ← show S.proj ≫ₐ _ = _ ≫ₐ S.proj from p.τ.natural S.proj, S.proj_epic.range_seq]
  have val (Y : p.C) : p.ν Y = p.factor * (len p.C Y - (len p.C).sb (p.deep Y)) :=
    p.film.cost Y
  rw [val, val, eq, ← mul_sub]
  congr 1
  have a := (len p.C).sb_push_add S.proj (p.deep X)
  have b := (len p.C).sb_push_add (p.deep X).proj S
  rw [Sb.ker_proj, inf_comm] at a
  rw [Sb.ker_proj] at b
  linarith only [a, b, (len p.C).sb_add_quot S]

theorem ν_coker (f : B.Arr X Y) :
    p.ν (p.eye.map f).range.quot = p.ν (p.eval Y) - p.short f := by
  rw [ν_quot, short, Length.rk, Mor.range_seq]

namespace Good
variable {p} (g : p.Good)
include g

/-- The flatness condition also works the other way. -/
theorem flat_pair : ∃ a : Scalar p.C,
    (∀ X, (a.app (p.eval X)).ker = p.deep (p.eval X)) ∧
    (∀ X, (a.app (p.eval X)).range = p.thin (p.eval X)) := by
  obtain ⟨a,h⟩ := g.flat
  refine ⟨a,h,fun X => ?_⟩
  rw [thin]
  apply (len_faithful p.C).sb_eq
  · have t : a.app (p.eval X) ≫ₐ p.τ.app (p.eval X) =
      p.τ.app (p.eval X) ≫ₐ a.app (p.eval X) := p.τ.natural (a.app (p.eval X))
    rw [Mor.range_le_ker_iff, t, ← Mor.range_le_ker_iff, h]
    exact le_rfl
  · have t := (len p.C).ker_add_rk (a.app (p.eval X))
    rw [h, deep, add_comm] at t
    exact add_right_cancel (t.trans ((len p.C).ker_add_rk _).symm)

theorem short_thin (f : B.Arr X Y) :
    p.short f = p.factor * (len p.C).sb ((p.eye.map f).push (p.thin (p.eval X))) := by
  obtain ⟨a,h,k⟩ := g.flat_pair
  have t : p.eye.map f ≫ₐ a.app (p.eval Y) = a.app (p.eval X) ≫ₐ p.eye.map f :=
    a.natural (p.eye.map f)
  rw [← k, ← Mor.range_seq, ← t, short]
  change _ = p.factor * (len p.C).rk (p.eye.map f ≫ₐ a.app (p.eval Y))
  rw [Length.rk_eq_quot_ker, Length.rk_eq_quot_ker, Mor.ker_seq, Mor.ker_seq, Sb.ker_proj, h]

theorem ν_ker (f : B.Arr X Y) :
    p.ν (p.eye.map f).ker.obj = p.ν (p.eval X) - p.short f := by
  rw [ν_inf_thin, inf_comm, g.short_thin, ν_thin, ← mul_sub]
  congr 1
  rw [eq_sub_iff_add_eq, add_comm, Length.sb_push_add]

end Good
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
