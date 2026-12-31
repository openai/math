module

public import OAI.NumberTheory.Langlands.Hyper.Grade.Assemble
public import OAI.NumberTheory.Langlands.Hyper.Res
public import OAI.NumberTheory.Langlands.Hyper.Sub

/-!
# Truncating resolutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  [CharZero k]

namespace Coeff

variable (V : Coeff k C)

/-- Good truncation in degrees ≤0. -/
abbrev trunc : Subcomplex V where
  s X :=
    { carrier := {x | (V.dg X).cutoff 0 x = x ∧
          (V.dg X).cutoff 0 ((V.dg X).d x) = (V.dg X).d x}
      zero_mem' := by simp
      add_mem' := fun ⟨hx,dx⟩ ⟨hy,dy⟩ => ⟨by rw [map_add,hx,hy],
        by rw [map_add,map_add,dx,dy]⟩
      smul_mem' := fun _ _ ⟨hx,dx⟩ => ⟨by rw [map_smul,hx],by rw [map_smul,map_smul,dx]⟩ }
  res u x := fun ⟨hx,dx⟩ =>
    ⟨by rw [(V.degree_res u).cutoff 0 0 rfl, hx],
      by rw [V.d_res,(V.degree_res u).cutoff 0 0 rfl,dx]⟩
  d X x := fun ⟨_,dx⟩ => ⟨dx, by simp⟩
  scale X t x := by
    rintro ⟨hx,dx⟩
    have hc := ((V.dg X).degree_scale t).cutoff 0 0 rfl
    refine ⟨by rw [hc,hx], ?_⟩
    have he : (V.dg X).d ((V.dg X).scale t x) =
        (t:k)⁻¹ • (V.dg X).scale t ((V.dg X).d x) := by
      rw [(V.dg X).degree_d,zpow_one,inv_smul_smul₀ t.ne_zero]
    rw [he,map_smul,hc,dx]


end Coeff

omit [CharZero k] in
/-- Concentrated in nonpositive degrees. -/
def Nonpos (V : Coeff k C) : Prop :=
  ∀ ⦃X : C⦄ ⦃i : ℤ⦄ ⦃x⦄, (V.dg X).Homog i x → 0 < i → x = 0

lemma Coeff.trunc_nonpos (V : Coeff k C) : Nonpos V.trunc.coeff := by
  intro X i x hx hi
  apply Subtype.ext
  have ht : (V.dg X).Homog i x.val := (V.trunc.incl.degree X).pres hx
  rw [← x.property.1, ht.cutoff_eq, ite_eq_right (not_le.mpr hi)]
  rfl

namespace Res

variable (R : Res J L)

abbrev trunc : Res J L where
  toCoeff := R.toCoeff.trunc.coeff
  ε := R.ε.pre R.toCoeff.trunc.incl
  surj x := (R.surj x).mono (by
    rintro Y u ⟨y,dy,ey⟩
    let z := (R.dg Y).cutoff 0 y
    have dz : (R.dg Y).d z = 0 := by
      rw [← (R.dg Y).degree_d.cutoff 0 1 rfl,dy,map_zero]
    refine ⟨⟨z,(R.dg Y).cutoff_cutoff le_rfl _,by rw [dz,map_zero]⟩, Subtype.ext dz, ?_⟩
    change R.ε.app Y ((R.dg Y).cutoff 0 y) = _
    rw [← (R.ε.degree Y).cutoff 0 0 rfl,
      (L.homog_single 0 _).cutoff_eq,ite_eq_left le_rfl,ey])
  acyclic x dx ex := (R.acyclic x.val (congrArg Subtype.val dx) ex).mono (by
    rintro Y u ⟨y,dy⟩
    let z := (R.dg Y).cutoff (-1) y
    have dz : (R.dg Y).d z = R.res u x.val := by
      rw [← (R.dg Y).degree_d.cutoff (-1) 0 rfl,dy,(R.degree_res u).cutoff 0 0 rfl,x.property.1]
    refine ⟨⟨z, (R.dg Y).cutoff_cutoff (by decide) _, ?_⟩, Subtype.ext dz⟩
    rw [dz,(R.degree_res u).cutoff 0 0 rfl,x.property.1])

lemma refine_nonpos : ∃ S : Res J L, Nonpos S.toCoeff ∧ Nonempty (S.Map R) :=
  ⟨R.trunc, R.toCoeff.trunc_nonpos, ⟨⟨R.toCoeff.trunc.incl,fun _ _ => rfl⟩⟩⟩

end Res

end OAI.NumberTheory.Langlands.Hyper
