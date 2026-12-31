module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.Sky
public import OAI.Combinatorics.Langlands.RankUltra
public import OAI.NumberTheory.Langlands.RankHom

/-!
# Normalized rank limit of sequences of auxiliary objects
-/

@[expose] public section
noncomputable section

open Filter hiding map_top map_bot map_inf map_sup
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

/-- Generic index for the sky construction. The independence argument needs
only the standard case ℕ; arbitrary reindexings help formulate an exact
Gaussian flags result. -/
class Weather (I : Type) where
  skyU : UFrame I
  ci : skyU.CI

abbrev skyU (I : Type) [Weather I] : UFrame I := Weather.skyU
attribute [instance] Weather.ci

instance : Weather ℕ := ⟨U,inferInstance⟩

variable {I : Type} [Weather I]

structure Obj (A : I → Stage) where
  E : ∀ i, (A i).C
  pos : ∀ᶠ i in (skyU I).f, 0 < len (A i).C (E i)

variable {A : I → Stage}

namespace Obj

open Combinatorics.Langlands

variable (X : Obj A)

abbrev sb (i : I) := Sb (X.E i)

def mult (i : I) : ℝ := (rk (⊤ : X.sb i))⁻¹

theorem mult_nonneg (i : I) : 0 ≤ X.mult i :=
  inv_nonneg.mpr (rk_nonneg _)

theorem rk_pos : ∀ᶠ i in (skyU I).f, 0 < rk (⊤ : X.sb i) := by
  simpa [sb] using X.pos

instance : RankUltraBound (skyU I) X.sb X.mult :=
  .of_top (.of_forall X.mult_nonneg) ⟨1, by
    filter_upwards [X.rk_pos] with i hi using (inv_mul_cancel₀ hi.ne').le⟩

def Lat := RankUltra (skyU I) X.sb X.mult

instance : CompleteLattice X.Lat := inferInstanceAs (CompleteLattice (RankUltra (skyU I) X.sb X.mult))
instance : Ranked X.Lat := inferInstanceAs (Ranked (RankUltra (skyU I) X.sb X.mult))
instance : CutOK X.Lat := inferInstanceAs (CutOK (RankUltra (skyU I) X.sb X.mult))

def lim : RankLimit (skyU I) X.sb X.mult X.Lat := RankUltra.lim ..

theorem surj : Function.Surjective X.lim := RankUltra.lim_surjective _ _ _

@[simp] theorem one : rk (⊤ : X.Lat) = 1 := by
  rw [← map_top X.lim]
  refine tendsto_nhds_unique (X.lim.tendsto_rk _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [X.rk_pos] with i hi using (inv_mul_cancel₀ hi.ne').symm

end Obj

structure Arrow (X Y : Obj A) where
  hom : ∀ i, RankHom (X.sb i) (Y.sb i)

namespace Arrow

variable {X Y : Obj A} (f : Arrow X Y)

theorem coef : ∀ᶠ i in (skyU I).f, Y.mult i * (f.hom i).scale = X.mult i := by
  filter_upwards [X.rk_pos,Y.rk_pos] with i hx hy
  have e := (f.hom i).rk_apply ⊤
  rw [map_top] at e
  unfold Obj.mult
  field_simp
  linarith

private theorem compatible {x y} (e : X.lim x = X.lim y) :
    Y.lim (fun i => f.hom i (x i)) = Y.lim (fun i => f.hom i (y i)) := by
  rw [Y.lim.eq_iff]
  refine (X.lim.eq_iff.mp e).congr' ?_
  filter_upwards [f.coef] with i hi
  rw [(f.hom i).rdist_apply, ← mul_assoc, hi]

def eval (x : X.Lat) : Y.Lat :=
  Y.lim fun i => f.hom i ((X.surj x).choose i)

theorem eval_lim (x) : f.eval (X.lim x) = Y.lim (fun i => f.hom i (x i)) :=
  f.compatible (X.surj _).choose_spec

def lift : RankHom X.Lat Y.Lat where
  toFun := f.eval
  map_sup' a b := by
    obtain ⟨x,rfl⟩ := X.surj a
    obtain ⟨y,rfl⟩ := X.surj b
    rw [← map_sup, eval_lim, eval_lim, eval_lim, ← map_sup]
    congr 1; funext i; exact map_sup _ _ _
  map_inf' a b := by
    obtain ⟨x,rfl⟩ := X.surj a
    obtain ⟨y,rfl⟩ := X.surj b
    rw [← map_inf, eval_lim, eval_lim, eval_lim, ← map_inf]
    congr 1; funext i; exact map_inf _ _ _
  map_top' := by
    change f.eval ⊤ = _
    rw [← map_top X.lim, eval_lim, ← map_top Y.lim]
    congr 1; funext i; exact map_top _
  map_bot' := by
    change f.eval ⊥ = _
    rw [← map_bot X.lim, eval_lim, ← map_bot Y.lim]
    congr 1; funext i; exact map_bot _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' a := by
    obtain ⟨x,rfl⟩ := X.surj a
    rw [one_mul, eval_lim]
    refine tendsto_nhds_unique (Y.lim.tendsto_rk _) ((X.lim.tendsto_rk _).congr' ?_)
    filter_upwards [f.coef] with i hi
    rw [(f.hom i).rk_apply, ← mul_assoc, hi]

theorem lift_lim (x) : f.lift (X.lim x) = Y.lim (fun i => f.hom i (x i)) := f.eval_lim _

@[simp] theorem lift_scale : f.lift.scale = 1 := rfl

end Arrow

end OAI.NumberTheory.Langlands.Separation.FlagSky
