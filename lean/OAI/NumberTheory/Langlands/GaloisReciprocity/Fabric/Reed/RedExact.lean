module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Axis
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Woven
public import OAI.NumberTheory.Langlands.Observable

import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.RankPP.RankExchange

/-!
# Faithful reduction of one-coordinate predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open Arith.Bundle.Panel

variable (p : Profile T.K)
variable [r.M.R.IsDense] [r.M.R.FormComplete]

theorem colen_red (x : (duo T).pred X) :
    (r.red p x).colen = p.mass * ((duo T).mass X - rk x) := by
  rw [red, Lines.colen_redSlot, ← r.M.mass_bundle,
    show rk (r.M.cut x) = rk x from r.M.emb.rk_app x]

theorem gap_red_le (x y : (duo T).pred X) : gap (r.red p x) (r.red p y) ≤ p.mass * gap x y := by
  have k := r.L.gap_redSlot_le p (r.M.cut x) (r.M.cut y)
  rw [show gap (r.M.cut x) (r.M.cut y) = gap x y from r.M.emb.gap_app x y] at k
  exact k

theorem mono_red : Monotone (r.red (X := X) p) := by
  intro x y h
  apply gap_nonpos.mp
  exact (r.gap_red_le p x y).trans (by rw [gap_eq_zero.mpr h,mul_zero])

theorem continuous_red :
    Continuous (fun t : Profile T.K × (duo T).pred X => r.red t.1 t.2) := by
  have h : Continuous (r.M.cut (X := X)) := r.M.emb.continuous
  delta red
  let g : Profile T.K × (duo T).pred X → Profile T.K × (r.M.bundle X).Cut :=
    fun t => (t.1,r.M.cut t.2)
  have k : Continuous g := continuous_fst.prodMk (h.comp continuous_snd)
  have h := (r.L.continuous_redSlot (A := r.M.bundle X)).comp k
  unfold Function.comp at h
  exact h

variable {Y : B.R.N}

theorem red_pre_le (f : Mor X Y) (y : (duo T).pred Y) :
    r.red p ((duo T).pre f y) ≤ r.M.prePan f (r.red p y) := by
  rw [red, r.M.cut_pre]
  exact ((r.L.bound_slot ..).widen_le ((r.L.curtain p).le_pre (r.M.mapObj f)) _).trans
    ((r.L.bound_slot ..).widen_pre _ _)

section

variable [r.DL] [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws] {i : Bool}

omit [r.M.R.IsDense] [r.M.R.FormComplete] [r.DL] in
theorem lights (i : Bool) (z : T.Z) (d : ℝ) :
    (r.diag z d).Lights (T.const i) := by
  have or : i = r.x ∨ i = r.y := by
    have := r.ne
    cases i <;> cases hx : r.x <;> cases hy : r.y <;> simp_all
  rcases or with rfl|rfl
  · rw [← axis_range T r.ne.symm]
    exact r.diagLaws.lights z d
  · exact (r.diagLaws.tangent z).lights d
omit [r.M.R.IsDense] [r.M.R.FormComplete] in
theorem red_sup {x y : (duo T).pred X} (hx : (T.const i).mem x) (hy : (T.const i).mem y) :
    r.red p (x ⊔ y) = r.red p x ⊔ r.red p y := by
  change r.pan (.red p (x ⊔ y)) = r.pan (.join (.red p x) (.red p y))
  refine r.eq_of_sight (p := p) le_rfl (sup_le le_rfl le_rfl) (fun z => ?_)
  rw [sight_join, sight_sp, sight_sp, sight_sp]
  exact (r.lights i z _).sp_sup hx hy

omit [r.M.R.IsDense] [r.M.R.FormComplete] in
theorem red_inf {x y : (duo T).pred X} (hx : (T.const i).mem x) (hy : (T.const i).mem y) :
    r.red p (x ⊓ y) = r.red p x ⊓ r.red p y := by
  change r.pan (.red p (x ⊓ y)) = r.pan (.meet (.red p x) (.red p y))
  refine r.eq_of_sight (p := p) le_rfl (sup_le le_rfl le_rfl) (fun z => ?_)
  rw [sight_meet, sight_sp, sight_sp, sight_sp]
  exact (r.lights i z _).sp_inf hx hy

theorem gap_red {x y : (duo T).pred X} (hx : (T.const i).mem x) (hy : (T.const i).mem y) :
    gap (r.red p x) (r.red p y) = p.mass * gap x y := by
  rw [gap_colen, ← r.red_sup p hx hy, colen_red, colen_red, gap_eq]
  ring

theorem red_pre (neutral : ∀ Z, (r.M.bundle Z).Neutral)
    (f : Mor X Y) {y : (duo T).pred Y} (hy : (T.const i).mem y) :
    r.M.prePan f (r.red p y) = r.red p ((duo T).pre f y) := by
  have hc : (r.M.prePan f (r.red p y)).colen = (r.red p ((duo T).pre f y)).colen := by
    have ht : (T.const i).mem ((duo T).map f ⊤) := (T.const i).map _ (T.const i).top
    have hy' := r.fits_red p y
    rw [r.M.colen_prePan (neutral X) (neutral Y) _ hy'.bound, colen_red,
      (r.L.bound_slot ..).cost_eq hy'.le]
    change gap (r.red p ((duo T).map f ⊤)) _ = _
    rw [r.gap_red p ht hy, gap_eq]
    congr 1
    have h := (duo T).rk_exchange f ⊤ y
    rw [top_inf_eq,(duo T).rk_top] at h
    linarith
  unfold colen at hc
  exact (eq_of_le_of_rk_ge (r.red_pre_le p f y) (by linarith)).symm

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
