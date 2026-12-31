module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve.Mount
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollCuts
public import OAI.NumberTheory.Langlands.RankHom
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollEnergy
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumReg
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Map

/-!
# Drum etude
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Combinatorics.Langlands


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

open Entangle
variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}
variable {d : Drum S ι X Y}
variable [Measured C]

def Scroll.set (a : Scroll d) : RankHom a.Tray (Sb Y) where
  toFun := a.write
  map_top' := by rw [← a.read_top,a.forth d.g.split.stable_top]
  map_bot' := by rw [← a.read_bot,a.forth d.g.split.stable_bot]
  map_inf' x y := a.read_inj (a.stable _) ((a.stable x).inf (a.stable y)) (by
    rw [a.back,a.read_inf,a.back,a.back])
  map_sup' x y := a.read_inj (a.stable _) ((a.stable x).sup (a.stable y)) (by
    have e : a.read (a.write x ⊔ a.write y) = a.read (a.write x) ⊔ a.read (a.write y) := by
      ext i : 1
      simp [Scroll.read,d.at_sup (a.stable _) (a.stable _)]
    rw [a.back,e,a.back,a.back])
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [one_mul,rk_pi,a.rk_write]

variable [LengthComplete C] {J : Type} [Fintype J]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable (h : d.Good) (p : Frame M J d.s.slot)

def Drum.Good.etude : Chart (Sb Y) J where
  reg := d.reg
  deg K := (M.eval (d.cash K)).comp (M.focus p)
  reg_bot := h.bot
  reg_top := h.top
  reg_inf := h.inf
  reg_sup := Drum.reg_sup
  deg_bot := by simp [d.cash_bot]
  deg_sym _ _ := by simp
  bounded _ hA := (h.live (M.psd_focus _ hA)).bound
  supermod _ hA _ _ hx hy := h.super_add hx hy (M.psd_focus _ hA)

namespace Scroll
variable (a : Scroll d) (k : a.wrap.Lined)

lemma read_reg {x} (s : d.g.split.Stable x) :
    (k.low p).reg (a.read x) ↔ d.reg x := by
  rw [Drum.reg, and_iff_right s,a.k.forall_congr_right.symm]
  rfl

lemma write_reg (u) : d.reg (a.write u) ↔ (k.low p).reg u := by
  rw [← a.read_reg p k (a.stable _),a.back]

lemma read_fee (x A) : (k.low p).deg (a.read x) A = (h.etude p).deg x A := by
  rw [k.low_d]
  change _ = M.eval (d.cash x) (M.focus p A)
  rw [Drum.cash,M.sum_eval,LinearMap.sum_apply,← a.k.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [read,Drum.local_bill, Drum.localPrice,Sleeve.priceV,shelf,Office.shift,
    cellPrice,feeCell,M.sub_eval]
  erw [a.same h,a.stamp,a.lo,a.size]
  rfl

lemma write_fee (u A) : (h.etude p).deg (a.write u) A = (k.low p).deg u A := by
  rw [← a.read_fee h p k,a.back]

lemma etude_ax (ax : AX (k.low p) M.kappa (k.rentL p)) :
    AX (h.etude p) M.kappa (k.rentL p) := by
  rw [← one_smul ℝ (k.rentL p)]
  refine ax.transfer a.set ?_ ?_
  · intro x
    constructor
    · intro hx
      exact ⟨a.read x,(a.read_reg p k hx.1).mpr hx,a.forth hx.1⟩
    · rintro ⟨u,hu,rfl⟩; exact (a.write_reg p k _).mpr hu
  · intro u _
    simpa only [show a.set.scale = 1 from rfl,one_smul] using!
      LinearMap.ext (a.write_fee h p k u)

lemma etude_w {A} (hA : A ∈ tests J) :
    (h.etude p).w A = (k.low p).w A := by
  rw [k.low_w p hA]
  exact a.fuel h k.sheet (M.psd_focus _ hA)

end Scroll

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
