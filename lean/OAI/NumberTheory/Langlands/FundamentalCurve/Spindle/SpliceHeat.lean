module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdFilm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdCost

/-!
# Exact horizontal variance for splices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

open MeasureTheory
open scoped ENNReal
variable {X Y : C} {l : Sleeve S X} {H : S.Horizons}

namespace Sleeve
variable {x} (p : Ad H l.s x)

def rate (l : Sleeve S X) (H : S.Horizons) (x : M.Probe l.s.slot) (i) :=
  (l.priceH (advertise H l.s x) i).fuel'

omit [Abel N] [Measured N] [TensorMeasured C] [Booth S] in
lemma Lined.topH (h : l.Lined) (i) : (l.priceH p i).d ⊤ = 0 :=
  ((h.extendsV p i ⊤ (h.hi i)).2.symm.trans (l.topV i _))

end Sleeve

namespace Splice.Valid

variable {t : Sheet S Y} {g : Splice l t} (h : g.Valid)
include h

lemma lined : g.trunk.Lined := ⟨h.sheet,h.regular⟩

variable (mix : Mixes H)
include mix

lemma rate (x y i j) :
    g.trunk.rate H (Sum.elim x y) (g.key i j) =
      l.rate H x i * ENNReal.ofReal ((g.branch i).F.mass j) +
      (g.branch i).rate H y j * ENNReal.ofReal (l.F.mass i) := by
  let z := Sum.elim x y
  let p := advertise H l.s x
  let q := advertise H (g.branch i).s y
  let r := advertise H g.trunk.s z
  let a := M.eval (l.slope i) (M.square x)
  let b := M.eval ((g.branch i).slope j) (M.square y)
  let k := g.key i j
  have l₀ := h.left.thick.toLined
  have r₀ := (h.right i).thick.toLined
  obtain ⟨μ,ν,u,v,w⟩ := filmConvolution l₀.board r₀.board
    (l₀.lo i) (l₀.hi i) (r₀.lo j) (r₀.hi j) (l.F.le i) ((g.branch i).F.le j)
    mix p q r (g.lo i j) (g.hi i j) (g.trunk.F.le k)
  have e : l.rate H x i = temp μ a :=
    u.centered (a := a) (l₀.goodH p i).toIsRaw (l₀.topH p i)
  have f : (g.branch i).rate H y j = temp ν b :=
    v.centered (a := b) (r₀.goodH q j).toIsRaw (r₀.topH q j)
  have := v.finite
  have cv := v.center (a := b) (r₀.topH q j)
  refine (w.at_other (a := M.eval (g.trunk.slope k) (M.square z))
    (h.lined.goodH r k).toIsRaw (h.lined.topH r k) (a+b)
    (fun ne => h.slope ne (M.square z))).trans ?_
  rw [temp_conv cv,e,f,u.size,v.size]
  rfl

lemma energy (x y) :
    g.trunk.heat H (Sum.elim x y) =
      l.heat H x * ENNReal.ofReal (len C Y) +
      ∑ i, (g.branch i).heat H y * ENNReal.ofReal (l.F.mass i) := by
  let w := g.trunk.rate H (Sum.elim x y)
  calc
    _ = ∑ i, ∑ j, w (g.key i j) :=
      (g.e.sum_comp w).symm.trans (Fintype.sum_sigma _)
    _ = _ := by
      change _ = (∑ i, l.rate H x i) * _ + _
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w,h.rate mix,Finset.sum_add_distrib]
      rw [← Finset.mul_sum,← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun j _ => (g.branch i).F.mass_nonneg j),FlagChain.sum_mass,Sb.rk_top]
      rfl

variable (pin : H.Pinned Booth.laws)
include pin

lemma safe (z) : g.trunk.heat H z ≠ ∞ := by
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have e : z = Sum.elim x y := by funext n; cases n <;> rfl
  rw [e,h.energy mix]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (h.left.thick.safe pin _)
    ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.mpr (fun i _ =>
      ENNReal.mul_ne_top ((h.right i).thick.safe pin _) ENNReal.ofReal_ne_top)⟩

lemma trunk : g.trunk.Valid :=
  (h.lined.thicken (fun z =>
    ((h.lined.tension_le H z).trans_lt (h.safe mix pin z).lt_top).ne)).valid h.pos

lemma heated (x y) : (heater H).heat g.trunk (Sum.elim x y) =
    (heater H).heat l x + ∑ i, l.prob i * (heater H).heat (g.branch i) y := by
  have zp := (h.right h.left.nonempty.some).pos
  have fin (i) := ENNReal.mul_ne_top ((h.right i).thick.safe pin y)
    (ENNReal.ofReal_ne_top (r := l.F.mass i))
  simp only [heater]
  rw [h.energy mix,len_tObj,ENNReal.toReal_add
    (ENNReal.mul_ne_top (h.left.thick.safe pin x) ENNReal.ofReal_ne_top)
    (ENNReal.sum_ne_top.mpr (fun i _ => fin i)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal zp.le,ENNReal.toReal_sum (fun i _ => fin i),
    add_div,mul_div_mul_right _ _ zp.ne',Finset.sum_div]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (l.F.mass_nonneg i),
      Sleeve.prob,div_mul_div_comm,mul_comm (l.F.mass i)])

end Splice.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
