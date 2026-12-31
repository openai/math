module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Ad
import OAI.NumberTheory.Langlands.FuelChain
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Heat comparison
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

open scoped ENNReal

open Filter Topology

lemma outweigh {ι : Type} [Fintype ι] {Z W : M.Sq ι} (hz : M.PD Z) (hw : M.PSD W) :
    ∃ a : ℝ, 0 < a ∧ M.PD (a • Z - W) := by
  have h : Tendsto (fun t : ℝ => Z - t • W) (𝓝[>] 0) (𝓝 Z) := by
    simpa [ContinuousWithinAt] using! (continuous_const.sub (continuous_id'.smul continuous_const) :
      Continuous (fun t : ℝ => Z - t • W)).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  obtain ⟨t,ht,h⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    (h.eventually hz.near)).exists
  have hp : 0 < t := ht
  refine ⟨_, inv_pos.mpr hp, ?_⟩
  simpa [smul_sub,hp.ne'] using
    (h (hz.hermitian.sub (hw.smul hp.le).hermitian)).smul (inv_pos.mpr hp)

namespace Sleeve
variable {X : C} (l : Sleeve S X) {H : S.Horizons}
variable {x : M.Probe l.s.slot} (p : Ad H l.s x)

def priceH (i : Fin l.n) : Office (l.F.Cell i) :=
  (p.office.cell (l.F.le i)).shift (M.eval (l.slope i) (M.square x))

def heat (H : S.Horizons) (x : M.Probe l.s.slot) :=
  ∑ i, (l.priceH (advertise H l.s x) i).fuel'

namespace Lined
variable {l} (h : l.Lined)
include h

lemma goodH (i) : (l.priceH p i).Good :=
  Office.shiftGood (p := p.office.cell _)
    ((p.good h.board).cell _ (p.admits (h.lo i)) (p.admits (h.hi i))) _

lemma extendsV (i u) (hu : (l.priceV i (M.square x)).reg u) :
    (l.priceH p i).reg u ∧ (l.priceV i (M.square x)).d u = (l.priceH p i).d u :=
  ⟨p.admits hu,by
    simp only [priceV,priceH,shelf,Office.shift,Office.cell,
      p.agree (a := u.val) hu,p.agree (h.lo i)]⟩

lemma heat_eq : l.heat H x = ∑ i, (l.priceH p i).fuel' := by
  unfold heat
  refine Finset.sum_congr rfl fun i _ => ?_
  have q := (advertise H l.s x).multiple h.board p (h.lo i) (h.hi i) (l.F.le i)
  unfold priceH
  rw [(q.shift _).fuel zero_le_one]
  simp

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

lemma heat_room : l.heat H x = (p.room h.sheet).wH l.F :=
  h.heat_eq p

lemma tension_le (H : S.Horizons) (x) : l.tension (M.square x) ≤ l.heat H x :=
  Finset.sum_le_sum fun i _ => Office.fuel_sub (p := l.priceV i _) (q := l.priceH _ i)
    (h.goodV (M.psd_square x) i).toIsRaw (h.goodH _ i).toIsRaw (h.extendsV _ i)

end Lined

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

namespace Thick
variable {l} (h : l.Thick)
include h

lemma budget : ∃ Z, M.PD Z ∧ l.tension Z ≠ ∞ := by
  obtain ⟨Z,hz,hf⟩ := h.finite
  exact ⟨_,hz,(h.toLined.bounded_iff hz.psd).mpr hf⟩

variable (hp : H.Pinned Booth.laws)
include hp

lemma safe (x) : l.heat H x ≠ ∞ := by
  obtain ⟨Z,hz,hf⟩ := h.budget
  obtain ⟨a,ha,hd⟩ := outweigh hz (M.psd_square x)
  let p := advertise H l.s x
  rw [h.toLined.heat_room p]
  refine ((p.valid hp h.sheet).weak l.F _ (hz.smul ha) hd h.regular ?_).1
  change l.tension (a • Z) ≠ ∞
  rw [h.toLined.tension_scale hz.psd ha.le]
  exact ENNReal.mul_ne_top (by simp) hf

lemma safe_V {Z} (hz : M.PSD Z) : l.tension Z ≠ ∞ :=
  h.toLined.from_square (fun x =>
    ((h.toLined.tension_le H x).trans_lt (h.safe hp x).lt_top).ne) hz

lemma compare (cmp : Pin.ComparisonTheorem) (p : Ad H l.s x) :
    (p.room h.sheet).Weak l.F (M.square x) ∧ (p.room h.sheet).HC l.F (M.square x) :=
  cmp _ (p.valid hp h.sheet) l.F h.regular h.budget (h.safe_V hp (M.psd_square x))

end Thick

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
