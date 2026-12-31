module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Paid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.On.FormLat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Alpha
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.TariffBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Paid systems give exact steps for each fee
-/

noncomputable section
namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.Trop.LatticeData

variable {k B L : Type} [Field k] [CommRing B] [Algebra k B] [Lattice L] [Nonempty L]

lemma Exact.component_mono {w : LatticeData k B L} {A B' : L} {U : System k B}
    (h : w.Exact U A B') (v : LatticeData k B L)
    (hv : w.perm = v.perm)
    (hm : Monotone fun M => w.deg M - v.deg M) :
    v.Exact U A B' := by
  let z : LatticeData k B L :=
    { w with
      deg := fun M => w.deg M - v.deg M
      mono := hm
      modular := fun M N => by linarith [w.modular M N, v.modular M N]
      shift := fun u M N => by
        have i := v.shift u M N
        rw [← hv] at i
        linarith [w.shift u M N] }
  exact h.component v z hv rfl (fun _ => (add_sub_cancel ..).symm)

end FundamentalCurve.Trop.LatticeData

namespace ArithmeticIntersections.Arith.Form
open FundamentalCurve Trop
open scoped Ac
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
variable {R : Arith} {s : k →+* R.k} {X : R.G} {F : Form X}
variable {ρ : B →ₐ[k] R.End s X} {ℓ ℓ₀ : TorsionLength R}

public lemma On.paid_exact [(F.meter s).Regular] [(F.meter s).Carries (F.meter s).height]
    (h : F.On ρ) (g : ℓ₀.FullTariff) (t : ℓ.Tariff)
    {U} {L M : F.Component} (hp : F.Paid ρ U L M) :
    (h.lat t).Exact U L M := by
  have hs : (h.lat g.toTariff).Exact U L M := by
    refine ⟨?_,?_⟩
    · rw [LatticeData.act_le, h.binds]
      exact fun b hb => hp.int b hb
    · have hr : (Reading.fixed ρ).OK (F.meter s) :=
        { rat := fun _ => h.rat
          pos := fun _ => zero_lt_one
          bound := fun x => ⟨_, fun _ => (mul_one ((F.meter s).height (ρ x))).symm.le⟩ }
      have he (x : B) : (F.meter s).height (ρ x) = Form.fee s ℓ₀ F (ρ x) := by
        rw [Form.fee,g.full]
        rfl
      rw [← h.beta_fixed _ hr he,hp.rate,h.full_deg g,h.full_deg g]
      ring
  apply hs.component_mono _ (h.perm_agree ..)
  intro M N hMN
  simp only [h.deg, ← sub_div]
  have hb : (N.val.pole M.val (aid _)) < ⊤ := by
    rw [← Form.edist_lt_top]
    exact N.edist_val_lt M
  have he := ENNReal.toReal_mono hb.ne (t.le ..)
  rw [← g.full, t.aid, g.aid, show max N M = N from sup_eq_left.mpr hMN] at he
  exact div_le_div_of_nonneg_right (by linarith) (R.rank_nonneg X)

end ArithmeticIntersections.Arith.Form
end OAI.NumberTheory.Langlands
