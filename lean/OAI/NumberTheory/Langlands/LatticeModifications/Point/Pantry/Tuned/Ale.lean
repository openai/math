module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Provisions
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef.Cook
import Mathlib.Tactic.Linarith

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry

open Wall Ordnance Filter Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {p : Pantry A} {b : Buffet} {o : Oven p.I}
    {m : p.V → ℝ} {u : ℝ}
    {f : Flare p.I} {a : Chef p.w f (Fin (portions S.dim))}

namespace Tuned
variable (k : Tuned o b m u a)
include k

lemma width_unit : a.W = b.W := by rw [Chef.W,k.money,k.width,div_inv_eq_mul,Buffet.W,mul_comm]
lemma wage : a.money = u * b.B := by rw [Chef.money,k.money,k.height,mul_comm]

lemma chunk : a.chunk p.L = b.W • p.blend m := by
  rw [Chef.chunk,k.width_unit,Chef.blend,k.mix]
  rfl

lemma dose (x : Buffet.plates p) : a.dose x = b.dose o.tension x.2 := by
  rw [Chef.dose,k.money]
  rcases x with ⟨j,⟨c,n⟩⟩
  cases c with
  | hi i _ =>
    change b.B * (1/f.w) = b.W
    rw [k.width,div_inv_eq_mul,one_mul,Buffet.W,mul_comm]
  | lo i _ =>
    change b.B * (1/f.t i) = b.B / (o.tension i - 1)
    rw [Oven.tension,add_sub_cancel_right,k.heat.t,mul_one_div]
  | tip => contradiction

lemma scale (d) : a.scale d = b.stretch d := by rw [Chef.scale,k.depth];rfl

lemma time (d x) : a.time d x = b.call p o.tension d x.2 * u := by
  rw [Chef.time,k.scale,k.heat.t,k.height]
  rfl

lemma tariff (z n) : a.tariff z n = Buffet.tariff p m z n := by
  rw [Chef.tariff,Chef.blend,k.mix]
  rfl

lemma slip {d z x n v} (h : a.Receipt d z x n v) :
    b.Slip p o.tension m x d z n u v := by
  obtain ⟨near,small,earn,fair⟩ := h
  rw [k.near,k.time] at near
  simp only [k.time,k.dose,k.tariff] at small earn fair
  exact ⟨near,small,earn,fair⟩

lemma chant {U : p.r.Labels} {Y : A.Rig} {e : p.X.Arrow Y} {M waste P}
    (h : a.Banquet p.album p.r U p.L M waste e P) :
    b.Chant p o.tension m U u e P := by
  refine ⟨fun occ x => (h.receipt occ x).imp fun _ v => k.slip v,?_⟩
  simpa only [k.scale,k.height] using h.heard

variable (r : p.Range o b)
include r

lemma list : a.list p.L = (b.N * b.W) • p.blend m := by
  rw [Chef.list,k.chunk,r.chunks,Fintype.card_fin,mul_smul]

lemma cap : a.cap = b.cap := by
  rw [Chef.cap,k.depth,k.heat.milk,k.width,div_inv_eq_mul,Buffet.cap,r.chunks,r.cost,
    Fintype.card_fin]

lemma trim : a.trim = b.trim := by
  rw [Chef.trim,k.heat.milk,k.width,div_inv_eq_mul,Buffet.trim,r.chunks,r.cost,Fintype.card_fin]

lemma tall : a.money * a.cap = b.ceiling u := by rw [k.wage,k.cap r];rfl
lemma top : a.money * a.trim = b.floor u := by rw [k.wage,k.trim r];rfl

lemma credit : a.credit = courses (b.cold u) (b.ask u) := by
  funext d
  rw [Chef.credit,k.wage]
  cases d with
  | none =>
    rw [Menu.credit,k.heat.cold,k.depth,courses,Buffet.cold,Buffet.salary,r.tip]
    simp only [mul_assoc]
  | some _ =>
    rw [Menu.credit,k.heat.hot,courses,Buffet.ask,Buffet.salary,r.tip,mul_assoc]

lemma permit (g : p.Good) (c : p.Close m b.δ) :
    a.Permit p.r b.τ p.L (courses (b.whole p) (b.reserve p)) := by
  refine ⟨r.τ,r.cash_tau,?_,?_,?_⟩
  · rw [k.cap r,k.money]
    exact r.low
  · have h := add_mem (PointedCone.smul_mem _ (sub_nonneg.mpr r.short) g.works.weak)
      (PointedCone.smul_mem _ (mul_pos r.τ (mul_pos r.count r.W)).le c.paid)
    rw [smul_sub,sub_smul,one_smul,← add_sub_assoc,sub_add_cancel] at h
    rw [k.list r,← mul_smul]
    simpa only [sub_add_sub_cancel] using add_mem g.works.dom h
  · rintro (_|x)
    · rw [courses,Buffet.whole,Chef.spared,courses,k.list r,← smul_sub]
      exact PointedCone.smul_mem _ (mul_pos r.count r.W).le c.paid
    · rw [courses,Buffet.reserve,Chef.spared,courses,k.list r,k.chunk,← sub_smul]
      have n : 1 ≤ b.N := by rw [r.chunks];exact_mod_cast (by unfold portions;omega : 1 ≤ portions S.dim)
      rw [← sub_one_mul,← smul_sub]
      exact PointedCone.smul_mem _ (mul_nonneg (sub_nonneg.mpr n) r.W.le) c.paid

end Tuned
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry
