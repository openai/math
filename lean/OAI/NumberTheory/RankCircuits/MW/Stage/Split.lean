module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Tariff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

set_option autoImplicit false

open Divisor Real

private theorem splits [PlaceAPI] {K : Type} [Field K] [NumberField K]
    (X Y D : Divisor K) (top : 0 ≤ X ⊔ Y)
    (l : D ≤ X) (r : D ≤ Y) (deep : adelicCost K ≤ D.deg) :
    ∃ x, (X + arch (log 2)).Cost x ∧ (Y + arch (log 2)).Cost (1-x) := by
  let b (v : Place K) : K := if 0 ≤ Y v then 0 else 1
  obtain ⟨x,_,h⟩ := PlaceAPI.approx D deep b
    (by filter_upwards [Y.cofinite] with v hv; simp [b,hv])
    (fun eq => by dsimp [b]; rw [Y.consistent eq])
  have add (Z : Divisor K) (v : Place K) (a b : K)
      (ha : v.abs a ≤ exp (Z v)) (hb : v.abs b ≤ exp (Z v)) :
      v.abs (a+b) ≤ exp ((Z+arch (log 2) : Divisor K) v) := by
    rcases v with σ|v
    · rw [Divisor.add_apply,arch_arch,exp_add,exp_log (by norm_num),mul_two]
      exact (AbsoluteValue.add_le ..).trans (add_le_add ha hb)
    rw [Divisor.add_apply,arch_fin,add_zero,Place.fin_abs,map_add]
    rw [Place.fin_abs] at ha hb
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine ⟨x,fun v => ?_,fun v => ?_⟩

  · conv_lhs => rw [←sub_add_cancel x (b v)]
    refine add _ _ _ _ ((h v).trans (exp_le_exp.mpr (l v))) ?_
    dsimp [b]
    split
    · rw [map_zero]; positivity
    next e =>
      rw [map_one,one_le_exp_iff]
      have : 0 ≤ X v ∨ 0 ≤ Y v := le_max_iff.mp (top v)
      exact this.resolve_right e
  · rw [show 1-x = -(x-b v)+(1-b v) by ring]
    refine add _ _ _ _ ?_ ?_
    · rw [AbsoluteValue.map_neg]
      exact (h v).trans (exp_le_exp.mpr (r v))
    dsimp [b]
    split
    next e => simpa using e
    rw [sub_self,map_zero]
    positivity

namespace Tariff

open NSA Square
variable {k : NF}

def toll : Tariff k := arch (std (log 2))

theorem toll_nn : (0 : Tariff k) ≤ toll :=
  arch_nn (by standardize; positivity)

theorem crt [PlaceAPI] {D E F : Tariff k}
    (d : 0 ≤ D) (e : 0 ≤ E) (f : 0 ≤ F) (apart : D.Apart E)
    (deep : hurdle k + D.deg + E.deg ≤ F.deg) :
    ∃ a, (F-D+toll).Cost a ∧ (F-E+toll).Cost (1-a) := by
  unfold toll
  standardize with d e f apart deep
  refine splits _ _ (F-D-E) ?_ (sub_le_self _ e) ?_ ?_
  · intro v
    have mn : min (D v) (E v) ≤ 0 := apart v
    have nn : 0 ≤ F v := f v
    simp
    exact (min_le_iff.mp (mn.trans nn))
  · rw [sub_right_comm]; exact sub_le_self _ d
  · rw [Divisor.deg_sub,Divisor.deg_sub]; linarith

/-- Lower bound on the local max modulus in logarithms (both nonzero). -/
@[internal] def Covers (D : Tariff k) (a b : k.K) :=
  ★(D ≤ Divisor.prin a ⊔ Divisor.prin b)

theorem koszul [PlaceAPI] {D T F : Tariff k}
    (t : 0 ≤ T) (f : 0 ≤ F)
    (deep : hurdle k + 2 * D.deg ≤ F.deg)
    {a b : k.K} (an : a ≠ 0) (bn : b ≠ 0)
    (ha : D.Cost a) (hb : D.Cost b)
    (pair : (D-T).Covers a b) :
    ∃ x y, a*x+b*y=1 ∧ (F-D+(T+toll)).Cost x ∧ (F-D+(T+toll)).Cost y := by
  unfold toll
  have ia := ha.prin_le an
  have ib := hb.prin_le bn
  standardize with t f deep an bn ia ib pair
  let Z := F-D+T
  obtain ⟨x,x1,x2⟩ := splits (Z+Divisor.prin a) (Z+Divisor.prin b)
      (Z-D+Divisor.prin a+Divisor.prin b)
      (by
        rw [←add_sup]
        exact le_trans (by dsimp [Z]; simpa [← sub_eq_add_neg] using f)
          (add_le_add_right pair Z))
      (by rw [add_right_comm, sub_add_eq_add_sub]; gcongr; rw [sub_le_iff_le_add]; gcongr)
      (by rw [sub_add_eq_add_sub]; gcongr; rw [sub_le_iff_le_add]; gcongr)
      (by simp [Z]; norm_num at deep
          have nt : 0 ≤ T.deg := by simpa using Divisor.deg_mono t
          linarith)
  refine ⟨a⁻¹*x,b⁻¹*(1-x), ?_, ?_, ?_⟩
  · rw [mul_inv_cancel_left₀ an,mul_inv_cancel_left₀ bn]; ring
  · refine ((Divisor.cost_prin _).mul x1).mono ?_
    rw [Divisor.prin_inv]
    dsimp [Z]
    apply le_of_eq; abel
  · refine ((Divisor.cost_prin _).mul x2).mono ?_
    rw [Divisor.prin_inv]
    dsimp [Z]
    apply le_of_eq; abel

end Tariff
end OAI.NumberTheory.RankCircuits.MW
