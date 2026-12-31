module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Glitter.GlitterTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.SectorZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Par
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SwayFlat

/-! Price ladders on the two grades. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]


variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X Y : C}


variable [LengthComplete C] [Random.API] [Degree.EnergyAPI.{0}]

def steps (k : ℤ) (i : Fin 2) : ℝ := (k:ℝ)^2 * (if i = 0 then -2 else 2)

omit [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]
  [Random.API] [Space C] in
private lemma of_spread {R : Degree (Sb X)} {u : Mor Y X} {v : Mor X Y}
    (seq : ShortExactA u v)
    (base : R u.range = ↑(-2 * len C Y : ℝ)) (top : R ⊤ = 0)
    (lo : ∀ U, R (u.push U) ≤ ↑(-2 * rk U : ℝ))
    (hi : ∀ V, R (v.pull V) ≤ R u.range + ↑(2 * rk V : ℝ)) :
    Bill R (FlagChain.two u.range).lo (FlagChain.two u.range).hi (steps 1) 0 := by
  let F := FlagChain.two u.range
  refine ⟨F.mass,fun _ => 0,fun _ => 0,F.sum_mass,by simp,by simp,fun i => ?_⟩
  have hr : rk u.range = len C Y := (len C).rk_monic seq.1
  have n := (len C).add seq
  fin_cases i


  · simp only [Fin.zero_eta,Fin.isValue,FlagChain.lo_two_zero,FlagChain.hi_two_zero]
    rw [show steps 1 0 = -2 by simp [steps]]
    refine Sway.flat bot_le (by simp) (by simp [base,hr]) (fun A _ ha => ?_)
    have hu := lo (u.pull A)
    have he : u.push (u.pull A) = A := by rw [Mor.push_pull,inf_eq_left.mpr ha]
    have hk : rk (u.push (u.pull A)) = rk (u.pull A) := (len C).sb_push_monic seq.1 _
    rw [← hk,he] at hu
    simpa using hu
  · simp only [Fin.mk_one,Fin.isValue,FlagChain.lo_two_one,FlagChain.hi_two_one]
    rw [show steps 1 1 = 2 by simp [steps]]
    refine Sway.flat le_top (by rw [base];exact EReal.coe_ne_bot _) ?_ (fun A ha _ => ?_)
    · rw [top,base,hr,Sb.rk_top,n,add_sub_cancel_right,neg_mul,← EReal.coe_add,
        neg_add_cancel,EReal.coe_zero]
    · have he : v.pull (v.push A) = A := by rw [Mor.pull_push,←seq.2.range,sup_eq_left.mpr ha]
      have hk : rk (v.push A) = rk A - rk u.range := by
        have h := (len C).sb_push_add v A
        rw [← seq.2.range,inf_eq_right.mpr ha] at h
        exact eq_sub_of_add_eq h
      simpa only [he,hk] using hi (v.push A)


namespace Glitter

variable (g : Glitter X Y)

lemma price {z : Probe} (h : z.1 + z.2 = 1) {R : Ribbon X} (hf : R.Full 0)
    (ht : ∀ d, g.tile.roll z d 0 ≤ R.tape d 0) :
    Bill R.deg (FlagChain.two g.post.enter.range).lo
      (FlagChain.two g.post.enter.range).hi (steps 1) 0 := by
  let L := solo g.post.redTile
  let H := solo g.post.greenTile
  have seq : ShortExactA g.post.enter g.post.leave :=
    ⟨g.post.monic,g.post.seq,g.post.epic⟩
  have lt : L.total z = -2 * len C Y := by
    simp [L,Mosaic.total,solo,Pennant.redTile,Tile.q,lo_q,h]
  have ht' : H.total z = 2 * len C Y := by
    simp [H,Mosaic.total,solo,Pennant.greenTile,Tile.q,hi_q,h]
  have sc := Ribbon.splice hf (L.full z) (H.full z) seq
    ((Filter.eventually_gt_atTop 2).mono (fun d hd => g.splice h hd (ht d)))
    (by rw [lt,ht',neg_mul,neg_add_cancel])
  have base : R.deg g.post.enter.range = ↑(L.total z) := by
    rw [← Mor.push_top,(sc ⊤ ⊤).1,(L.full z).top]
  refine of_spread seq (lt ▸ base) (hf.top.trans EReal.coe_zero) (fun U => ?_) (fun V => ?_)

  · rw [(sc U ⊤).1]
    simpa only [Int.cast_neg,Int.cast_ofNat] using!
      L.upper z (-2) U (by simp [L,solo,Mosaic.q,Pennant.redTile,Tile.q,lo_q,h])
  · rw [(sc ⊤ V).2,base]
    refine add_le_add le_rfl ?_
    simpa only [Int.cast_ofNat] using!
      H.upper z 2 V (by simp [H,solo,Mosaic.q,Pennant.greenTile,Tile.q,hi_q,h])

variable {L : Type} [AddCommGroup L]

lemma series {z : Probe} (h : z.1+z.2=1) (m : Mosaic L X) (x : L)
    (hm : m.Isotope) (ht : ∀ d, g.tile.roll z d 0 ≤ m.curve x d 0) (k : ℤ) :
    Bill (m.degree (k • x)) (FlagChain.two g.post.enter.range).lo
      (FlagChain.two g.post.enter.range).hi (steps k) 0 := by
  have full := m.full x
  rw [show m.total x = 0 by simp [Mosaic.total,hm _ _]] at full
  have hp := (g.price h full ht).scale (gain k)
  have he : m.degree (k • x) = gain k • m.degree x := by
    ext U
    rw [Degree.smul_apply]
    by_cases hk : k = 0
    · simp [hk,m.degree_zero,gain];left;rfl
    · let : NeZero k := ⟨hk⟩
      exact m.degree_scale ..
  rw [he]
  rw [mul_zero,show (fun i => (gain k : ℝ) * steps 1 i) = steps k from
    funext fun _ => by rw [steps,steps,Int.cast_one,one_pow,one_mul]; rfl] at hp
  exact hp

end Glitter
end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
