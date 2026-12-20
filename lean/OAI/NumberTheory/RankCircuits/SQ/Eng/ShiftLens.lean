/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pool.Length
public import OAI.NumberTheory.RankCircuits.Pool.Tiny
public import OAI.NumberTheory.RankCircuits.SQ.VerBill
public import OAI.NumberTheory.RankCircuits.Rectangle.LensOn
public import OAI.NumberTheory.RankCircuits.SQ.AutBudget
public import OAI.NumberTheory.RankCircuits.WFlags.Lift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {W : C.Obj}

private theorem delta_shift_bound {U U' V V' : W.Sub} {c : G.R} (f : W ⟶ₕ W)
    (h : f.image U ≤ U') (k : f.image V ≤ V')
    (cost : V'.dim ≤ V.dim + c) (coker : (⊤ : W.Sub).dim ≤ (f.image ⊤).dim + c) :
    |U'.delta V' - U.delta V| ≤ U'.dim - U.dim + 3*c := by
  have loss {T T' : W.Sub} (m : f.image T ≤ T') : T.dim ≤ T'.dim + c := by
    have l : T ⊓ f.ker ≤ ⊤ ⊓ f.ker := inf_le_inf le_top le_rfl
    cash only [Sub.dim_mono l, Sub.dim_mono m, coker, f.dim_inf_ker_add_image T,
      f.dim_inf_ker_add_image ⊤]
  have p : f.image (U ⊔ V) ≤ U' ⊔ V' := by rw [Hom.image_sup]; exact sup_le_sup h k
  have q : f.image (U ⊓ V) ≤ U' ⊓ V' :=
    le_inf ((f.image_mono inf_le_left).trans h) ((f.image_mono inf_le_right).trans k)
  rw [Sub.delta_eq, Sub.delta_eq]
  cash only [loss p, loss q, cost, U.dim_inf_add_sup V, U'.dim_inf_add_sup V']

end

variable {z : Station} {s L H : Slot} {p : HPrime} {A : z.mat}

private theorem steer_cut (hs : z.Live s) (hp : z.Has p)
    (ha : z.ReadyVer z.u A)
    {u : (z.X s).Aut} (hu : u.hom = z.ver s A)
    {V : z.H.Obj} {f : V ⟶ₕ V} (q : z.Y s p .canon ⟶ₕ V)
    (comm : f.comp q = q.comp (z.verY s p .canon .canon A)) (U) :
    let r W := q.image (z.paint s p .canon W)
    let a := z.home s .canon
    f.image (r U) ≤ r (u.image U) ∧
      (r (u.image U)).dim ≤ (f.image (r U)).dim + a.refund a u.hom ⊤ ⊥ p := by
  intro r a
  have sp : a.Spec a p u.hom (z.verY s p .canon .canon A) := by
    rw [hu]
    exact z.slot_spec_ver (M := .const .canon) (N := .const .canon) hs hp 0 0 z.valid_canon z.valid_canon
      (by trop only [ha.mod]) (ha.ok.flies ..)
  dsimp only [r]
  rw [←Hom.image_comp, comm, Hom.image_comp]
  have l := q.image_mono (sp.red_image U)
  refine ⟨l, ?_⟩
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_trans _ (sp.refund_inj_image u.bijective.1 U)
  rw [sp.refund_eq]
  simp only [Hom.pass, a.red_bot hp, sup_bot_eq]
  apply le_trans _ (q.leak_image_le ..)
  rw [Sub.leak_eq, sup_eq_left.mpr l]
  exact le_rfl

variable {u : (z.X L).Aut} {v : (z.X H).Aut}

private theorem shift_hit (ha : z.ReadyVer z.u A) (hu : u.hom = z.ver L A)
    (hv : v.hom = z.ver H A) (hp : p ∈ z.hits L H) (U V) :
    let P := z.poolLowCut hp
    let Q := z.poolHighCut hp
    let a := z.home H .canon
    |(P (u.image U)).delta (Q (v.image V)) - (P U).delta (Q V)| ≤
      (P (u.image U)).dim - (P U).dim + 3 * a.refund a v.hom ⊤ ⊥ p := by
  intro P Q a
  have ok := z.okLocal_vertical.mpr (ha.ok.integralAt p)
  have c := z.coherent_vertical p A
  have ll := z.hits_low hp
  have lh := z.hits_high hp
  have beam := z.beam_commOn (z.hits_pairing hp) ll (HitSide.lo.low_sub ..).le lh
    (HitSide.lo.high_sub ..).le ok ok c c (by standardize; intros; rfl)
  have i := steer_cut ll (z.hits_has hp) ha hu _ beam.1 U
  have j := steer_cut lh (z.hits_has hp) ha hv _ beam.2
  refine delta_shift_bound _ i.1 (j V).1 ((j V).2.trans (add_le_add_left (Hom.dim_image_le ..) _)) ?_
  have t := (j ⊤).2
  rw [Hom.image_top, v.range_eq] at t
  rw [← Q.top]
  exact t

theorem shift_pool (ha : z.ReadyVer z.u A) (hu : u.hom = z.ver L A)
    (hv : v.hom = z.ver H A) (U V) :
    let P := z.poolLow L H
    let Q := z.poolHigh L H
    let a := z.home H .canon
    |(P (u.image U)).delta (Q (v.image V)) - (P U).delta (Q V)| ≤
      (P (u.image U)).dim - (P U).dim + 3 * a.rebate a v.hom ⊤ ⊥ := by
  intro P Q a
  have l := a.legal_refund_p a v.hom ⊤ ⊥
  have r : Scale.sum (fun i : z.hitIdx L H => a.refund a v.hom ⊤ ⊥ (ival i)) ≤
      a.rebate a v.hom ⊤ ⊥ := by
    rw [z.sum_hitIdx L H _ l]
    exact Scale.sumOn_le_of_subset (t := z.primes) l (fun _ hp => z.hits_has hp)
      (fun _ _ _ => a.refund_nonneg ..)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by norm_num)))
  simp (disch := licit) only [P,Q,poolLow_eq,poolHigh_eq,Sub.delta,Sub.leak_pi,Sub.dim_pi]
  rw [abs_le]
  constructor
  · focus_sum
    intro i
    exact (abs_le.mp (shift_hit ha hu hv (z.mem_hits_ival i) U V)).1
  · focus_sum
    intro i
    exact (abs_le.mp (shift_hit ha hu hv (z.mem_hits_ival i) U V)).2

private theorem shift_cost_tiny (m : Scale) (mh : m < z.u)
    (hh : H.Good m) (deep : m.Tiny L.nu⁻¹)
    (cross : z.PoolCross L H) (ha : m.Mod (z.price A))
    (hv : v.hom = z.ver H A) :
    let a := z.home H .canon
    (a.rebate a v.hom ⊤ ⊥) / (z.pool L H).volumeUnit ≤ₐ[z.G.res m.v] (0 : z.G.R) := by
  intro a
  have b : a.Budget z.u a v.hom (2*z.price A*H.nu) := by
    rw [hv]
    exact z.slot_ver_price (by trop only [mh,hh]) z.u.mod_zero z.worn_canon
      (by trop only [mh,ha])
  have r := b.rebate_full v.bijective (by trop only [mh,ha,hh])
  rw [cross.pool_unit]
  have large : m.Tiny (z.pool L H).dim.val⁻¹ := by
    xtrop only [cross.dim_pool_range,deep,hh] unfold [hitVolume]
  xrtrop only [cross.dim_pool_pos,large,r,mh,ha,hh]

section
variable {m : Scale} (mh : m < z.u)
    (hh : H.Good m) (deep : m.Tiny L.nu⁻¹)
    (cross : z.PoolCross L H) (small : m.Tiny (HitSide.lo.error L H))
include mh hh deep cross small

private theorem shift_pool_reg (ha : z.ReadyVer m A)
    (hu : u.hom = z.ver L A) (hv : v.hom = z.ver H A) (U V) :
    let P := z.poolLow L H
    let Q := z.poolHigh L H
    (P (u.image U)).delta (Q (v.image V)) / (z.pool L H).volumeUnit
      =ₐ[z.G.res m.v] (P U).delta (Q V) / (z.pool L H).volumeUnit := by
  have e := div_le_div_of_nonneg_right
    (shift_pool (ha.up mh.le) hu hv U V) (z.pool L H).volumeUnit_pos.le
  dsimp only at e ⊢
  have pos := (z.pool L H).volumeUnit_pos
  conv_lhs at e =>
    rw [← abs_of_pos pos, ← abs_div, sub_div]
  rw [add_div, sub_div, mul_div_assoc] at e
  have u' := cross.low_length_err (u.image U)
  rw [Iso.dim_image] at u'
  have tiny : z.G.res (HitSide.lo.error L H) ≺ₐ[z.G.res m.v] 1 := by rtrop only [small,mh]
  trop -triggers only [tiny,u',cross.low_length_err U,e,
    shift_cost_tiny m mh hh deep cross ha.mod hv]

theorem shift_pool_eq (ha : m.Mod (z.price A))
    (hu : u.hom = z.ver L A) (hv : v.hom = z.ver H A) (U V) :
    let P := z.poolLow L H
    let Q := z.poolHigh L H
    (P (u.image U)).delta (Q (v.image V)) / (z.pool L H).volumeUnit
      =ₐ[z.G.res m.v] (P U).delta (Q V) / (z.pool L H).volumeUnit := by
  obtain ⟨D,N,d,n,_,f⟩ := z.clear_ver ha mh.le
  obtain ⟨b,hb,eb⟩ := f cross.low
  obtain ⟨w,hw,ew⟩ := f cross.high
  rw [← hu] at eb
  rw [← hv] at ew
  have q := shift_pool_reg mh hh deep cross small n (u := b*u) (v := w*v) eb ew U V
  have p := shift_pool_reg mh hh deep cross small d hb hw (u.image U) (v.image V)
  dsimp only at q p ⊢
  rw [Iso.image_mul,Iso.image_mul] at q
  exact p.symm.trans q

theorem shift_pool_nd₁ (ha : m.Mod (z.price A))
    (hu : u.hom = z.ver L A) (hv : v.hom = z.ver H A)
    {X Y} (hx : Flag.Fits X m) (hy : Flag.Fits Y m) :
    let P := z.poolLow L H
    let Q := z.poolHigh L H
    (P.map (u.move X)).nd₁ (Q.map (v.move Y)) =ₐ[z.G.res m.v]
      (P.map X).nd₁ (Q.map Y) := by
  intro P Q
  rw [Flag.nd₁_eq, Flag.nd₁_eq]
  layer t
  by_cases ht : m.Mod t
  · exact .inr ⟨shift_pool_eq mh hh deep cross small ha hu hv (X.cut t) (Y.cut t),
      by rtrop only [mh,ht]⟩
  · have hx' : (u.move X).Fits m := hx.map _
    have hy' : (v.move Y).Fits m := hy.map _
    left
    rw [(hx'.map P).far ht, (hx.map P).far ht, (hy'.map Q).far ht, (hy.map Q).far ht]

end

end OAI.NumberTheory.RankCircuits.Square.Station
