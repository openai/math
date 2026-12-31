module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Lights.Illume
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Panes.Letter
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

/-!
# Marginal earnings on hoppers

Send the witnesses for the pricing Glow into one hopper.
Its depth is at least a fixed positive multiple of the pricing
horizon, so the slope comparison for total earnings transfers
to a domain whose depth still scales linearly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Campaign Wall Filter _root_.Topology

private lemma rangeCash {α : ℝ} (hα : 0 < α) {p : ℝ → Prop}
    (g : ∀ᶠ c in 𝓝[>] 0, p c) :
    ∃ a > 0, ∀ᶠ H in 𝓝[>] (0 : ℝ),
      ∃ c, Till.Cash c ∧ α*c ≤ H ∧ a*H ≤ c ∧ p c := by
  obtain ⟨r,rp,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp g
  obtain ⟨a,ap,lt⟩ := exists_between (inv_pos.mpr hα)
  refine ⟨a,ap,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsGT_zero_mul_left (inv_pos.mpr hα) (Ioc_mem_nhdsGT rp)]
    with H (hp : 0 < H) hh
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right lt hp)
  exact ⟨_,⟨q,rfl⟩,(le_inv_mul_iff₀ hα).mp hi.le,lo.le,
    all ⟨(mul_pos ap hp).trans lo,hi.trans_le hh.2⟩⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  [HaveLocale] [ShellAPI] [HaveTrajectory]

namespace Hall.Beam
variable {P : Reserve} (b : h.Beam P) (top : h.Top P)
    (ho : (h.y h.j).Ordinary)
include b top ho

lemma hop {v} (hv : v < h.wage P) (pos : 0 ≤ v) :
    ∃ n, ∃ d > 0, ∀ᶠ H in 𝓝[>] (0 : ℝ),
      Glow (h.tone P) (h.r.hopper u.U h.A n (d*H)) H v := by
  obtain ⟨m,clear,_,hα,θ,hθ,get⟩ := b v hv pos 1 zero_lt_one
  obtain ⟨n,sent⟩ := clear.sent ho
  obtain ⟨a,ap,both⟩ := rangeCash hα (get.and (eventually_nhdsGT_zero_mul_left hθ sent))
  let d := m.τ * (θ*a)
  have hp : 0 < d := mul_pos clear.pos (mul_pos hθ ap)
  refine ⟨n,d,hp,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,both] with H hH cash
  obtain ⟨c,cc,short,low,glow,s⟩ := cash
  refine glow cc H hH.2 short (.inr (fun _ => ho)) _ (fun t ht hits => s.bears ?_ t ht hits)
  let D := h.r.hopper u.U h.A n (d*H)
  have rich : (h.tone P).Rich D :=
    top.rich.subset (Station.hopper_subset_home (mul_pos hp hH.1))
  have o : IsOpen D := (Station.isClopen_hopper ..).isOpen
  refine (rich.forms (Soft.const o H)).covers.subdomain (Station.hopper_mono le_rfl ?_)
  rw [show d*H = m.τ * (θ*(a*H)) by simp [d,mul_assoc]]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low hθ.le) clear.pos.le

lemma total {x} (hx : x < h.wage P) :
    ∃ n, ∃ d > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * x ≤ rk ((h.tone P).env (h.r.hopper u.U h.A n (d*t)) fun _ => t) := by
  rcases le_or_gt x 0 with neg|pos
  · refine ⟨0,1,zero_lt_one,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le neg).trans
      (Snapshot.rk_bot.ge.trans (rk_mono bot_le))
  obtain ⟨v,xv,hv⟩ := exists_between hx
  have vp := pos.trans xv
  obtain ⟨n,d,dp,get⟩ := b.hop top ho hv vp.le
  let e := (v-x)/v
  have ep : 0 < e := div_pos (sub_pos.mpr xv) vp
  have elt : e < 1 := (div_lt_one vp).mpr (sub_lt_self v pos)
  refine ⟨n,d*e,mul_pos dp ep,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsGT_zero_mul_left ep get]
    with t (ht : 0 < t) g
  have eq : t*x = (t-e*t)*v := by
    rw [sub_mul, mul_comm e t, mul_assoc t e, show e*v = v-x from div_mul_cancel₀ _ vp.ne']
    ring
  rw [eq,mul_assoc d]
  exact g.high Snapshot.rk_bot
    (top.rich.subset (Station.hopper_subset_home (mul_pos dp (mul_pos ep ht))))
    (Station.isClopen_hopper ..).isOpen (mul_lt_of_lt_one_left ht elt)

end Hall.Beam

lemma Lights.hopper [BT.AptAPI.{0}] [WarrantLaw.{0,0}]
    (light : Lights f l) (rig : f.Rigorous) : f.Hopper l := by
  intro I U _ y r C _ _ _ _ _ _ _ _ _ D v P A has one valid ord live width
  choose V mem vox using fun i => rig.member (has i)
  obtain rfl : (fun i => (V i).vox) = D := funext vox
  obtain ⟨j,hj⟩ := one
  let u : Fixture f := {I,U,C,V,member := mem,v,width}
  let h : Hall u l :=
    ⟨y,j,r,A,hj,valid,valid.capsule_valid (fun i => (mem i).toValid.rankLaw) _⟩
  have ho : (h.y h.j).Ordinary := ord _ h.mem
  have ash : h.HotAsh := fun Q flash =>
    light.shelfSingle rig r u.vox has ⟨_,hj⟩ valid (fun _ hz => .inl (ord _ hz))
      flash.live width (h.cap Q)
  obtain ⟨top,b⟩ := light.beam h (.inl ho) P live
  exact fun _ _ hx => (b (.inr ash)).total top ho hx

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
