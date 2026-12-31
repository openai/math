module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Atlas.Story
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.StencilHead
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadStencil
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse

/-!
# Stories from the detector

Given unary tolls f, g and an aperture, apply the detector to the coupon
at g, shifted by f. Adjoin a prefix at g to control displacements at g
and f+g simultaneously; indeed after including the two tolls, shifting
commutes with the change of endpoint. This gives a stencil playing at
both endpoints. Uniform over words since all applications depend only
on the era economy.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter Worth Custodian PIT
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
  {r : PIT.Station I}


variable {A : Atlas r h} {e : Eagle s Ω} {z : Booklet h A.b s.Pair}

namespace Atlas

namespace Reads
variable {U x} (k : A.Reads U x) {a : Fee s.Pair} {f : ℕ → Fee s.Pair}
include k

lemma entails (g : Worth.Detects r A.D z a f) :
    EntailsFee r.U (z.cost A.D.epoch U) a f := by
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [g.entails n, k.page] with i hi p
  exact (hi _ p).symm

lemma samples (g : Worth.Detects r A.D z a f) :
    SamplesFee r.U (z.cost A.D.epoch U) f a := by
  intro ε he
  obtain ⟨s,hs⟩ := g.samples (‖x‖+1) he
  refine ⟨s, ?_⟩
  filter_upwards [hs, k.page,
    k.width.norm.eventually_le_const (lt_add_one _)] with i hi p b
  exact hi _ p b

end Reads

private lemma duplex {safe : Fee s.q.Pair → Prop} {a b c : Fee s.Pair}
    {f g : Fee s.q.Pair} (hf : SmallFee f) (hg : SmallFee g) (hc : SmallFee c)
    {t : Stencil s.q.Pair} (adm : t.Admissible safe)
    (L : Worth.Detects r A.D z c (t.need 0))
    (R : Worth.Detects r A.D z (c + f ∘ Prod.fst) (t.need f))
    (l : A.Match z a (g ∘ Prod.fst ⊔ c))
    (u : A.Match z b ((f+g) ∘ Prod.fst ⊔ (c + f ∘ Prod.fst))) :
    A.Play z safe f a b := by
  refine ⟨t.prefixFee g, Stencil.admissible_prefix adm (.of_smallFee hg), ?_⟩
  intro X U w x j
  have k := Cord.Thrifty.of_pos j.desk j.pos
  have d := hc.add (hf.comp (Prod.fst (β := s.q.Pair)))
  exact ⟨prefix_backs k g (j.backs adm hc (j.toReads.entails L))
    (j.match_sup l (hg.comp _) hc).1,
    prefix_detects k g (j.detects adm hf d (j.toReads.samples R))
    (j.match_sup u ((hf.add hg).comp _) d).2⟩

end Atlas

open Pillar

lemma small_valid {P : Province l} (k : P.Honest) {f : P.O.Fee}
    (hf : P.O.Valid f) : SmallFee f := by
  obtain ⟨c,_,hc⟩ := k.sound.bounded hf.mem
  exact ⟨hf.nonneg k.no_credit,max 0 c, le_max_left .., fun x => le_max_of_le_right (hc x)⟩

lemma small_salty {allows : Province l → Prop}
    (k : ∀ P, allows P → P.Honest) {P : Province l} {f : Fee s.q.Pair}
    (hf : Salty s P allows f) : SmallFee f := by
  obtain ⟨P',a,_,g,hg,rfl⟩ := hf
  exact (small_valid (k _ a) hg).comp _

lemma small_link (c : Mask S) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    SmallFee (link s c u t) := by
  have k := mul_nonneg hu ht
  refine ⟨fun _ => ?_,_,k,fun _ => ?_⟩ <;>
    unfold link <;> split
  exacts [k,le_rfl,le_rfl,k]

namespace StoryTools

variable (he : e.Valid)
include he

lemma via_valid (side : Bool) {f : e.P.O.Fee} (hf : e.P.O.Valid f) :
    e.O.Valid (e.via side f) :=
  (he.usable.road side 0 0 fun _ _ => ⟨le_rfl,le_rfl⟩).valid hf

lemma sound : e.O.Sound := he.usable.sound

lemma small_toll (side : Bool) {f : e.P.O.Fee} (hf : e.P.O.Valid f) :
    SmallFee (e.toll side f) :=
  (small_valid he.province hf).comp _

lemma small_endpt (side : Bool) {f : e.P.O.Fee} (hf : e.P.O.Valid f)
    (c : Mask S) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    SmallFee (endpt e side f c u t) :=
  (small_toll he side hf).add (small_link _ hu ht)

lemma small_coupon {j : ℝ} (hj : 0 < j) {f : e.O.Fee} (hf : e.O.Valid f) :
    ∀ᶠ nj in atTop ×ˢ 𝓝 j, ∀ c : Mask S,
      SmallFee (e.coupon nj.1 c nj.2 f) := by
  filter_upwards [tendsto_snd.eventually_const_le hj, he.coupon_nonneg hj hf.mem]
    with nj p k c
  obtain ⟨b,hb,x⟩ := he.coupon_bounded p hf.mem nj.1
  exact ⟨k c,b,hb,x c⟩

variable (hc : Cone r A.D e z)
include hc

lemma nest {g : e.P.O.Fee} (hg : e.P.O.Valid g)
    (c : Mask S) {u t T : ℝ} (hu : 0 < u) (ht : 0 < t) (htT : t ≤ T) :
    let a := endpt e false g c u
    A.Match z (a T) (a T ⊔ a t) :=
  let s := small_endpt he false hg c hu.le (ht.le.trans htT)
  ⟨s,s.sup (small_endpt he false hg c hu.le ht.le),
    hc.nest false g hg c hu.le ht.le htT⟩

lemma displacement {g : e.P.O.Fee} (hg : e.P.O.Valid g)
    {j : ℝ} (hj : 0 < j) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ nj in atTop ×ˢ 𝓝 j, ∀ c : Mask S,
      let t := e.depth nj.1
      A.Match z
        (endpt e false g c ((yaw nj.1 : ℝ)*nj.2 + b/t) t)
        (e.toll false g ⊔ e.coupon nj.1 c nj.2 (addC (e.via false g) b)) := by
  have v : e.O.Valid (addC (e.via false g) b) :=
    (via_valid he false hg).shift (sound he) hb
  filter_upwards [hc.displacement false g hg b hj,
    small_coupon he hj v, tendsto_snd.eventually_const_le hj] with nj h s p c
  have t := (he.air.depth_pos nj.1).le
  have y : (0 : ℝ) ≤ (yaw nj.1 : ℝ) := by exact_mod_cast yaw_nonneg nj.1
  exact ⟨small_endpt he false hg c (add_nonneg (mul_nonneg y p) (div_nonneg hb t)) t,
    (small_toll he false hg).sup (s c),h c⟩

lemma displacement_flat {g : e.P.O.Fee} (hg : e.P.O.Valid g)
    {j : ℝ} (hj : 0 < j) :
    ∀ᶠ nj in atTop ×ˢ 𝓝 j, ∀ c : Mask S,
      A.Match z
        (endpt e false g c ((yaw nj.1 : ℝ)*nj.2) (e.depth nj.1))
        (e.toll false g ⊔ e.coupon nj.1 c nj.2 (e.via false g)) := by
  have q : addC (e.via false g) 0 = e.via false g := funext fun _ => add_zero _
  simpa only [zero_div, add_zero, q] using displacement he hc hg hj le_rfl

omit he hc in
lemma endpt_zero (e : Eagle s Ω) (side : Bool) (c : Mask S) :
    endpt e side 0 c = link s (Ω ⊓ c) := by
  funext u t; exact zero_add _

lemma displacement_zero {j : ℝ} (hj : 0 < j) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ nj in atTop ×ˢ 𝓝 j, ∀ c : Mask S,
      A.Match z
        (link s (Ω ⊓ c) ((yaw nj.1 : ℝ)*nj.2 + b/e.depth nj.1) (e.depth nj.1))
        (e.coupon nj.1 c nj.2 (fun _ => b)) := by
  have hg : e.P.O.Valid 0 := .zero
  have v : e.O.Valid (addC (e.via false 0) b) :=
    (via_valid he false hg).shift (sound he) hb
  have r : addC (e.via false 0) b = (fun _ => b) := funext fun _ => zero_add _
  filter_upwards [displacement he hc hg hj hb, small_coupon he hj v] with nj h s c
  have k := h c
  dsimp only at k
  rw [sup_eq_right.mpr (show e.toll false 0 ≤ _ from (s c).nonneg), r, endpt_zero] at k
  exact k

lemma displacement_both {f g : e.P.O.Fee} (hf : e.P.O.Valid f) (hg : e.P.O.Valid g)
    {j : ℝ} (hj : 0 < j) :
    ∀ᶠ nj in atTop ×ˢ 𝓝 j, ∀ c : Mask S,
      A.Match z
        (endpt e false (f+g) c ((yaw nj.1 : ℝ)*nj.2) (e.depth nj.1))
        (e.toll false (f+g) ⊔ (e.coupon nj.1 c nj.2 (e.via false g) + e.toll false f)) := by
  filter_upwards [displacement_flat he hc (hf.add hg) hj,
    he.coupon_via hj (via_valid he false hg).mem hf false] with nj h k c
  have le : e.toll false f ≤ e.toll false (f+g) :=
    le_add_of_nonneg_right (small_toll he false hg).nonneg
  have eq : e.via false g + e.via false f = e.via false (f+g) :=
    add_comm _ _
  rw [← k, eq, sup_comm _ (e.toll false f), ← sup_assoc, sup_eq_left.mpr le]
  exact h c

variable {allows : Province l → Prop} {safe : Fee s.q.Pair → Prop}
variable (kd : Detector r A.D e z allows)
  (hon : ∀ P, allows P → P.Honest)
  (ss : ∀ f, Salty s e.P allows f → safe f)
include kd hon ss

lemma play {f g : e.P.O.Fee} (hf : e.P.O.Valid f) (hg : e.P.O.Valid g)
    {j : ℝ} (hj : 0 < j) :
    ∀ᶠ nj in atTop ×ˢ 𝓝 j, ∀ c : Mask S,
      A.Play z safe (f ∘ e.P.site s.q)
        (endpt e false g c ((yaw nj.1 : ℝ)*nj.2) (e.depth nj.1))
        (endpt e false (f+g) c ((yaw nj.1 : ℝ)*nj.2) (e.depth nj.1)) := by
  have v := via_valid he false hg
  filter_upwards [kd hj _ v false f hf, small_coupon he hj v,
    displacement_flat he hc hg hj, displacement_both he hc hf hg hj]
    with nj d cL l u c
  obtain ⟨τ,k,L,R⟩ := d c
  have adm : (Stencil.decode τ).Admissible safe :=
    ⟨fun n => .of_smallFee (small_salty hon (k n).1),
     fun n => .of_smallFee (small_salty hon (k n).2.1),
     fun n => Or.inr (ss _ (k n).2.1),
     fun n => (k n).2.2⟩
  refine Atlas.duplex
    ((small_valid he.province hf).comp (e.P.site s.q))
    ((small_valid he.province hg).comp (e.P.site s.q))
    (cL c) adm ?_ ?_ (l c) (u c)
  · rw [Stencil.need_decode_zero]; exact L
  · rw [Stencil.need_decode]; exact R

theorem story : A.Story e z safe where
  nest _ := nest he hc
  displace hj _ hb :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually (displacement_zero he hc hj hb)
  pilot hj := by
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually
      (play he hc kd hon ss .zero .zero hj)] with n hn c
    simpa only [add_zero, endpt_zero] using! hn c
  deep {u} hu f g hf hg := by
    have lim : Tendsto (fun n => u / (yaw n : ℝ)) atTop (𝓝 u) := by
      simpa only [div_one] using! (tendsto_const_nhds (x := u)).div yaw_tendsto one_ne_zero
    filter_upwards [(tendsto_id.prodMk lim).eventually (play he hc kd hon ss hf hg hu),
      yaw_tendsto.eventually_ne one_ne_zero]
      with n hn h c
    simpa only [id_eq, mul_div_cancel₀ _ h] using hn c

end StoryTools

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
