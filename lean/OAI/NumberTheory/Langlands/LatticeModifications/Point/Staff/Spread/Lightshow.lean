module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Brooch

/-! One torch per plate; watched era receives all channels. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall Supply MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [GenericKit.{0}] [VelocityKit.{0}]
    {B : Backdrop} {hub : Supply.Col} {f : Face} {tune : Tuner}
    {a a' : Antenna S B hub f tune}
    {t : Deck a.s} {R : Record t} {r : Treaty R} {D : Dress}

namespace Spread

open Rates

omit [VelocityKit] in
private lemma fast (hd : a.s.Wears D) : BigMicro a.s.U (a.s.m D) :=
  hd.valid.flight.big D.a (D.keep_sub D.a_keep)

omit [VelocityKit] in
private lemma micro (hd : a.s.Wears D) :
    Tendsto (a.s.m D) a.s.U.f (comap Micro.M atTop) :=
  tendsto_comap_iff.mpr (fast hd)

omit [GenericKit] [VelocityKit] in
private lemma tiny_fee : Tendsto super (comap Micro.M atTop) (𝓝 0) :=
  (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).comp
      tendsto_comap)).inv_tendsto_atTop

structure Parade (q : Spread r) (hd : a.s.Wears D) (N : Capsids S D f)
    (m : Micro) (g : Gallery S f (stock D m)) : Prop where
  few : g.card ≤ Fintype.card r.plate
  all : ∀ h ∈ g, ∃ T : Torch S D m, T.Sealed q.v.s B tune ∧
    h = T.request q.v.s (N T)
  reaches (z : r.plate) :
    ∃ w : q.Bot D m, q.Lease hd z w ∧
      (q.torch w).request q.v.s (N _) ∈ g

def Lamp (q : Spread r) (hd : a.s.Wears D) (N : Capsids S D f)
    (G : Show S f D) :=
  ∀ᶠ m in comap Micro.M atTop, q.Parade hd N m (G m)

variable {q : Spread r}


omit [VelocityKit] in
lemma Valid.lamp (v : q.Valid) (hd : a.s.Wears D) (width : D.W = q.b.W)
    (N : Capsids S D f) : ∃ G, q.Lamp hd N G := by
  classical
  refine ⟨fun m => Classical.epsilon (q.Parade hd N m), ?_⟩
  filter_upwards [v.hire hd width] with m lease
  apply Classical.epsilon_spec
  choose w ok using lease
  let req := fun z => (q.torch (w z)).request q.v.s (N _)
  refine ⟨Finset.univ.image req, Finset.card_image_le.trans (Finset.card_univ).le,
    ?_, fun z => ⟨w z,ok z,Finset.mem_image_of_mem req (Finset.mem_univ _)⟩⟩
  intro _ mem
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨_, v.sealed (ok z) _ _, rfl⟩

namespace Lamp
variable {hd : a.s.Wears D} {N : Capsids S D f} {G : Show S f D}
    (h : q.Lamp hd N G)
include h

lemma guards (hd' : a'.s.Wears D) (shield : a'.Protected q.v.s N) : a'.Guards G := by
  apply a'.guards_of_shields
  filter_upwards [(micro hd').eventually h, shield] with i g rule c on req mem
  obtain ⟨T,s,rfl⟩ := g.all req mem
  exact rule c on T s

lemma good (hd' : a'.s.Wears D)
    (left : a.Protected q.v.s N) (right : a'.Protected q.v.s N)
    {x} (high : x ≤ q.v.s) : Antenna.Good a a' G x := by
  refine ⟨?_,?_,h.guards hd left,h.guards hd' right⟩
  · filter_upwards [h] with m g req mem
    obtain ⟨_,s,rfl⟩ := g.all req mem
    exact ⟨high,s.fits⟩
  · have small := tiny_fee.const_mul (Fintype.card r.plate : ℝ)
    rw [mul_zero] at small
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (.of_forall fun m => mul_nonneg (by positivity) (super_pos _).le) ?_
    filter_upwards [h] with m g
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast g.few) (super_pos _).le

lemma awake [HaveLocale] (v : q.Valid) (law : Rollcall a q.v.s)
    (light : a.Bright hd q.v.s N)
    (P : a.s.Party a.o D) (watch : a.Watches G P) :
    q.Awake P := by
  filter_upwards [v.report a.drift a.still, Ioc_mem_nhdsGT v.u0] with ρ bull small
  intro z
  apply Study.Party.channels (fast hd) (tiny_fee.comp (micro hd)) ρ
  filter_upwards [(micro hd).eventually h, light, watch, bull,
    hd.valid.glints law.wired.lie v.ε] with i g glow watched b gl
  obtain ⟨w,ok,mem⟩ := g.reaches z
  obtain ⟨c,on,witness⟩ := watched
  obtain ⟨e,showing,act⟩ := witness _ mem
  exact v.terms P ok law on (glow _ on _ (v.sealed ok _ _))
    small b gl showing act

end Lamp
end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
