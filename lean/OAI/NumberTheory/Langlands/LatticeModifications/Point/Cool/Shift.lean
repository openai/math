module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.CoolPulse
public import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera.Camtensor
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPaint
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Kite
import OAI.NumberTheory.Langlands.LatticeModifications.Sigma

/-! # An active camera in the pressure book -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
open Filter Rates _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {o : Beacon B I} {l : S.Scope o.p}
  {U : UFrame I} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}

variable (r A)

/-- A take with a camera. -/
structure Shift where
  take : Take
  reserve : Reserve
  split : take.Splits A ⊤ reserve
  m : I → Micro
  uniform i : take.Uniform (r.lens i) (m i)
  cam i : Camera ((o.out i).rep.wire ((take.stock r.x (m i)).lab B.rates S.chassis))

abbrev page := r.capsule (fun i => (o.out i).vox) B.gears ⊤ A

variable {r A}

namespace Shift

open CategoryTheory.Langlands

variable (g : Shift r A)

abbrev stock i := g.take.stock r.x (g.m i)

abbrev solder i :=
  (o.out i).rep.solder (g.split.gate B.rates S.chassis r.x (g.uniform i))

abbrev add i : Camera ((page r A).bundle i) := (g.cam i).addOn (g.solder i)

abbrev piece (i) (x : r.poses A i) :=
  (g.stock i).coupon (o.out i).vox (g.split.tracks r i (g.m i) x)

abbrev image (i) (h : ℝ) (x : r.poses A i) :=
  (g.cam i).push h (genRed h (g.piece i x))

abbrev lens (v : Viewport U) (i : I) := ((win (v.W i)).map (g.add i).mask)

abbrev optic [Serre.Available.{0}] (v : Viewport U) :=
  ((page r A).sound v).printPic (g.lens v)

lemma merge (i) (x) :
    ((gen (o.out i).C).map (g.solder i).hom).push
      ((g.piece i x).tensor (r.cut (o.out i).vox g.reserve A i x)) =
      (page r A).cut i x :=
  g.split.solder (R := B.rates) ⟨_,_,(o.out i).choir,(o.out i).rep,(o.out i).vocal⟩
    _ i (g.uniform i) x

omit [VelocityKit] in
lemma settle (big : Tendsto g.m U.f (comap Micro.M atTop)) :
    Tendsto (fun i => (g.stock i).target / (g.stock i).bill) U.f (𝓝 1) := by
  have hi : Tendsto (fun i => (g.m i).M) U.f atTop := tendsto_comap.comp big
  have lo : Tendsto (fun i => 1 - (g.m i).M⁻¹) U.f (𝓝 1) := by
    simpa using (hi.inv_tendsto_atTop).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_
    (.of_forall fun i => (div_le_one (g.stock i).bill_pos).mpr (g.stock i).target_le_bill)

  filter_upwards [big.eventually g.take.few,big.eventually Stock.target_close] with i few e
  exact (le_div_iff₀ (g.stock i).bill_pos).mpr (e _ (few r.x))

lemma spend [Serre.Available.{0}]
    (hv : r.Valid U A)
    {hc : (page r A).Valid U} {v : Viewport U} {d c field x}
    (pay : (page r A).Supplied hc v field (c*d) x)
    {gain : I → ℝ} (rich : Tendsto (fun i => gain i / (g.stock i).bill) U.f (𝓝 1))
    {z : A.slots} {J : Type} [Fintype J] {s : Bool} {w : S.clock.Osc → ℝ}
    {a b ε bd} {loss area : J → ℝ}
    (deliver : ∀ᶠ i in U.f, ∃ P : J → SeedPatch ((r.v i).quake z) s,
      (∀ j, (P j).area = area j) ∧
      (∀ j (x : r.poses A i), x.Inside r.x (r.micro i) A →
        x.pair z ∈ (P j).room (v.width i*d) w → ⟨i,x⟩ ∈ field) ∧
      r.Painted (o.out i).vox B.gears g.reserve z P w (v.width i*d)
        a b c ε bd loss (g.image i (v.width i*d*c)) (gain i)) :
    (1-ε)*((c-b)*d)*(∑ j, area j*(simplexVol w a-simplexVol w (loss j))) *
        r.s0.sigma A ≤ clip (g.optic v x) ⊥ ((c-b)*d) := by
  have lim := rich.mul hv.s.sigma
  rw [one_mul] at lim
  refine Capsule.Pulse.le ?_ lim hv.s.sigma pay
  refine ⟨bd,?_⟩
  filter_upwards [deliver, v.wide (c*d)] with i h le
  obtain ⟨P,ar,push,l,sub,card,value⟩ := h
  have m : (page r A).mass i = (g.stock i).bill * r.quota g.reserve A i :=
    (r.quota_eq ..).symm.trans (g.split.quota _ _ (g.uniform i))
  have u : (page r A).unit i =
      (g.stock i).bill * g.reserve.unit A B.gears (r.s i) r.x (r.micro i) :=
    g.split.unit _ _ _ (g.uniform i)
  refine ⟨l,fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨hx,j,hj⟩ := sub x hx
    exact push j x hx hj
  · rw [m,u,mul_assoc _ _ ((r.s i).sigma A),mul_left_comm bd,mul_left_comm (l.card:ℝ)]
    exact mul_le_mul_of_nonneg_left card (g.stock i).bill_pos.le
  dsimp only
  have e : v.width i * (c*d) = v.width i*d*c := by ring
  rw [e] at le
  unfold Capsule.item
  rw [e,show v.width i * ((c-b)*d) = v.width i*d*c - v.width i*d*b by ring]
  refine le_trans ?_ ((stripe (g.cam i) (g.solder i) l _ _ _ (g.merge i) le).symm.le)

  refine le_trans (le_of_eq ?_) value
  simp only [ar, u]
  have := (g.stock i).bill_pos.ne'
  field_simp
end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
