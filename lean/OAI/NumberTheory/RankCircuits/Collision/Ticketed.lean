/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Trips
public import OAI.NumberTheory.RankCircuits.Collision.Sway

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)


variable (C : Chart R.dial) (d : Recipe) (j : d.Run) (χ : Color)

def ringLow {a} (h : C.Hit a) :=
  z.main.loCut (R.hit_pair C h) (R.living C.q) (C.low_sub h).le

def ringHigh {a} (h : C.Hit a) :=
  z.main.hiCut (R.hit_pair C h) (R.living C.r) (C.high_sub h).le

def point {a} (h : C.Hit a) : z.main.G.R :=
  Board.polar (z.main.G.res (ε * std (C.q.D d))) (z.main.G.res (ε * std (C.r.D d)))
    ((R.ringLow C h).map (F.lamp _ y₀)).unitPt
    ((R.ringHigh C h).map (F.lamp _ y₀)).unitPt
    ((R.ringLow C h).map (F.ideal d C.q j ε χ)).unitPt
    ((R.ringHigh C h).map (F.ideal d C.r j ε χ)).unitPt / z.main.G.res ε ^ 2

def cents (a : R.dial.Arc) : z.main.G.R :=
  z.main.G.ofReal C.q.α / z.main.G.res ε * (z.main.G.ofReal C.r.α / z.main.G.res ε) *
    (z.main.Lens (C.lowSlot ε a) (C.highSlot ε a) C.prime).dim /
    z.main.G.res C.mesh.ℓ

@[legal] theorem legal_point :
    Legal (fun a (h : C.Hit a) => R.point C d j χ h) := by
  unfold point ringLow ringHigh; legal

@[legal] theorem legal_cents : Legal (R.cents C) := by unfold cents; legal


lemma point_nn {a} (h : C.Hit a) : 0 ≤ R.point C d j χ h :=
  div_nonneg (le_max_left ..) (sq_nonneg _)

lemma cents_nn (a) : 0 ≤ R.cents C a := by
  have e : 0 < z.main.G.res ε := by rtrop [R.tangent]
  have w : 0 < z.main.G.res C.mesh.ℓ := by rtrop [R.arc,R.arc_width C]
  have q := C.q.α_pos
  have r := C.r.α_pos
  shadow_part z.main.G.R at q
  shadow_part z.main.G.R at r
  unfold cents
  trop [(z.main.Lens (C.lowSlot ε a) (C.highSlot ε a) C.prime).dim_nonneg]

def postFee (x : C.Post) := R.cents C (ival x) * R.point C d j χ (C.posted x)

@[legal] theorem legal_postFee : Legal (R.postFee C d j χ) := by unfold postFee; legal

variable (hp : C.p.1 ∈ airspace z)

/-- Eligibility at chart, scalar reward floor. -/
def Ticketed : Prop :=
  ∀ (a : R.dial.Arc) (n : ℤ) (h : C.Hit a),
    C.rise a = std n → HasSt (C.lo a) (C.x n a) → HasSt (C.hi a) (C.y n a) →
      ∃ W : _root_.OAI.NumberTheory.RankCircuits.Prism.lane → z.main.G.R, Legal W ∧
        (∀ i, z.main.G.ofReal (C.floor d χ ((R.fleet.rib _ hp).wind a) a n (sign d i) (jit i))
          ≤ₐ[2] W i) ∧
        rexpect (HDist.unif _) W ≤ₐ[2] R.point C d j χ h



lemma Ticketed.harvest [z.main.G.Small R.dial.Arc] (tk : R.Ticketed C d j χ hp) :
    z.main.G.ofReal (C.q.reward C.r d R.tracks χ C.p / d.N^2) ≤ₐ[2]
      Scale.sum fun x => z.main.G.res C.mesh.ℓ * R.postFee C d j χ x := by
  refine C.harvest_posts d χ R.fleet hp (R.postFee C d j χ) (by legal)
    (fun x => .of_le (mul_nonneg (R.cents_nn C (ival x)) (R.point_nn C d j χ (C.posted x)))) ?_
  intro x n hr hx hy
  obtain ⟨W,lw,paid,bill⟩ := tk _ _ (C.posted x) hr hx hy
  have s : C.Funded d χ R.fleet hp (sway d z.main.G) (ival x) n W := by
    refine ⟨lw,?_⟩
    intro i v u _ _ hv hu
    have a := sway_sign d z.main.G i
    rw [hv] at a
    rw [(HasSt.ofReal _ _).unique a, hu.unique (sway_jit _ _ _)]
    exact paid _
  have c : HasSt (R.cents C (ival x)) (C.rate (ival x) n) :=
    R.fee_rate C (C.posted x) n hy

  apply (s.yield C _ _ _ _ _ c).trans
  change _ * rexpect (HDist.unif _) W ≤ₐ[2] R.cents C (ival x) * R.point C d j χ (C.posted x)
  trop +ring only [bill,c,R.cents_nn C (ival x),
    R.cents C (ival x) * (rexpect (HDist.unif _) W - R.point C d j χ (C.posted x))]


end Compass
end OAI.NumberTheory.RankCircuits.Collision
