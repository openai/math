module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Proximity

/-!
Echo and proximity.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

lemma echoLaw : S.EchoLaw where
  echo {a t m} r {A} _ _ b hb j := by
    obtain ⟨x,hx⟩ := hb
    let c := j • b
    rw [R.mem_keystone]
    have eq (i : R.I) :
        (b.slip t m).1 i = (c.slip t m).1 i ↔ j i ∈ J.congruence R.p R.k R.n R.σ t := by
      change uBranch.shed t m (b.mark i).ticket = uBranch.shed t m (c.mark i).ticket ↔ _
      apply uBranch.shed_eq_iff (r i)
      · change (marked.piece ..).mem (b.pole.1 i)
        rw [← hx]
        exact (x.1 i).2
      · rw [Mark.atlas_ticket,Mark.atlas_ticket]
        rfl
      · rw [Mark.marker_ticket, Mark.marker_ticket, ← R.rat_ratConst]
        exact map_mul _ _ _
    exact ⟨fun h i => (eq i).mp (congrArg (·.1 i) h),
      fun h => Prod.ext (funext fun i => (eq i).mpr (h i)) rfl⟩

end Shape

open Shape
namespace Badge
variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]
variable {a : ℕ} {b c : Badge S A} {t m q : ℕ∞}

lemma nearby_ratio (hb : S.PoleBound b.pole a) (hs : b.slip t m = c.slip t m)
    (e : q + a + a ≤ t) :
    b.ratio c q = (R.taxi _).id.app (R.standard.app ()) := by
  funext i
  have zip := uBranch.proximity (d := (b.mark i).ticket) (d' := (c.mark i).ticket) (t:=t) (l:=m)
    (hb i) (congrArg (·.1 i) hs) e
  rw [Mark.marker_ticket, Mark.marker_ticket, Mark.atlas_ticket, fileSlot_base] at zip
  have d := zip.mul (.refl _ _ (ghostGauge.rat (c.g i))⁻¹)
  rw [inv_mul_cancel] at d
  exact Eq.trans d (isoJet.ofGauge_one _)

end Badge

open Filter
namespace Eon

variable {R : Roster}

structure Snug (q : Eon) (S : Shape R) (a l : ℕ) : Prop where
  valid : q.Valid S a
  fold : S.Fits (l+1) q.l
  pressure : S.throttle (l+1) + a + a ≤ q.t

lemma high_snug (S : Shape R) (a l : ℕ) : ∀ᶠ q in high, q.Snug S a l := by
  filter_upwards [high_valid S a, high_large (l+1+S.buffer+a+a)] with q h g
  refine ⟨h,⟨by positivity,?_⟩,?_⟩
  · unfold Shape.throttle
    exact_mod_cast show _ ≤ q.l by omega
  · unfold Shape.throttle
    exact_mod_cast g.1

namespace Snug
variable {S : Shape R} [S.Tidy] {q : Eon} {a l : ℕ}
variable {A : R.Alg} [PerfectRing A R.p]

lemma close (h : q.Snug S a l) {b c : Badge S A}
    (hb : S.PoleBound b.pole a) (hs : b.slip q.t q.m = c.slip q.t q.m)
    (hl : b.low q.l = c.low q.l) :
    ∃ y hy, c = b.act y hy ∧ Actor.lower (m:=l) le_top y = 1 := by
  have e : b.pole = c.pole := by rw [← b.result_slip, hs, c.result_slip]
  refine ⟨_,_,(Badge.act_coupler e).symm,?_⟩
  have := Badge.low_coupler e h.fold hl (Badge.nearby_ratio hb hs h.pressure)
  rw [← Actor.lower_lower _ le_top (le_self_add (b := 1)), this, map_one]

lemma align (h : q.Snug S a l)
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    {b : Badge S (CommAlgCat.of R.k K)} (hb : S.PoleBound b.pole a)
    (x : S.atlas ⊤ (CommAlgCat.of R.k K)) (ex : (S.forget le_top).app x = b.low q.l) :
    ∃ y, ∃ h : Actor.Fits y 0, h.act b.data = x ∧ Actor.lower (m:=l) le_top y = 1 := by
  obtain ⟨c,hc,e⟩ := S.ridgePoint h.valid.safe (S.withinCores_incl a) h.valid.fits
    (b.stamper q.t h.valid.fits hb.lift hb.coreIncl_lift.symm) x ex
  obtain ⟨y,hy,rfl,h'⟩ := h.close (c:=c) hb hc.slip.symm hc.low.symm
  exact ⟨y,hy,e,h'⟩

end Eon.Snug

namespace Badge
variable {R : Roster} {S : Shape R} [S.Tidy] [R.Valid] {A : R.Alg} [PerfectRing A R.p]

lemma deep_act [Nontrivial A] (b : Badge S A) (l : ℕ) :
    ∃ U : Set R.JAll, IsOpen U ∧ 1 ∈ U ∧ ∀ j ∈ U,
      ∃ a h, j • b = b.act a h ∧ Actor.lower (m := l) le_top a = 1 := by
  obtain ⟨a,hb⟩ := S.exists_poleBound b.pole
  obtain ⟨q,h⟩ := (Eon.high_snug S a l).exists
  refine ⟨_, (R.isCO_keystone q.t).isOpen, (R.keystone q.t).one_mem, fun j hj => h.close hb ?_ rfl⟩
  have := S.echoLaw
  exact (EchoLaw.echo h.valid.safe b ⟨_,hb.coreIncl_lift⟩ j).mpr hj

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
