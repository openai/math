module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.Rung.Rope
import OAI.NumberTheory.Langlands.Profile.ProfileSubgroup
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.PageArc
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Atlas
variable {A : T.Atlas} [A.Valid]
    {w u : NNReal} {f : Profile T.K} {i : J}
open Ledger WireSys


variable {H : Subgroup T.K}

structure Rope (T : Tower B) (y : J) (H : Subgroup T.K) where
  rung : ℕ → Rung T y H
  smooth {X : _} (x : (T.prod J).pred X) :
    Tendsto (fun n => (rung n).smooth x) atTop (𝓝 x)
  shape {U} (hU : U ∈ 𝓝 (1 : T.Z)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, (∀ z, (rung n).f z ≤ c) ∧
      ∀ z, (rung n).f z ≠ 0 → ∃ v ∈ U, ∃ h ∈ H, z = v * (1,h)

theorem rope (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (y : J) (H : Subgroup T.K) : Nonempty (Rope T y H) := by
  obtain ⟨f,pos,inv,shape⟩ := Profile.subgroup_tubes H
  choose p mean mono lower act using T.smooth_exists y
  let l (n : ℕ) : Rung T y H := {
    q := ⟨2,Nat.prime_two⟩
    f := f n
    u := ⟨(f n).mass + n,add_nonneg (pos n).le (by positivity)⟩
    k := -n
    pos := pos n
    hu := le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ))
    hk := (add_neg_cancel_right ..).ge
    invariant := inv n
    smooth {X} := p X n
    lower {X} := lower X n
    mono {X} := mono X n
    passive hv x := (act _ n x _ (by rw [hv];simp)).symm
  }
  exact ⟨⟨l,fun x => mean _ x,fun hU _ hc => shape _ hU _ hc⟩⟩

variable (A)

private theorem capsule (l : Rung T y H) (x : (T.prod J).pred X) :
    (A.vertical y).capsule l.width 0 l.f x = (T.prod J).ten.cyl (l.Q A) x := by
  have d0 : (A.vertical y).den l.width l.f X = ⊥ := by
    change (T.prod J).ten.lcyl X ((A.page y y l.f).K l.width) = ⊥
    rw [l.K0,TensorPP.lcyl_bot]
  have h := (A.vertical_valid y).ready l.fit
  rw [Arc.capsule,d0,sup_bot_eq,h.den_zero,inf_top_eq]
  rfl

theorem Rope.approx (r : Rope T y H) (x : (T.prod J).pred X)
    (hx : ∀ h ∈ H, T.actAt y (1,h) x = x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist ((T.prod J).ten.cyl ((r.rung n).Q A) x)
        (((r.rung n).merge A x).out) ≤ ε * (T.prod J).mass ((r.rung n).Q A) := by
  obtain ⟨c,hc,k⟩ := (A.vertical_result y).thin x (ε/3) (by positivity)
  have i : Tendsto (fun z => T.actAt y z x) (𝓝 1) (𝓝 x) := by
    have := (T.continuous_actAt y x).tendsto 1
    rwa [T.actAt_one] at this
  filter_upwards [Metric.tendsto_nhds.mp (r.smooth x) (ε/3) (by positivity),
    r.shape (show {z | dist (T.actAt y z x) x < ε/3} ∈ _ from
      Metric.tendsto_nhds.mp i _ (by positivity)) hc] with n near shape
  let l := r.rung n
  have t := k (show 0 ≤ l.f from bot_le) l.fit
    (by rw [tsub_zero]; exact shape.1) x (ε/3) (by
      rw [tsub_zero]; intro z hz
      obtain ⟨v,hv,h,hh,rfl⟩ := shape.2 z hz
      rw [T.actAt_mul]
      refine le_trans (le_of_eq (congrArg (dist _) (hx h hh).symm)) ?_
      rw [(T.actAt y _).dist_app]
      exact (show dist _ x < ε/3 from hv).le)
  rw [show (0 : Profile T.K).toFun = 0 from rfl,
    ((A.vertical_valid y).ready l.fit).gCut_zero,capsule,tsub_zero] at t
  have u := ((A.vertical_book y).holds l.f).dist_le l.fit (l.smooth x) x
  change _ ≤ A.tape.mult * l.f.mass * _ at u
  rw [dist_comm, l.out, l.mass_eq]
  refine (dist_triangle _ _ _).trans ((add_le_add u t).trans ?_)
  rw [← mul_add,mul_comm ε]
  exact mul_le_mul_of_nonneg_left
    (by change dist (l.smooth x) x < _ at near; linarith) (mul_nonneg A.tapeValid.mult_pos.le l.pos.le)

theorem flatDense_of_rungs {P : ∀ {X}, Merge (T.const y) (T.axis y).range X → Prop} (h : ∀ (l : Rung T y ⊥) {X} (x : (T.prod J).pred X),
    P (l.merge A x)) :
    FlatDense (T.const y) (T.axis y).range P := by
  obtain ⟨r⟩ := rope T y ⊥
  refine ⟨atTop.map (fun n => (r.rung n).Q A), inferInstance,
    eventually_map.mpr (Eventually.of_forall fun n => (r.rung n).mass_pos A),
    fun _ x ε he => ?_⟩
  exact eventually_map.mpr ((r.approx A x
    (by rintro _ rfl; change T.actAt y 1 x = x; rw [T.actAt_one]; rfl) he).mono
      fun _ t => ⟨_,h _ x,t⟩)

theorem sound_dense {p : WinRead (T.prod J)}
    (h : SoundBook (A.page y y) p.sp) :
    FlatDense (T.const y) (T.axis y).range (fun m => m.Flat p.sp) :=
  flatDense_of_rungs A (fun l _ x => l.flat A h x)

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
