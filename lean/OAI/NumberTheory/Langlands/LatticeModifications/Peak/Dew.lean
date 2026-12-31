module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Transmission
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# Peak displacement towards aperture zero

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

lemma Turret.sluggish {R : Turret} {I : Type} {V : UFrame I} {Q : (R.Year I → ℕ) → Prop}
    (h : Sluggish (R.frame V) Q) :
    ∀ᶠ k in R.slow, Q (k ∘ Prod.fst) := by
  obtain ⟨m,g,h⟩ := h
  filter_upwards [R.long,R.step V (P:=fun n y => n ≤ m y)
    (.of_forall fun n => tendsto_atTop.mp g n)] with k l j
  exact h _ (tendsto_atTop.mpr fun n => (UFrame.eventually_prod _).mpr
    ((tendsto_atTop.mp l n).mono fun _ p => .of_forall fun _ => p)) j

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

/-- Hot target tag sequence tending to zero. -/
structure Dew (v : Arena S B) where
  w : ℕ → Qty
  j : ℕ → ℚ
  small : Tendsto w atTop (𝓝 0)
  zero : Tendsto j atTop (𝓝 0)
  live (k) : v.head.live (w k) (v.m.climb (Sway.const _ (j k)))
  white (k) : v.F.White (w k)
  low : Tendsto (fun k => qr (v.head.label (w k) (v.m.climb (Sway.const _ (j k)))))
    atTop (𝓝 0)

lemma dewy (g : v.m.Good) (h : v.head.Valid v.F) : Nonempty (v.Dew) := by
  obtain ⟨j,_,p,z⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  let u := v.F.extend (fun i => v.m.overhead i + 1)
  have live (k) : v.head.live (j k • u) (v.m.climb (Sway.const _ (j k))) := by
    apply g.live_climb
    · intro i n
      rw [Pi.smul_apply,(show v.F.supports u from v.F.supports_extend _ ) i n, smul_zero]
    · simpa using p k
    · intro i
      rw [Sway.limit_const, Pi.smul_apply, smul_eq_mul]
      exact mul_lt_mul_of_pos_left (by simp [u]) (p k)
  refine ⟨⟨fun k => j k • u, j, by simpa using z.smul_const u, z,
    live, fun k => (h.bright (live k)).1, ?_⟩⟩
  let a := (v.F.pack u,(1:ℚ))
  have e (t : ℚ) : v.head.label (t • u) (v.m.climb (Sway.const _ t)) =
      t • v.m.Q.hor (v.m.nominal a) := by
    rw [v.m.label_climb,map_smul,Sway.limit_const]
    rw [show (t • v.F.pack u,t) = t • a from Prod.ext rfl (mul_one t).symm]
    rw [map_smul,map_smul]
  simp_rw [e,map_smul]
  simpa using z.smul_const (qr (v.m.Q.hor (v.m.nominal a)))

abbrev FareTag (v : Arena S B) := Entry v.Years v.Yaw
abbrev priced (v : Arena S B) (t : v.FareTag) := Approaches v.st.U v.F t.year t.width

namespace Dew
variable (d : v.Dew)

/-- Fee tag for precursor. Lays out a trial stair producing the desired hot displacement on
combination with `t`. Pays for positive order arbitrarily close to testing a blank. -/
def shift : Shifts v.Years v.Yaw := fun t k =>
  stillEntry (d.w k - t.width) (v.m.climb (Sway.const _ (d.j k)) - t.yaw)

def dew {k} (l : v.turret.Long k) : Sway v.U :=
  Sway.of _ (d.j ∘ k) 0
    ((Rat.continuous_coe_real.tendsto _).comp (d.zero.comp l))

/-- Diagonal version. Same annual widths, actual apertures and extra fee, but now precursor
exactly cancels the limiting label. -/
def thaw (t : v.FareTag) {k} (l : v.turret.Long k) : v.FareTag :=
  ⟨-t.width, fun y => d.w (k y.1) - t.width, v.m.climb (d.dew l) - t.yaw⟩

lemma width (t k) : (d.shift t k + t).width = d.w k := sub_add_cancel ..

lemma yaw (t k) : (d.shift t k + t).yaw = v.m.climb (Sway.const _ (d.j k)) := sub_add_cancel ..

lemma hot (t k) : v.head.Live (d.shift t k + t) := by
  rw [Heading.Live,d.width,d.yaw]
  exact d.live k

lemma near (P : v.Envelope L) : NearZero P.edict d.shift where
  live t _ := .of_forall (d.hot t)
  displace t _ := by
    change Tendsto (fun k => qr (v.head.lab (d.shift t k + t))) _ _
    simp_rw [Heading.lab,d.width,d.yaw]
    exact d.low

variable {a : Stair v.machine} {A} {r₀ : Roles v.Years} {t t' : v.FareTag}

lemma cash (r : a.Ready v.st r₀ A) (h : v.F.supports t.width) (k) :
    a.Cash v.st (d.shift t k) :=
  r.cash_still ((d.white k).supports.sub h) _

lemma cash_thaw (r : a.Ready v.st r₀ A) (h : v.F.supports t.width) :
    ∀ᶠ k in v.turret.slow, ∀ l : v.turret.Long k, a.Cash v.st (d.thaw t l) := by
  have g := r.cash_slow (y := fun k => d.w k - t.width) h.neg
    (.of_forall fun k => (d.white k).supports.sub h)
    (.of_forall fun k => by simpa using sub_le_sub_right (d.white k).nonneg t.width)
    (by simpa using d.small.sub_const t.width) ()
  exact (Turret.sluggish (R:=v.turret) (V:=v.wheel.U) g).mono fun _ e _ => ⟨e.1,e.2⟩

lemma twin (e : v.head.lab t = v.head.lab t') (s) :
    v.head.lab (s+t) = v.head.lab (s+t') := by
  calc
    _ = v.head.lab s + v.head.lab t := v.m.label_add ..
    _ = v.head.lab s + v.head.lab t' := by rw [e]
    _ = _ := (v.m.label_add ..).symm

/-- With t'=t in the annual challenge; general needed for Partners. -/
structure Twin (v : Arena S B) (t t' : v.FareTag) : Prop where
  support : v.F.supports t.width
  priced : v.priced t'
  eq : v.head.lab t = v.head.lab t'

variable (e : Twin v t t')
include e

lemma marked (k) : v.priced (d.shift t k + t') := by
  have j := (d.white k).supports.sub e.support
  exact Approaches.add (y:=fun _ => d.w k - t.width)
    ⟨j,.of_forall fun _ => j,.of_forall fun _ => le_rfl,tendsto_const_nhds⟩ e.priced

lemma warm (k) : v.head.Live (d.shift t k + t') := by
  refine ⟨(d.marked e k).supports, ?_⟩
  change v.m.Robust (qr (v.head.lab (d.shift t k + t')))
  rw [← twin e.eq]
  exact (d.hot t k).2

lemma up (k) : (d.shift t k + t').yaw.2 = 0 := by
  have y : (d.shift t k + t').yaw.2 = (d.shift t k + t).yaw.2 :=
    congrArg v.m.Q.costs.vert (twin e.eq.symm _)
  rw [y,d.yaw]
  rfl

lemma annul {k} (l : v.turret.Long k) : v.head.lab (d.thaw t l + t') = 0 := by
  rw [← twin e.eq,Heading.lab,
    show (d.thaw t l + t).width = 0 from neg_add_cancel _,
    show (d.thaw t l + t).yaw = v.m.climb (d.dew l) from sub_add_cancel ..,
    v.m.label_climb, dew, Sway.limit_of, map_zero]
  change v.m.Q.hor (v.m.nominal 0) = (0 : v.m.Q.ι → ℚ)
  rw [map_zero,map_zero]

lemma collapse {k} (l : v.turret.Long k) : (d.thaw t l + t').width = 0 := by
  have w : (v.F.pack t.width, Sway.limitHom _ t.yaw.1) =
      (v.F.pack t'.width, Sway.limitHom _ t'.yaw.1) :=
    v.m.nominal.injective (congrArg v.m.Q.width e.eq)
  change -t.width + t'.width = 0
  rw [← e.support.extend_pack,← e.priced.supports.extend_pack,
    (show v.F.pack t.width = v.F.pack t'.width from congrArg Prod.fst w),neg_add_cancel]

end Dew
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
