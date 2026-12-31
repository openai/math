module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shears
public import OAI.NumberTheory.Langlands.LatticeModifications.Yellow
public import OAI.NumberTheory.Langlands.LatticeModifications.Arcade
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.PointHinge
import OAI.NumberTheory.Langlands.LatticeModifications.Batch
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Pruning an enlarged job

A form of naturality.
From the projection method for solving jobs by deletion, one gets:
on certain passive enlargements, answers already given to both jobs
will agree after projection (in the sense of `Shears.loss`).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology

variable {B : Backdrop} {F : Type} [Field F] [NumberField F]

namespace Outpost

section Canonical

variable (B) (S : FieldSetup F)

def charge (g : Sigils) :=
  B.surcharge g.forget g.zoom

def combine {v g w : Sigils} (h : CatWords v g w) :
    Hinge (B.wire S v) (B.wire S w) where
  wing := B.wire S g
  merge := B.rep.stackMul
    (S.chassis.brocade B.rates Badge.chip (fun i => Supply.zoomMicro i.2) ⊤) h
  fee := charge B g
  pos := B.surcharge_pos ..

def pair {v w : Sigils} (h : v ⊆ w) : Hinge (B.wire S v) (B.wire S w) :=
  combine B S (g := w \ v) ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset h⟩

variable {B S} {A W : Badges}

lemma charge_eq (z) : charge B (A.withZoom z) = B.surcharge A z := by
  rw [charge,Badges.forget_withZoom]
  exact Finset.prod_congr rfl fun b hb => congrArg _ (Sigils.micro_withZoom _ _ hb)

lemma pair_eq (h : A ⊆ W) (z) :
    pair B S (v := A.withZoom z) (w := W.withZoom z) (Badges.withZoom_mono h)
      = B.hinge S z h := by
  suffices e : ∀ g (p : CatWords (A.withZoom z) g (W.withZoom z)),
      g = (W \ A).withZoom z → combine B S p = B.hinge S z h by
    unfold pair
    apply e
    ext ⟨b,n⟩
    simp only [Finset.mem_sdiff,Badges.mem_withZoom]
    tauto
  rintro _ p rfl
  simp only [combine,charge_eq]
  rfl

end Canonical

end Outpost

namespace Die

variable {N : Ac.{0}} [Tensor N] {a w : N} {h : Hinge a w}

def pruner (d : Die h) : Shears a w := ⟨h.fee,d.battery,d.foil,d.spin⟩

lemma Sound.pruner {d : Die h} {T : WireSys N} (s : d.Sound T.mass) :
    d.pruner.Sharp T := ⟨h.pos,s.thin,s.paid⟩

instance : Nonempty (Die h) := ⟨⟨a,a,0⟩⟩

end Die

variable [GenericKit.{0}]

namespace Outpost

variable (o : Outpost B) (S : FieldSetup F)

def knife {a w : B.N} (h : Hinge a w) : Die h :=
  Classical.epsilon fun d => d.Sound o.sys.mass

lemma knife_sound (p : Transverse.Strong o.sys.mass) {a w} (h : Hinge a w) :
    (knife o h).Sound o.sys.mass :=
  Classical.epsilon_spec (Die.forge o.sys p h)

open Classical in
public def shears (v w : Sigils) : Shears (B.wire S v) (B.wire S w) :=
  if h : v ⊆ w then (knife o (pair B S h)).pruner else default

lemma shears_eq {A W : Badges} (z : Badge → ℕ) (h : A ⊆ W) :
    o.shears S (A.withZoom z) (W.withZoom z) = (knife o (B.hinge S z h)).pruner := by
  rw [shears,dite_eq_left (Badges.withZoom_mono h),pair_eq h]

end Outpost


namespace Batch

open PointJob

variable {I : Type} {U : UFrame I} {O : I → Outpost B} {a w : I → B.N}
  {P : Job O a} {Q : Job O w}
  {h : ∀ i, Hinge (a i) (w i)} {d : ∀ i, Die (h i)}
  {x : Thread O a} {y : Thread O w} {j : ℝ}

lemma low {x' : Thread O a}
    (p : P.Positive U) (h : P.Near U x x' 0) (g : P.Near U x' x 0) :
    Tendsto (fun i => dist (x i) (x' i) / P.unit i) U.f (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => p.mono fun i pi =>
    hb.trans_le (div_nonneg dist_nonneg pi.2.le),?_⟩
  intro b hb
  have c : 0 < b/3 := by positivity
  filter_upwards [p,h _ c,g _ c] with i pi hi gi
  rw [div_lt_iff₀ pi.2,dist_eq_rdist,rdist]
  linarith only [hi,gi,mul_pos hb pi.2]

open Outpost.Forge

lemma loss (coat : Coat U P Q h) (s : Sound O d)
    (pos : 0 < j) (full : P.Full U j) (px : P.Strong U j x) (rx : P.Small U j x 0)
    (py : Q.Strong U j y) (ry : Q.Small U j y 0) :
    Tendsto (fun i => (d i).pruner.loss (O i).sys (x i) (y i) / P.unit i) U.f (𝓝 0) := by
  have t := turn coat s
  let m i := (mark _ _ (s i)).mirror
  have sh : ∀ᶠ i in U.f, (m i).Shines := .of_forall fun i => (t.serves i).shines
  have f := full.reflect t.positive sh
  have z := (px.reflect sh).deep
  have r := (t.strong pos py).deep
  have sm : (P.reflect m).Small U j (fun i => (m i).ray (x i)) 0 := by
    intro ε he
    filter_upwards [rx ε he] with i hx
    dsimp only [m]
    rw [mirror_eq, (O i).sys.rk_cyl,(s i).thin,mul_one]
    exact hx
  have p : (P.reflect m).Positive U := t.positive
  have l := low p (z.near r f sm) (r.near z f (t.small ry))
  simp only [m,mirror_eq,Outpost.Forge.cast_eq] at l
  exact l

end Batch

namespace Outpost

open Terrain
variable {S : FieldSetup F} {o : Outpost B} {l : S.Scope o.p} {v : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {T : I → Terrain l v} {t : Terrain l v}
  {z : I → Badge → ℕ} {A W : Badges} {k : ℕ}

lemma one (s : A.slots = {k}) (t : Terrain l v) (z : Badge → ℕ)
    {a : Badge} (ha : a ∈ A)
    (fast : ∀ b ∈ A, b ≠ a →
      b.chip.speed ((lens z).micro b) < a.chip.speed ((lens z).micro a)) :
    t.unit B.gears (A.withZoom z) =
      B.gears.boost S.clock.totalDim (t.sched.ratio a) a.chip ((lens z).micro a) *
        B.surcharge A z := by
  have e : A.atSlot k = A := by
    ext b
    simp only [Badges.mem_atSlot,and_iff_left_iff_imp]
    intro hb
    simpa only [s,Finset.mem_singleton] using
      (show b.slot ∈ A.slots from Finset.mem_image_of_mem _ hb)
  rw [unit_withZoom, Badges.unit, s, Finset.prod_singleton, e]
  exact Gears.unit_eq _ _ _ _ _ ha fast

variable [VelocityKit.{0}] [Serre.Available.{0}] {D : Daylight S}

public lemma Bright.sized (b : o.Bright l D) (T : I → Terrain l v)
    (sub : A ⊆ W) (s : A.slots = {k}) (sw : W.slots = {k})
    (w : Flight U W Badge.chip (fun i => (lens (z i)).micro))
    (fast : ∃ a ∈ A, Fastest U z W a) :
    ∀ᶠ i in U.f,
      (o.shears S (A.withZoom (z i)) (W.withZoom (z i))).Sized o.sys
        ((T i).unit B.gears (A.withZoom (z i)))
        ((T i).unit B.gears (W.withZoom (z i))) := by
  obtain ⟨a,ha,f⟩ := fast
  have fe : ∀ᶠ i in U.f, ∀ c ∈ W, c ≠ a →
      c.chip.speed ((lens (z i)).micro c) < a.chip.speed ((lens (z i)).micro a) :=
    (eventually_all_finite W.finite_toSet).mpr fun c hc =>
      eventually_all.mpr fun ne => (f.2 c hc ne).eventually_speed_lt
        (w.big a f.1) (w.big c hc)
  filter_upwards [fe] with i hi
  rw [shears_eq _ _ _ sub]
  refine ⟨(knife_sound o b.projects _).pruner, unit_pos .., ?_⟩
  rw [one sw _ _ f.1 hi,one s _ _ ha (fun c hc => hi c (sub hc)), mul_assoc]
  congr 1
  change _ = _ * B.surcharge (W \ A) _
  simp only [Backdrop.surcharge,← Finset.prod_union Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset sub]

public lemma Bright.loss (b : o.Bright l D)
    {good : ∀ p : Outpost B, S.Scope p.p → Prop} (treaty : Notary.Treaty D good)
    (g : good o l)
    {f : Fleck (fun i => (T i).venue) k} {j a}
    (m : D.Morn U T t z A f a) (fit : Terrain.Fits A.face t) (hj : j ∈ Set.Ioo 0 a)
    (sub : A ⊆ W) (sw : W.slots = {k}) (valid : (land T t z).Valid U W)
    (fast : ∃ c ∈ A, Fastest U z W c) {x y}
    (xa : Query.Pass U.f (fun i => wax o (T i) f.blot (f.center i) j (A.withZoom (z i))) x)
    (yw : Query.Pass U.f (fun i => wax o (T i) f.blot (f.center i) j (W.withZoom (z i))) y) :
    Tendsto (fun i => (o.shears S (A.withZoom (z i)) (W.withZoom (z i))).loss o.sys (x i) (y i) /
      (T i).unit B.gears (A.withZoom (z i))) U.f (𝓝 0) := by
  have : U.CI := ⟨_, m.flight.serial m.nonempty⟩
  have coat : Batch.Coat U (O := fun _ => o) (lease o T t z A f).job
      (lease o T t z W f).job (fun i => B.hinge S (z i) sub) :=
    (Point.Beacon.bright_const_iff.mpr b _).dressed m sub (sw.trans m.slots.symm) fast valid
  obtain ⟨_,s⟩ := treaty.settles g fit m
  rw [wax_pass_iff _ _ t] at xa yw
  have lim := Batch.loss coat (fun i => knife_sound o b.projects _) hj.1 (s.full hj)
    xa.1 xa.2 yw.1 yw.2
  refine lim.congr fun i => ?_
  rw [shears_eq _ _ _ sub]
  exact congrArg (_ / ·) (congrArg PointBill.unit (annuity_eq o T t z A f i))

end Outpost
end OAI.NumberTheory.Langlands.LatticeModifications
