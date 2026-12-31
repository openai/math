module

public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.Anthem
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.Share
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Pairing.DuoTune

/-!
# Bounds on a coupled board
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Filter _root_.MeasureTheory Set _root_.Topology

namespace Melody

variable (f g : Melody)

lemma tune_sub (x y : ℝ) :
    f.tune y - f.tune x = ∫ t in x..y, f.pitch t :=
  intervalIntegral.integral_interval_sub_left f.mono.intervalIntegrable f.mono.intervalIntegrable

lemma tune_sub_le {x y} (h : x ≤ y) :
    f.tune y - f.tune x ≤ (y - x) * f.pitch y := by
  rw [tune_sub]
  simpa using intervalIntegral.integral_mono_on (μ := volume) h f.mono.intervalIntegrable
    (intervalIntegrable_const (c := f.pitch y)) (fun _ ht => f.mono ht.2)

lemma le_tune_sub {x y} (h : x ≤ y) :
    (y - x) * f.pitch x ≤ f.tune y - f.tune x := by
  rw [tune_sub]
  simpa using intervalIntegral.integral_mono_on (μ := volume) h
    (intervalIntegrable_const (c := f.pitch x)) f.mono.intervalIntegrable (fun _ ht => f.mono ht.1)

def Below : Prop :=
  ∀ ⦃x y : ℝ⦄, x ≤ y → f.tune y - f.tune x ≤ g.tune y - g.tune x

variable {f g F G : Melody}

lemma below (hc : ∀ x, 0 < x → ContinuousAt g.pitch x)
    (h : ∀ x y, x < y → f.tune y - f.tune x ≤ (y-x) * g.pitch y) :
    f.Below g := by
  suffices ∀ x, f.pitch x ≤ g.pitch x by
    intro x y le
    rw [tune_sub, tune_sub]
    exact intervalIntegral.integral_mono_on le f.mono.intervalIntegrable g.mono.intervalIntegrable (fun _ _ => this _)
  intro x
  rcases le_or_gt x 0 with hx|hx
  · rw [f.first hx, g.first hx]
  apply ge_of_tendsto ((hc x hx).continuousWithinAt (s := Ioi x))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact le_of_mul_le_mul_left ((f.le_tune_sub hy.le).trans (h x y hy)) (sub_pos.mpr hy)

lemma duo_below (hx : f.Below F) (hy : g.Below G) {a b : ℝ} (h : a ≤ b) :
    f.duo g b - f.duo g a ≤ F.duo G b - F.duo G a := by
  refine (duo_inc g h (fun _ _ => hx (sub_le_sub_right h _))).trans ?_
  rw [duo_comm F, duo_comm F, duo_comm F, duo_comm F]
  exact duo_inc F h (fun _ _ => hy (sub_le_sub_right h _))

end Melody

namespace Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]


open Crystal

variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}

namespace Role

def melody (h : X.Ready b N) {z : Depth S Z} (hz : z ∈ wing N.cone) :=
  (h.track hz 0).toMelody

lemma tune (h : X.Ready b N) {z : Depth S Z} (hz : z ∈ wing N.cone) (t) :
    (melody h hz).tune t = rk (X.board b N 0 z t) := by
  rw [melody, Track.tune, gap, inf_bot_eq, Snapshot.rk_bot, sub_zero]

def amount (X : Role U r) (N : Stand r.v Z) := X.rate * N.area

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma amount_nonneg : 0 ≤ X.amount N :=
  mul_nonneg X.rate_pos.le N.area_nonneg

def model (X : Role U r) {z : Depth S Z} (hz : z ∈ wing N.cone) :=
  Melody.boxSong (u := X.amount N) hz.2 amount_nonneg

lemma clip (h : X.Ready b N) {z : Depth S Z} (hz : z ∈ wing N.cone)
    (t) {s} (hs : 0 ≤ s) :
    clip (X.board b N 0 z t) ⊥ s =
      (melody h hz).tune t - (melody h hz).tune (t-s) := by
  rw [(h.outline 0).toDeclines.clip_eq hz _ hs, gap,
    inf_eq_right.mpr ((h.track hz 0).mono (sub_le_self t hs)), tune, tune]

lemma opened_iff (h : X.Ready b N) :
    X.Opened b N ↔ ∀ z hz, (melody h (z := z) hz).Below (X.model hz) := by
  constructor
  · intro o z hz
    refine Melody.below (fun _ ht => Melody.anthem_right _
      (div_nonneg amount_nonneg (Finset.prod_nonneg fun _ _ => (hz.2 _).le)) ht) ?_
    intro x y lt
    have a := o z hz y (y-x) (sub_pos.mpr lt)
    rw [clip h hz _ (sub_pos.mpr lt).le, sub_sub_cancel] at a
    rwa [model, Melody.boxPitch]
  intro g z hz t s hs
  rw [clip h hz _ hs.le]
  have e := sub_le_self t hs.le
  exact (g z hz e).trans (((X.model hz).tune_sub_le e).trans (by
    rw [model, Melody.boxPitch, sub_sub_cancel]; exact le_rfl))

end Role

namespace Yoke

variable (s : Yoke X Z)

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma amount :
    X.amount N = s.c.left.amount (s.left N) * s.c.right.amount (s.right N) := by
  unfold Role.amount
  rw [s.c.rate s.apart, area_product N s.lmem s.rmem s.eq s.dis, mul_mul_mul_comm]

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma model_tune {z : Depth S Z} (hz : z ∈ wing N.cone) (t : ℝ) :
    (X.model hz).tune t =
      (s.c.left.model (proj_wing s.lmem hz)).duo
        (s.c.right.model (proj_wing s.rmem hz)) t := by
  unfold Role.model Melody.boxSong
  rw [Melody.duo_anthem, Melody.tune_anthem, Melody.tune_anthem,
    s.amount, proj_depth_product s.lmem s.rmem s.eq s.dis, ← div_mul_div_comm]
  congr 3
  exact dim_add s.eq s.dis

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] [U.CI]

lemma tune (hl : s.c.left.Ready b (s.left N)) (hr : s.c.right.Ready b (s.right N))
    {z : Depth S Z} (hz : z ∈ wing N.cone) (t : ℝ) :
    (Role.melody (s.ready b N hl hr) hz).tune t =
      (Role.melody hl (proj_wing s.lmem hz)).duo
        (Role.melody hr (proj_wing s.rmem hz)) t := by
  rw [Role.tune, s.duo b N hl hr hz]
  exact (s.pairing b).rk_duo
    (hl.track (proj_wing s.lmem hz) 0) (hr.track (proj_wing s.rmem hz) 0) t

lemma opened (hl : s.c.left.Ready b (s.left N)) (hr : s.c.right.Ready b (s.right N))
    (pl : s.c.left.Opened b (s.left N)) (pr : s.c.right.Opened b (s.right N)) :
    X.Opened b N := by
  rw [Role.opened_iff hl] at pl
  rw [Role.opened_iff hr] at pr
  rw [Role.opened_iff (s.ready b N hl hr)]
  intro z hz x y le
  rw [s.tune hl hr hz, s.tune hl hr hz, s.model_tune hz, s.model_tune hz]
  exact Melody.duo_below (pl _ _) (pr _ _) le

end Yoke

end Glass

end OAI.NumberTheory.Langlands.LatticeModifications
