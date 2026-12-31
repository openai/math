module

public import OAI.NumberTheory.Langlands.LatticeModifications.Years.Deficit
public import OAI.NumberTheory.Langlands.LatticeModifications.Years.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotRights
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Call
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Tour
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Witness.WitnessGap

/-!
# Dispatch: anchor-limit equality, yoke by yoke
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

variable {k : ℕ}

private abbrev pin (k : ℕ) : ({k} : Finset ℕ) := ⟨k,by simp⟩

private lemma micro (N : Stand r.v {k}) :
    (N.atSlot (pin k)).stand = N := by
  suffices (N.atSlot (pin k)).stand.atSlot = N.atSlot from congrArg Stand.mk this
  funext i
  obtain rfl : i = pin k := Subsingleton.elim ..
  exact (N.atSlot (pin k)).stand_atSlot

private lemma vol (z : Glass.Depth S {k}) (t) :
    simplexVol z t = simplexVol (Function.curry z (pin k)) t := by
  have : ∏ i, z i = ∏ j, Function.curry z (pin k) j := by
    rw [Fintype.prod_prod_type, Fintype.prod_unique]
    rw [Subsingleton.elim (default : ({k} : Finset ℕ)) (pin k)]
    rfl
  unfold simplexVol
  simp [this, Pegboard]

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}

variable {T : BoxTent S} {B : ℕ → ℝ} {L : Filter J}

/-- Ensemble of rights over all slots. -/
def Rights (T : BoxTent S) (b : Audio f C P v) (l : S.Scope p) : Prop :=
  ∀ shape B n, SlotRights l U b.vox (f.gears S.chassis) shape B n (T.Ω shape B n)

structure Dispatch (T : BoxTent S) (b : Audio f C P v) (r : Station I l y) : Prop
    extends Forecast r b where
  opened {Z : Finset ℕ} {X : Role U r} {N : Stand r.v Z} : X.Stall N → X.Opened b N
  rights : Rights T b l
  thick : ∃ δ > (0:ℝ), ∀ᶠ i in U.f, δ ≤ v.width i

lemma heard (g : X.Ready b N) {z : Glass.Depth S Z} (hz : z ∈ wing N.cone)
    {a d w : ℝ} (h : a ≤ d)
    (W : (X.real b).Witness v (X.jobs v N z) a d w) :
    w ≤ (Role.melody g hz).tune d - (Role.melody g hz).tune a := by
  rw [← X.play_zero b] at W
  have e := Role.clip g hz d (sub_nonneg.mpr h)
  rw [clip_eq_gap, sup_bot_eq, sub_sub_cancel] at e
  rw [← e]
  exact W.le_gap h (X.play_valid b 0)
    (Surface.Forms.covers (g.rich.sold hz 0 d))

namespace Dispatch

variable (D : Dispatch T b r)

def note (D : Dispatch T b r) (W : Passport T B P L X Z) (j) :=
  Role.melody (D.mint (W.stall j)).toReady (W.wing j)

lemma below (W : Passport T B P L X Z) (j) :
    (D.note W j).Below (W.song j) :=
  (Role.opened_iff _).mp (D.opened (W.stall j)) _ (W.wing j)

private lemma license (D : Dispatch T b r) (W : Passport T B P L X {k})
    {g} (hg : r.Fast U X.A k g) (m) :
    r.Release X.A k g (X.real b) v m (T.Ω (y k) (B k) m) := by
  rw [Role.real, W.plain, Drum.capsule_nil]
  obtain ⟨h,h'⟩ := W.accepted (pin k) g hg
  exact D.rights _ _ _ r _ _ _ P v rfl W.slots X.valid hg h h' D.thick

lemma lessons (W : Passport T B P L X {k}) :
    Lessons L (D.note W) W.song := by
  intro a d h ha hd hh ε he
  have hk := W.slots.ge (pin k).2
  obtain ⟨g,hg⟩ := X.valid.flight.fastest hk
  filter_upwards [W.ready (pin k) (fun m => D.license W hg m a d h ha hd hh ε he)]
    with j hz
  obtain ⟨δ,hw,small⟩ := hz
  let A := (W.N j).atSlot (pin k)
  specialize hw A (accepts (W.stall j) (pin k) hg) (W.faint j _) small
  have micro' : A.stand = W.N j := micro _
  have point : Function.curry (W.point j) (pin k) = W.R j • r.walk g := by
    rw [← W.path (pin k) g hg]
    rfl
  apply heard _ (W.wing j) hh.le
  rw [Passport.song, Role.model, Melody.boxPitch, Role.amount, vol]
  unfold Role.jobs
  rw [← micro', A.stand_area, A.stand_jobs r _ hk]
  rw [point]
  exact hw

def Heard (D : Dispatch T b r) (W : Passport T B P L X Z) :=
  ∀ {h : ℝ}, 0 < h → ∀ ε > (0 : ℝ), ∀ᶠ j in L,
    (W.song j).tune h - (D.note W j).tune h ≤ ε * W.fee j

private lemma single (W : Passport T B P L X {k}) : D.Heard W := by
  intro h hh ε he
  exact Lessons.cost (D.lessons W) W.fee W.free _ (Lucent.call_cont W.z) W.tune hh he

private lemma nil (W : Passport T B P L X ∅) : D.Heard W := by
  intro h hh ε he
  refine Eventually.of_forall fun j => ?_
  suffices (W.song j).tune h = (D.note W j).tune h by
    rw [this, sub_self]
    exact mul_nonneg he.le (W.free j)
  have emp : X.A = ∅ := by simpa [Badges.slots] using W.slots
  have cost : X.amount (W.N j) = 1 := by
    simp [Role.amount, Role.rate, Schedule.sigma, Schedule.weight, Schedule.vol,
      emp, Badges.slots, Stand.area]
  rw [Passport.song, Role.model, Melody.boxTune, cost, note, Role.tune,
    (D.empty (W.stall j)).2]
  simp [simplexCall, Pegboard]

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  [U.CI]

private lemma duet (s : Yoke X Z) (W : Passport T B P L X Z) (j t) :
    (D.note W j).tune t =
      (D.note (W.left s) j).duo (D.note (W.right s) j) t :=
  s.tune (D.mint (s.stall_left (W.stall j))).toReady
    (D.mint (s.stall_right (W.stall j))).toReady (W.wing j) t

lemma step (s : Yoke X Z) (W : Passport T B P L X Z)
    (hl : D.Heard (W.left s)) (hr : D.Heard (W.right s)) : D.Heard W := by
  intro h hh ε he
  obtain ⟨δ,d,key⟩ := duet_delta (simplexVol (W.left s).z (h+1))
    (simplexVol (W.right s).z (h+1)) hh.le he
  filter_upwards [hl hh δ d, hr hh δ d] with j l r
  rw [D.duet s, W.duo s, W.mul s]
  exact key (D.below ..) (D.below ..) ((W.left s).free _) ((W.right s).free _)
    ((W.left s).pitch ..) ((W.right s).pitch ..) l r

lemma hears (W : Passport T B P L X Z) : D.Heard W :=
  tour (fun X Z => ∀ W : Passport T B P L X Z, D.Heard W)
    (fun _ _ => D.nil) (fun _ _ _ => D.single)
    (fun _ _ s l r W => D.step s W (l _) (r _)) X W.slots W

end Dispatch
end OAI.NumberTheory.Langlands.LatticeModifications.Years
