module

public import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.SkyOne
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.SkyMany

/-!
# Earnings in observing displacement

(Not to be confused with the `Spark` predicates.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open CategoryTheory.Langlands

open scoped Ac

set_option autoImplicit false

section

open Filter Supply PressureRoots Emolument

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape} [Serre.Available.{0}]
  {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {z : I → Badge → ℕ} {A : Badges} {q : Gears} {v : Viewport U}
  {h : ∀ i, (T i).venue.Pose A.slots → ℝ}

omit [GenericKit] [Serre.Available] in
lemma Capped.reach (cap : Capped U T A v.W h) (one : ∀ i, v.width i = 1)
    {d : I → Badge → ℝ} (dur : ∀ᶠ i in U.f, Long (A.withZoom (z i)) (d i) (v.W i)) :
    Reach U T A z v.W h d := by
  obtain ⟨H,hH,bd⟩ := cap
  use H, hH
  filter_upwards [bd, dur, v.wide H] with i low long wide
  rw [one i, one_mul] at wide
  exact ⟨v.W_pos i, low, fun b hb =>
    (mul_le_mul_of_nonneg_left wide (Micro.peak_pos _).le).trans (long b hb)⟩

/-- A picture is read by actual earnings. -/
def Reads (σ : Sampler D l y) (T : I → Terrain l y) (t : Terrain l y)
    (q : Gears) (A : Badges) (z : I → Badge → ℕ) (v : Viewport U)
    (h : ∀ i, (T i).venue.Pose A.slots → ℝ) (a : Coin D T t q A z v) : Prop :=
  ∀ d : I → Badge → ℝ, (∀ᶠ i in U.f, Long (A.withZoom (z i)) (d i) (v.W i)) →
    ∀ b tight x, (((globe D T t q A z).sound v).Shows x a ↔
      (earnings σ b U T t q A z v.W h d tight).Envelope x)

theorem Shines.reads {a : Coin D T t q A z v}
    (st : Shines D T t q A z v h a)
    {σ : Sampler D l y} (r : Reader σ)
    (desk : (Terrain.land T t z).Valid U A)
    (one : ∀ i, v.width i = 1) :
    Reads σ T t q A z v h a := by
  intro d dur b tight x
  refine (st.2 x).symm.trans ?_
  exact (st.certified r desk).2.2 _ desk d (st.1.1.reach one dur) ..

end

open KH Supply Filigree Inspector Observance

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}]
  {B : Backdrop} (o : Outpost B) (l : S.Scope o.p)
  [StarTensor o.C] [WindowTensor o.C]

/-- Reading provision, for joint fees. -/
def Reading (π : Legend.Patch l) (s : ∀ y, Sampler o.vox l y) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ι → Province l) (u : ∀ s, Gallery (P s))
    (j : ℕ) (b : ℚ) (x : Dose o l)
    (c : Credential π j b P u x)
    (r : Viewport x.U), (∀ i, r.width i = 1) →
      ∀ n : ℕ+, Reads (s x.y) x.T x.t B.gears x.A x.z r
        (fun _ v => ⨆ a, ((b : ℝ) • (u a).fee n) ((P a).loc j v))
        (jointFee j b P u x c.valid r n)

variable {o l}
  {π : Legend.Patch l} {H : Fleet B.rates o.p}
  (bd : Ingress.Border π H) (endorsed : H.has o.vox)
  (units : B.gears = H.gears S.chassis)

include bd endorsed units

section

variable {ι : Type} {P : ι → Province l} {u : ∀ s, Gallery (P s)}
  {j : ℕ} {b : ℚ} {x : Dose o l}
  (c : Credential π j b P u x)
  {r : Viewport x.U} (one : ∀ i, r.width i = 1)
  (n : ℕ+)
include c one

theorem shines_disp (s : ι) :
    Shines o.vox x.T x.t B.gears x.A x.z r
      (fun _ v => ((b : ℝ) • (u s).fee n) ((P s).loc j v))
      (KH.displacement (P s) j c.valid r ((b : ℝ) • (u s).fee n)) := by
  let := c.ci
  exact shines bd endorsed units c.land one c.valid _
    c.slots.symm (c.openAt s) (c.fee s n) (c.forms c.valid r one s n)

variable [Fintype ι]

theorem shines_fee :
    Shines o.vox x.T x.t B.gears x.A x.z r
      (fun _ v => ⨆ s, ((b : ℝ) • (u s).fee n) ((P s).loc j v))
      (jointFee j b P u x c.valid r n) :=
  shines_joint one c.land _ _ (shines_disp bd endorsed units c one n)

end

theorem reads_fee (s : ∀ y, Sampler o.vox l y)
    (read : ∀ y, Reader (s y)) : Reading o l π s := by
  intro ι _ P u j b x c r one n
  exact (shines_fee bd endorsed units c one n).reads (read _) c.land one

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
