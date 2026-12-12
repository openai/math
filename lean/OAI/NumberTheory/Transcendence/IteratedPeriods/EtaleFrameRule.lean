module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonTests
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.PeriodComparison
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! # Gauges for a conjugate comparison

Test systems for simultaneous absoluteness are realized by a natural
realization etaleFrameRule, hence slots by gauges. Adapting parts of PeriodRelations.FiniteMeasurement.ComparisonTest
(in particular, slot etaleGauge recovers their relayGauge, via a common
approach also giving target and twisted slots here).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry Matrix Groups RSys Cell MumfordTate

variable {k : Type} [Field k] (s : k →+* ℂ) (σ : GalC)

/-- The test system for a cell under a change of embedding. -/
def cellSystem {n : Type} [DecidableEq n] [Fintype n] {X : Cell (SchFT k)}
    {s t : k →+* ℂ} {i} (h : ∀ x, σ (s x) = t x)
    (r : X.Frames s i n) (r' : X.Frames t i n) :=
  ComparisonTest.system σ (r.arch ⊤) (r'.arch ⊤) (fun p => PeriodRelations.FiniteMeasurement.signal p h r.b r'.b)

open Classical in
/-- Frame etaleFrameRule on test slots, reading if frames available. -/
def etaleFrameRule : FrameRule ⊤ (ComparisonTest.Slot Nat.Primes) where
  slot j := ⟨fun {_ _ _ t} _ _ _ _ r =>
    if _ : Frames.Existence then (cellSystem σ (fun _ => rfl) r
      (Frames.ofD (σ.toRingHom.comp t) r.d)).T j else 1⟩

def twistGauge (τ : GalC) : Gauge s := ((etaleFrameRule σ).slot (.twisted τ)).gauge s
def targetHodgeGauge (z : HT) : Gauge s := ((etaleFrameRule σ).slot (.target z)).gauge s
def etaleGauge (p : Nat.Primes) : Gauge s := ((etaleFrameRule σ).slot (.reading p)).gauge s

/-- ComparisonTest systems are the natural realization systems of cells. -/
class EtaleFrameRuleFacts : Prop extends Frames.Existence where
  obj {k : Type} [Field k] {s t : k →+* ℂ} {σ : GalC} {X : Cell (SchFT k)}
    {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (h : ∀ x, σ (s x) = t x)
    {r : X.Frames s i n} {r' : X.Frames t i n}
    (hd : r.d = r'.d) :
    (etaleFrameRule σ).obj r = cellSystem σ h r r'
  natural (σ : GalC) : (etaleFrameRule σ).Natural

namespace EtaleFrameRuleFacts
variable [EtaleFrameRuleFacts] {s σ} {t : k →+* ℂ} {X : Cell (SchFT k)}
  {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

lemma twistGauge_gl (h : ∀ x, σ (s x) = t x)
    {r : X.Frames s i n} {r' : X.Frames t i n}
    (hd : r.d = r'.d) (τ : GalC) :
    (twistGauge s σ τ).gl X i r.b =
      let B := (r.arch ⊤).bridge (r'.arch ⊤) σ
      B⁻¹ * twist τ B := by
  rw [twistGauge, (natural σ).slot .top, obj h hd]
  rfl

lemma targetHodgeGauge_gl (h : ∀ x, σ (s x) = t x)
    {r : X.Frames s i n} {r' : X.Frames t i n}
    (hd : r.d = r'.d) (z : HT) :
    (targetHodgeGauge s σ z).gl X i r.b =
      let B := (r.arch ⊤).bridge (r'.arch ⊤) σ
      B⁻¹ * r'.hod z * B := by
  rw [targetHodgeGauge, (natural σ).slot .top, obj h hd]
  rfl

lemma etaleGauge_gl (h : ∀ x, σ (s x) = t x)
    {r : X.Frames s i n} {r' : X.Frames t i n}
    (hd : r.d = r'.d) (p : Nat.Primes) :
    (etaleGauge s σ p).gl X i r.b =
      let B := (r.arch ⊤).bridge (r'.arch ⊤) σ
      B⁻¹ * PeriodRelations.FiniteMeasurement.signal p h r.b r'.b := by
  rw [etaleGauge, (natural σ).slot .top, obj h hd]
  rfl

end EtaleFrameRuleFacts

section Assembly

open PeriodRelations.FiniteMeasurement CategoryTheory

variable {s} {n : Type} [DecidableEq n] [Fintype n] {X : Cell (SchFT k)} {i : ℤ}

private lemma etaleFrameRule_obj [ArchTheory] (r : X.Frames s i n) :
    (etaleFrameRule σ).obj r = cellSystem σ (fun _ => rfl) r (other σ r) := by
  refine RSys.ext rfl (funext fun j => ?_)
  rw [FrameRule.obj_T]
  simp only [etaleFrameRule, dite_eq_left (inferInstance : Frames.Existence)]

variable [ArchTheory] [ArtinKit] {σ} {t : k →+* ℂ}

lemma matchedHom_along {L : Type} [Field L] {Y : Cell (SchFT L)}
    {u : k →+* L} {m : Type} [DecidableEq m] [Fintype m]
    (f : Along Y X (Sp.map u)) {s' t' : L →+* ℂ}
    (h : ∀ x, σ (s x) = t x) (h' : ∀ x, σ (s' x) = t' x)
    (gs : s'.comp u = s) (gt : t'.comp u = t)
    (a : X.Frames s i n) (b : Y.Frames s' i m)
    (a' : X.Frames t i n) (b' : Y.Frames t' i m)
    (ha : a.d = a'.d) (hb : b.d = b'.d) :
    MatchedHom σ
      (a.arch ⊤) (a'.arch ⊤) (fun p => signal p h a.b a'.b)
      (b.arch ⊤) (b'.arch ⊤) (fun p => signal p h' b.b b'.b)
      (f.pullMat gs a.b b.b) (f.pullMat gt a'.b b'.b) where
  fst := (archRule_natural ⊤).along .top ..
  snd := (archRule_natural ⊤).along .top ..
  dR := by
    unfold Frames.arch
    rw [FrameRule.dR_along, FrameRule.dR_along, ha, hb]
    ext
    exact h' _
  comm p := (signal_pull p ..).symm

private lemma etaleFrameRule_natural (σ : GalC) : (etaleFrameRule σ).Natural where
  along _ f h a b := by
    rw [etaleFrameRule_obj, etaleFrameRule_obj]
    exact ComparisonTest.system_isHom (matchedHom_along f _ _ h
      (by rw [targetMap, targetMap, RingHom.comp_assoc, h]) a b _ _ rfl rfl)
  shift _ h a b := by
    rw [etaleFrameRule_obj, etaleFrameRule_obj]
    refine ComparisonTest.system_isHom ⟨(archRule_natural ⊤).shift .top ..,
      (archRule_natural ⊤).shift .top h (other σ a) (other σ b),
      ?_, fun p => (signal_shift p ..).symm⟩
    unfold Frames.arch
    rw [FrameRule.dR_shift, FrameRule.dR_shift]
    rfl
  cross _ h a b c := by
    rw [etaleFrameRule_obj, etaleFrameRule_obj, etaleFrameRule_obj]
    unfold cellSystem
    rw [← ComparisonTest.system_tens]
    refine ComparisonTest.system_isHom ⟨(archRule_natural ⊤).cross .top ..,
      (archRule_natural ⊤).cross .top h (other σ a) (other σ b) (other σ c),
      ?_, fun p => (signal_cross p ..).symm⟩
    unfold Frames.arch
    rw [FrameRule.dR_cross, FrameRule.dR_cross]
    rfl

private lemma etaleFrameRule_obj_eq (h : ∀ x, σ (s x) = t x)
    {a : X.Frames s i n} {b : X.Frames t i n} (hd : a.d = b.d) :
    (etaleFrameRule σ).obj a = cellSystem σ h a b := by
  obtain rfl : targetMap σ s = t := RingHom.ext h
  rw [etaleFrameRule_obj]
  refine RSys.ext rfl (funext fun j => Units.ext ?_)
  have w := (ComparisonTest.system_isHom (matchedHom_along
    ((Along.vert (𝟙 X)).cast Sp.map_id.symm) h h
    (RingHom.comp_id _) (RingHom.comp_id _) a a (other σ a) b rfl hd)).comm j
  have idm : pullMat s (𝟙 X) a.b a.b = 1 := by simp [pullMat, LinearMap.toMatrixOver]
  rw [Along.pullMat_vert, idm, mul_one, one_mul] at w
  exact w

end Assembly

theorem EtaleFrameRuleFacts.of_archTheory [ArchTheory] [ArtinKit] : EtaleFrameRuleFacts where
  obj h := etaleFrameRule_obj_eq h
  natural := etaleFrameRule_natural

theorem EtaleFrameRuleFacts.holds : EtaleFrameRuleFacts :=
  @EtaleFrameRuleFacts.of_archTheory ArchTheory.assembled ArtinKit.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods
