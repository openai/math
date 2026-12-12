module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GHZ
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch

/-!
# GHZ laws

Downstream API of the GHZ theorem (*Arithmetic estimates* B.13; also both
places, *p-adic Schanuel*). `FlagTemplateLaws` is the set of template laws. Meant as a
convenient normal form specifically for template goodness
(admissibility condition **besides** provenance of prices).

Temperatures in units of step; rate in step². `X.Warm` includes finite
rate and that the dimensions are supported on finitely many allowed
primes. `ghz` denotes a shared label on [b,t], interpreted as [b,b]
for a reversed interval; `flag` takes in addition the additive structure
and supports both signs.

Adapts Conjecture.Template.ConformalMeshes etc.;
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice Presentation
open Filter Topology
open scoped unitInterval

variable [OperatorBounds] {ι : Type}

/-- Products of shared labels capable of controlling temperature t. -/
inductive TapProd (C : PriceSystem ι) (t : ℝ) : (X : Safe C.mood) → Hall C X → Prop
  | ghz {X : Safe C.mood} (hX : X.Warm) {a b : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
      TapProd C t X (C.ghz X a b)
  | wire {X : Safe C.mood} (x : Hall C X) (hx : x.val = (Track.wireAt X t).lat C) :
      TapProd C t X x
  | pack {X Y} {x y} (hx : TapProd C t X x) (hy : TapProd C t Y y) :
      TapProd C t (X ◇ Y) (x ⊠ y)
  | relabel {X Y : Safe C.mood} {x} (hx : TapProd C t X x)
      (e : ∀ i, X i ≃ Y i) : TapProd C t Y (run (AdmissibleGate.perm e) x)

structure FlagTemplateLaws (C : PriceSystem ι) : Prop where
  armed : C.fire.Armed

  val_signed {X : Safe C.mood} (hX : X.Warm) (a : ∀ i, AddCommGroup (X i))
    {b t : ι → ℝ} {l r : ℝ} (hb : Tendsto b C.U (𝓝 l)) (ht : Tendsto t C.U (𝓝 r))
    (cb ct) :
    (C.flag X a l r).val = (Track.signed X a b t cb ct).lat C

  val_oneTap {X : Safe C.mood} (hX : X.Warm)
    {b : ι → ℝ} {l : ℝ} (hb : Tendsto b C.U (𝓝 l)) (cb) :
    (C.ghz X l l).val = (Track.wire X b cb).lat C

  pack_flag {X Y : Safe C.mood} (hX : X.Warm) (hY : Y.Warm)
    (a : ∀ i, AddCommGroup (X i)) (d : ∀ i, AddCommGroup (Y i)) (b t : ℝ) :
    C.flag X a b t ⊠ C.flag Y d b t =
      C.flag (X ◇ Y) (fun i => prodAdd (a i) (d i)) b t

  vol_flag {X : Safe C.mood} (hX : X.Warm) (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) :
    vol (C.flag X a b t) = 0

  run_ghz {X Y : Safe C.mood} (e : ∀ i, X i ≃ Y i) (hX : X.Warm) (b t : ℝ) :
    run (AdmissibleGate.perm e) (C.ghz X b t) = C.ghz Y b t

  /-- Exchange the two ends by Fourier. -/
  wing_flag {X : Safe C.mood} (hX : X.Warm)
    {a : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (a i)) (b t : ℝ) :
    run (wing X armed hX F) (C.flag X (fun i => (F i).freq) b t) =
      C.flag X a t b

  dist_flag_sq {X : Safe C.mood} (hX : X.Warm) (a : ∀ i, AddCommGroup (X i))
    (b t b' t' : ℝ) :
    dist (C.flag X a b t) (C.flag X a b' t') ^ 2 =
      X.rate / 2 * ((b - b') ^ 2 + (t - t') ^ 2)

  call_wire {X : Safe C.mood} (hX : X.Warm) (a b s : ℝ) :
    call (C.ghz X a a) (C.ghz X b b) s =
      ExteriorCost.gaussianCall ((b - a) * Real.sqrt X.rate) s

  decay_flag {X : Safe C.mood} (hX : X.Warm) (a : ∀ i, AddCommGroup (X i))
    (b t b' t' : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    call (C.flag X a b t) (C.flag X a b' t') s ≤
      let d := dist (C.flag X a b t) (C.flag X a b' t')
      2 * d * Real.exp (-s / d)

  ghz_ctrl {X Y : Safe C.mood} (e : ∀ i, (X i × Y i) ≃ (X i × Y i))
    (he : ∀ i p, (e i p).1 = p.1)
    (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (AdmissibleGate.perm e) (C.ghz X a d ⊠ C.ghz Y b c) = C.ghz X a d ⊠ C.ghz Y b c

  /-- Wires fixed by all tight gates (in particular local isometries). -/
  run_wire {X : Safe C.mood} (g : X ⇝ X)
    (hf : AdmissibleGate.Tight C.mood g.mat) (hb : AdmissibleGate.Tight C.mood g.back)
    (hX : X.Warm) (t : ℝ) :
    run g (C.ghz X t t) = C.ghz X t t

  tap_ctrl {X Y : Safe C.mood} {x : Hall C X} {t : ℝ}
    (hx : TapProd C t X x) {y : Hall C Y} (hy : y.val = (Track.wireAt Y t).lat C)
    (g : X ◇ Y ⇝ X ◇ Y)
    (hf : AdmissibleGate.Tight C.mood g.mat) (hb : AdmissibleGate.Tight C.mood g.back)
    (hz : ∀ i (p q : X i × Y i), p.1 ≠ q.1 → g.mat i p q = 0) :
    run g (x ⊠ y) = x ⊠ y

  /-- Wire interpolation, including the symmetric and asymmetric
  doublings. -/
  hale {X : Safe C.mood} (hX : X.Warm) (c : ∀ i, AddCommGroup (X i))
    {a b d : ℝ} (h : a ≤ d) (k : d ≤ b) (p : I) (hp : (p:ℝ) ≤ 1/2) :
    CAT.chord (C.ghz X a a ⊠ C.ghz X b b)
      (run (shear X c) (C.ghz X a a ⊠ C.ghz X d d)) p =
    C.ghz X a (a + p * (d-a)) ⊠ C.flag X c (b - p * (b-d)) (b - p * (b-a))

namespace FlagTemplateLaws
variable {C : PriceSystem ι} (h : FlagTemplateLaws C) {X Y : Safe C.mood}
include h

lemma val_flag (hX : X.Warm) (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) :
    (C.flag X a b t).val = (Track.signedAt X a b t).lat C :=
  h.val_signed hX a tendsto_const_nhds tendsto_const_nhds _ _

lemma val_curtain (hX : X.Warm) {b t : ι → ℝ} {l r : ℝ}
    (hbt : b ≤ t) (hb : Tendsto b C.U (𝓝 l)) (ht : Tendsto t C.U (𝓝 r))
    (cb ct) :
    (C.ghz X l r).val = (Track.curtain X b t cb ct).lat C := by
  have hlr : l ≤ r := le_of_tendsto_of_tendsto' hb ht hbt
  rw [← C.flag_of_le X (fun _ => someAdd _) hlr, h.val_signed hX _ hb ht cb ct,
    Track.signed_eq_curtain _ _ hbt]

lemma val_ghz (hX : X.Warm) {b t : ℝ} (k : b ≤ t) :
    (C.ghz X b t).val = (Track.curtainAt X b t).lat C :=
  h.val_curtain hX (fun _ => k) tendsto_const_nhds tendsto_const_nhds _ _

lemma val_wire (hX : X.Warm) (t : ℝ) :
    (C.ghz X t t).val = (Track.wireAt X t).lat C :=
  h.val_oneTap hX tendsto_const_nhds _

lemma ghz_zero (X : Safe C.mood) : C.ghz X 0 0 = hallO C X := by
  by_cases hX : X.Warm
  · exact Zone.ext ((h.val_wire hX 0).trans (Track.lat_wire_zero ..))
  · rw [PriceSystem.ghz, ite_eq_right hX]

lemma flag_zero (X : Safe C.mood) (a : ∀ i, AddCommGroup (X i)) :
    C.flag X a 0 0 = hallO C X := by rw [C.flag_diag, h.ghz_zero]

lemma pack_ghz (hX : X.Warm) (hY : Y.Warm) (b t : ℝ) :
    C.ghz X b t ⊠ C.ghz Y b t = C.ghz (X ◇ Y) b t := by
  simpa only [C.flag_of_le _ _ (le_max_left b t), C.ghz_max] using
    h.pack_flag hX hY (fun _ => someAdd _) (fun _ => someAdd _) b (max b t)

lemma vol_ghz (hX : X.Warm) (b t : ℝ) : vol (C.ghz X b t) = 0 := by
  simpa only [C.flag_of_le _ _ (le_max_left b t), C.ghz_max] using
    h.vol_flag hX (fun _ => someAdd _) b (max b t)

lemma dist_ghz_sq (hX : X.Warm) {b t b' t' : ℝ} (k : b ≤ t) (k' : b' ≤ t') :
    dist (C.ghz X b t) (C.ghz X b' t') ^ 2 =
      X.rate / 2 * ((b - b') ^ 2 + (t - t') ^ 2) := by
  simpa only [C.flag_of_le _ _ k, C.flag_of_le _ _ k'] using
    h.dist_flag_sq hX (fun _ => someAdd _) b t b' t'

lemma balanced_flag (X : Safe C.mood) (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) :
    Circuit.Balanced (hallO C X) (C.flag X a b t) := by
  by_cases hX : X.Warm
  · rw [← h.flag_zero X a, Circuit.Balanced, h.pack_flag hX hX, h.pack_flag hX hX,
      h.dist_flag_sq (hX.pair hX), h.dist_flag_sq hX,
      (hX.hasRate.pair hX.hasRate).rate]
    ring
  · rw [PriceSystem.flag, ite_eq_right hX]

lemma balanced_ghz (X : Safe C.mood) (b t : ℝ) :
    Circuit.Balanced (hallO C X) (C.ghz X b t) := by
  simpa only [C.flag_of_le _ _ (le_max_left b t), C.ghz_max] using
    h.balanced_flag X (fun _ => someAdd _) b (max b t)

lemma decay_ghz (hX : X.Warm) (b t b' t' : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    call (C.ghz X b t) (C.ghz X b' t') s ≤
      let d := dist (C.ghz X b t) (C.ghz X b' t')
      2 * d * Real.exp (-s / d) := by
  simpa only [C.flag_of_le _ _ (le_max_left ..), C.ghz_max] using
    h.decay_flag hX (fun _ => someAdd _) b (max b t) b' (max b' t') hs

lemma wing_ghz (hX : X.Warm)
    {a : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (a i)) {b t : ℝ} (k : b ≤ t) :
    run (wing X h.armed hX F) (C.ghz X b t) = C.flag X a t b := by
  rw [← h.wing_flag hX F, C.flag_of_le _ _ k]

lemma unit_ctrl (hX : X.Warm) (hY : Y.Warm) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (g : X ◇ Y ⇝ X ◇ Y)
    (hf : AdmissibleGate.Tight C.mood g.mat) (hg : AdmissibleGate.Tight C.mood g.back)
    (hz : ∀ i (p q : X i × Y i), p.1 ≠ q.1 → g.mat i p q = 0) :
    run g (C.ghz X a c ⊠ C.ghz Y b b) = C.ghz X a c ⊠ C.ghz Y b b :=
  h.tap_ctrl (.ghz hX ha hb) (h.val_wire hY _) g hf hg hz

lemma hail (hX : X.Warm) (c : ∀ i, AddCommGroup (X i))
    {a b : ℝ} (k : a ≤ b) (p : I) (hp : (p:ℝ) ≤ 1/2) :
    CAT.chord (C.ghz X a a ⊠ C.ghz X b b)
      (run (shear X c) (C.ghz X a a ⊠ C.ghz X b b)) p =
    C.ghz X a (a + p * (b-a)) ⊠ C.flag X c b (b - p * (b-a)) := by
  rw [h.hale hX c k le_rfl p hp, sub_self, mul_zero, sub_zero]

lemma midpoint (hX : X.Warm) (c : ∀ i, AddCommGroup (X i))
    {a b : ℝ} (k : a ≤ b) :
    CAT.chord (C.ghz X a a ⊠ C.ghz X b b)
      (run (shear X c) (C.ghz X a a ⊠ C.ghz X b b)) CAT.halfTime =
    C.ghz X a ((a+b)/2) ⊠ C.flag X c b ((a+b)/2) := by
  rw [h.hail hX c k _ le_rfl, CAT.coe_halfTime]
  ring_nf

end FlagTemplateLaws
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
