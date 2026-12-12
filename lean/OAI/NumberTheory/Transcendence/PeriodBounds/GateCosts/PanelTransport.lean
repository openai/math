module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LiftedPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterUnits
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Passing panels

Price bills on jointly presented pages. Wire changes transport them.
For the fixed one-site gates and the Meter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ComplexGL Shear Filter Topology
open scoped Alphabet

section
variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] {m n : ℕ}

section
variable {X Y : Track F} {c : Cart m X} {d : Cart m Y} {x : F.room c.reel} {y : F.room d.reel}

/-- Exact bill for an operation, expressed via transport. -/
def Invoice (c : Cart m X) (x : F.room c.reel) (g : ∀ j, X j ⇝ X j) (r : ℝ) : Prop :=
  ∃ x', Transit c c g x x' ∧ dist x' x = r

namespace Invoice

variable {g : ∀ j, X j ⇝ X j} {k : ∀ j, Y j ⇝ Y j} {e : ∀ j, X j ⇝ Y j} {r s : ℝ}

lemma via {d : Cart n Y} {y : F.room d.reel} (p : Invoice c x g r)
    (t : Transit c d e x y)
    (hk : ∀ j, invG (e j) ⨟ g j ⨟ e j = k j) :
    Invoice d y k (Reel.shrink n / Reel.shrink m * r) := by
  obtain ⟨a,p,rfl⟩ := p
  obtain ⟨_,h⟩ := t.relaunch a
  exact ⟨_,(t.symm.trans (p.trans h)).same hk,h.dist t⟩

lemma across (p : Invoice c x g r) (t : Transit c d e x y)
    (hk : ∀ j, invG (e j) ⨟ g j ⨟ e j = k j) :
    Invoice d y k r := by
  simpa only [div_self (Reel.shrink_pos _).ne', one_mul] using p.via t hk

lemma nonneg (p : Invoice c x g r) : 0 ≤ r :=
  let ⟨_,_,h⟩ := p; dist_nonneg.trans h.le

lemma unique (p : Invoice c x g r) (q : Invoice c x g s) : r = s := by
  obtain ⟨a,p,rfl⟩ := p
  obtain ⟨b,q,rfl⟩ := q
  have eq := p.dist q
  rw [dist_self,mul_zero,dist_eq_zero] at eq
  exact eq ▸ rfl

lemma pair (p : Invoice c x g r) (q : Invoice d y k s) :
    Invoice (c.pair d) (x ⊠ y) (fun j => g j ⨷ k j) √(r^2 + s^2) := by
  obtain ⟨_,p,rfl⟩ := p
  obtain ⟨_,q,rfl⟩ := q
  exact ⟨_,p.pair q, by rw [← sq_pack,Real.sqrt_sq dist_nonneg]⟩

lemma glide_iff {v : FourierGates X} (hf : ∀ j, BoundedSurj (v j)) :
    Invoice c x (fun j => glide (v j)) r ↔ c.Usable v ∧ c.fee x v = r := by
  constructor
  · rintro ⟨a,t,h⟩
    obtain ⟨u,rfl⟩ := t.certify hf
    exact ⟨u,h⟩
  rintro ⟨u,h⟩
  exact ⟨_,Transit.act u x,h⟩

end Invoice
end

/-- State carried as one panel. -/
structure Panel (F : ThermalInput) [F.Policy] (m n : ℕ) (A : Type) [Finite A] [Nonempty A] where
  cart : RegisterList F m n A
  x : F.room cart.reel

variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

namespace Panel

section
variable [Finite A] [Finite B] [Finite C] {a : Panel F m n A} {b : Panel F m n B} {c : Panel F m n C}

abbrev pair (a : Panel F m n A) (b : Panel F m n B) : Panel F m n (A × B) :=
  ⟨a.cart.join b.cart,a.x ⊠ b.x⟩

lemma zip (a : Panel F m n A) (b : Panel F m n B) :
    Transit (a.cart.pair b.cart) (a.pair b).cart (fun _ => F.zipG n A B)
      (a.x ⊠ b.x) (a.pair b).x := .turn ..

def Link (a : Panel F m n A) (b : Panel F m n B) (e : A ≃ B) : Prop :=
  Transit a.cart b.cart (fun _ => F.mapG n e) a.x b.x

lemma link (a : Panel F m n A) : a.Link a (.refl _) :=
  (Transit.refl ..).same (fun _ => by focus_hatch; hatch!; intros; rfl)

variable {e : A ≃ B}

lemma Link.trans {f : B ≃ C} (h : a.Link b e) (k : b.Link c f) :
    a.Link c (e.trans f) :=
  (Transit.trans h k).same (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma Link.symm (h : a.Link b e) : b.Link a e.symm :=
  (Transit.symm h).same (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma Link.pair {D : Type} [Finite D] [Nonempty D] {d : Panel F m n D}
    {f : C ≃ D} (h : a.Link b e) (k : c.Link d f) :
    (a.pair c).Link (b.pair d) (.prodCongr e f) :=
  (((a.zip c).symm.trans (Transit.pair h k)).trans (b.zip d)).same
    (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma swap (a : Panel F m n A) (b : Panel F m n B) :
    (a.pair b).Link (b.pair a) (.prodComm ..) :=
  (((a.zip b).symm.trans (Transit.swap ..)).trans (b.zip a)).same
    (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma assoc (a : Panel F m n A) (b : Panel F m n B) (c : Panel F m n C) :
    ((a.pair b).pair c).Link (a.pair (b.pair c)) (.prodAssoc ..) :=
  ((((a.zip b).pair (.refl ..)).trans ((a.pair b).zip c)).symm.trans
    ((Transit.assoc ..).trans
      (((Transit.refl ..).pair (b.zip c)).trans (a.zip (b.pair c))))).same
    (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma middle (a : Panel F m n A) (b : Panel F m n B) (c : Panel F m n C) :
    (a.pair (b.pair c)).Link (b.pair (a.pair c))
      (((Equiv.prodAssoc ..).symm.trans (.prodCongr (.prodComm ..) (.refl _))).trans
        (.prodAssoc ..)) :=
  ((assoc ..).symm.trans ((swap ..).pair c.link)).trans (assoc ..)

lemma Link.same {f : A ≃ B} (h : a.Link b e) (eq : ∀ x, e x = f x) : a.Link b f :=
  Equiv.ext eq ▸ h

lemma grid {D : Type} [Finite D] [Nonempty D]
    (a : Panel F m n A) (b : Panel F m n B) (c : Panel F m n C) (d : Panel F m n D) :
    ((a.pair b).pair (c.pair d)).Link ((a.pair c).pair (b.pair d))
      (Equiv.prodProdProdComm ..) :=
  (((assoc ..).trans (a.link.pair (middle b c d))).trans (assoc ..).symm).same (fun _ => rfl)

end

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {a : Panel F m n A} {b : Panel F m n B} {g : ComplexGL A} {r : ℝ}

abbrev Slip (a : Panel F m n A) (g : ComplexGL A) (r : ℝ) :=
  Invoice a.cart a.x (fun _ => ride F n g) r

lemma Slip.one (a : Panel F m n A) : a.Slip 1 0 :=
  ⟨_,(Transit.refl ..).same (fun _ => (ride_one ..).symm),dist_self _⟩

lemma Slip.wire (p : a.Slip g r) {e : A ≃ B} (h : a.Link b e) :
    b.Slip (wire e g) r := by
  apply Invoice.across p h
  intro
  rw [ride_wire]
  rw [show invG (F.mapG n e) = F.mapG n e.symm by focus_hatch; hatch!; intros; rfl]

lemma Slip.pair (p : a.Slip g r) {k : ComplexGL B} {s : ℝ} (q : b.Slip k s) :
    (a.pair b).Slip (g.kronecker k) √(r^2 + s^2) :=
  (Invoice.pair p q).across (a.zip b) (fun _ => (ride_kron ..).symm)

lemma Slip.left (p : a.Slip g r) (b : Panel F m n B) :
    (a.pair b).Slip (g.kronecker 1) r := by
  have h := Slip.pair p (Slip.one b)
  rwa [zero_pow (by decide),add_zero,Real.sqrt_sq p.nonneg] at h

/-- Exponents in page units of k as chosen in the Meter interface. -/
def note (F : ThermalInput) {A : Type} [Fintype A] [DecidableEq A] (w : A → ℂ) : ComplexGL A :=
  wave fun x => F.k * w x

abbrev Stamp (a : Panel F m n A) (w : A → ℂ) := a.Slip (note F w)

lemma Stamp.pass {w : A → ℂ} (p : a.Stamp w r) {e : A ≃ B} (h : a.Link b e)
    {v : B → ℂ} (wv : ∀ x, w x = v (e x)) :
    b.Stamp v r := by
  have d : wire e (note F w) = note F v := by simp [note,wire_wave,wv, Function.comp_def]
  rw [Stamp,← d]
  exact Slip.wire p h

lemma Stamp.pair {w : A → ℂ} (p : a.Stamp w r) {v : B → ℂ} {s : ℝ} (q : b.Stamp v s) :
    (a.pair b).Stamp (fun x => w x.1 + v x.2) √(r^2 + s^2) := by
  simpa only [Stamp,note,mul_add,wave_kron] using Slip.pair p q

lemma Stamp.zero (a : Panel F m n A) : a.Stamp (fun _ => 0) 0 := by
  simp only [Stamp,note,mul_zero]
  rw [show wave (fun _ : A => 0) = 1 from wave_zero]
  exact Slip.one _

lemma Stamp.left {w : A → ℂ} (p : a.Stamp w r) (b : Panel F m n B) :
    (a.pair b).Stamp (fun x => w x.1) r := by
  simpa only [add_zero,zero_pow (by decide : 2 ≠ 0),Real.sqrt_sq p.nonneg] using
    p.pair (zero b)

omit [OriginalSpaceLaws] [Digit] [F.Policy] in
lemma drive_glide (g : A → ComplexGL B) (j) :
    glide (drive F n g j) =
      F.zipG n A B ⨟ ride F n (block g) ⨟ invG (F.zipG n A B) := send_ride F n g

omit [OriginalSpaceLaws] [Digit] [F.Policy] in
lemma drive_floats (g : A → ComplexGL B) (j) : BoundedSurj (drive F n g j) := by
  change BoundedSurj (send (X := F.page n A) F n (fun _ x i => g (x i)))
  rw [send_page F n (fun _ => g)]
  exact (floats_wind ..).wire _

lemma slip_block_iff (g : A → ComplexGL B) :
    (a.pair b).Slip (block g) r ↔
      (a.cart.pair b.cart).Usable (drive F n g) ∧
        (a.cart.pair b.cart).fee (a.x ⊠ b.x) (drive F n g) = r := by
  rw [← Invoice.glide_iff (drive_floats g)]
  exact ⟨fun h => h.across (a.zip b).symm (fun _ => by rw [invG_invG,drive_glide]),
    fun h => h.across (a.zip b) (fun _ => by rw [drive_glide]; circuit)⟩

lemma duet_iff (a : Panel F m n A) (b : Panel F m n B) (p : A → B → ℂ) :
    (a.pair b).Stamp (Function.uncurry p) r ↔
      (a.cart.pair b.cart).Usable (choir F A B n p) ∧
        (a.cart.pair b.cart).fee (a.x ⊠ b.x) (choir F A B n p) = r := by
  rw [choir,← slip_block_iff,block_wave]
  rfl

lemma Slip.free_iff (a : Panel F m n A) (g : ComplexGL A) :
    a.Slip g 0 ↔ Transit a.cart a.cart (fun _ => ride F n g) a.x a.x := by
  simp [Slip,Invoice]

lemma Link.perm_iff (a : Panel F m n A) (e : Equiv.Perm A) :
    a.Link a e ↔ a.Slip (perm e) 0 := by
  rw [Slip.free_iff,ride_perm,Link]

variable [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

lemma ice_uni {u} (ia : Ice a.cart a.x u) (h : Uni g) : a.Slip g 0 := by
  obtain ⟨w,z⟩ := ia.price.unitary (fun _ => wind F n (fun _ => g))
    (fun _ _ => uni_spread (fun _ => h))
  exact (Invoice.glide_iff w.1).mpr ⟨w,z.antisymm dist_nonneg⟩

lemma ice_perm {u} (ia : Ice a.cart a.x u) (e : Equiv.Perm A) : a.Link a e :=
  (Link.perm_iff ..).mpr (ice_uni ia (.perm e))

lemma duet_extend (a : Panel F m n A) (b : Panel F m n B) (c : Panel F m n Bit)
    {u : ℝ} (ib : Ice b.cart b.x u) (ic : Ice c.cart c.x u)
    (z : A → ℂ) {w : B → ℂ} (s : CuspComparison.EvenList w)
    (p : (a.pair b).Stamp (Function.uncurry (CuspComparison.tone z w)) r) :
    (a.pair (b.pair c)).Stamp (Function.uncurry (CuspComparison.tone z (duo w))) r := by
  obtain ⟨e,h⟩ := pairs s
  have ie : (b.pair c).Link (b.pair c) e :=
    ice_perm ((scale F B).join _ _ _ _ _ u ib ic) e
  refine (p.left c).pass ((a.assoc b c).trans (a.link.pair ie.symm)) ?_
  rintro ⟨⟨x,y⟩,i⟩
  change z x * w y = z x * duo w (e.symm (y,i))
  rw [← h,e.apply_symm_apply]

end Panel

variable {u : ℝ} [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
variable [PreservesMeans] [F.MatchedTemperature]

section
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

section
omit [OriginalSpaceLaws] [Digit] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [PreservesMeans]

lemma ceiling_drive (g : A → ComplexGL B) :
    Ceiling (drive F n g) m (√(2^n) * sd (pitch (block g)) / F.unit m) := by
  have t j : Tendsto (drift (drive F n g j)) F.b.U (𝓝 (√(2^n) * sd (pitch (block g)))) := by
    change Tendsto (drift (send (X := F.page n A) F n (fun _ x i => g (x i)))) _ _
    rw [send_page F n (fun _ => g),drift_wire]
    rw [funext (drift_wind_raw_step F n ThermalInput.MatchedTemperature.charge _)]
    exact tendsto_const_nhds
  exact .constant (fun j => light_of_tendsto (t j))
    (fun j => by rw [peak,(t j).limUnder_eq])

omit [DecidableEq A] in
lemma ceiling_choir (p : A → B → ℂ) :
    Ceiling (choir F A B n p) m (√2 * rmsRe p * tilt F m n) :=
  .constant (fun _ => song_light F n p) (fun _ => by
    rw [tilt, ← mul_div_assoc,mul_comm _ (F.unit n)]
    exact div_le_div_of_nonneg_right (song_peak_le F n p) (F.unit_pos m).le)

end

variable {c : RegisterList F m n A} {d : RegisterList F m n B} {x : F.room c.reel} {y : F.room d.reel}

omit [F.MatchedTemperature] [DecidableEq A] in
lemma Up.test {K : Type} {s : A → K} (t : Up c x fun _ a => Shows u a (stackKey F n s))
    (iy : Ice d y u) {g : A → ComplexGL B} (hg : Refines s g) {r : ℝ}
    (h : Ceiling (drive F n g) m r) :
    (c.pair d).Deal (x ⊠ y) (drive F n g) r :=
  (t.spout iy).matched (fun _ i v => spread F n i fun j => g (v j))
    (fun _ i _ _ e => congrArg (spread F n i) (funext fun j => hg (congrFun e j))) r h

lemma TapUp.test (t : TapUp c x u) (iy : Ice d y u) (g : A → ComplexGL B) :
    (c.pair d).Deal (x ⊠ y) (drive F n g) (√(2^n) * sd (pitch (block g)) / F.unit m) :=
  (t.shows (fun _ => stackKey F n g)).test iy (.refl _) (ceiling_drive g)

variable (F) (A B)

section

omit [OriginalSpaceLaws] [Digit] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [PreservesMeans] [F.MatchedTemperature]

omit [DecidableEq A] [DecidableEq B] in
lemma nextPair_zip :
    nextPair F A B n =
      F.zipG n A B ⨷ F.zipG n A B ⨟ F.nextG n _ ⨟ invG (F.zipG (n+1) A B) := by
  -- Unzip using inverse, judgemental on wires.
  apply reflect_invG
  focus_hatch; hatch!; intros; rfl

lemma nextPair_drive (n : ℕ) (g : A → ComplexGL B) (j) :
    let r (i) := glide (drive F i g j)
    nextPair F A B n ⨟ r (n+1) = r n ⨷ r n ⨟ nextPair F A B n := by
  simp only [Panel.drive_glide,nextPair_zip]
  rw [ride_next]
  circuit

end

section
variable [F.Admit A] [F.Admit B]

lemma liftedGateBounds (g : A → ComplexGL B) : LiftedGateBounds F A B g := by
  let c := optic F A B
  have u (n) : (c n).Usable (drive F n g) :=
    (TapUp.test ((scale F A).beam n 0) ((scale F B).snow n 0) g).usable
  have gh (n) (j) : F.hatch ((c n).cog (drive F n g)) j = glide (drive F n g j) := by
    rw [(u n).lineup]
    change invG (idG ⨷ idG) ⨟ _ ⨟ idG ⨷ idG = _
    circuit
  have adv (n) :
      Reel.advance (c n).birth (c n).birth ((c n).cog (drive F n g)) =
        (c (n+1)).cog (drive F (n+1) g) := by
    apply WireLimit.Arrow.ext
    intro j
    let w := F.hatch ((c n).cog (drive F n g)) j
    change invG (nextPair F A B n) ⨟ w ⨷ w ⨟ nextPair F A B n =
      F.hatch ((c (n+1)).cog _) j
    unfold w
    rw [gh, gh, ← nextPair_drive]
    circuit
  refine ⟨u,adv, fun n => ?_⟩
  change (c n).act _ = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cart.act, ← adv, Reel.perform_advance]
    exact ih

end

lemma controlledGateLaws : ControlledGateLaws F A B where
  nextPair_drive := nextPair_drive F A B
  high g := liftedGateBounds F A B g
  run _ := Panel.drive_glide
  next _ _ := by dsimp only; rw [ride_next]; circuit
  cost _ _ := ceiling_drive
  song _ _ := ceiling_choir
  test _ _ _ _ _ _ _ := TapUp.test
  pairs m n c d e x y h u iy ih w s z usable := by
    let p : Panel F m n A := ⟨c,x⟩
    let q : Panel F m n B := ⟨d,y⟩
    let r : Panel F m n Bit := ⟨e,h⟩
    exact (p.duet_iff (q.pair r) _).mp (p.duet_extend q r iy ih z s
      ((p.duet_iff q _).mpr ⟨usable,rfl⟩))

end

end

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (A : Type) [Alphabet A] [OldUnits]

lemma chair_load (n : ℕ) {K : Type} (f : A → K) (l u : ℝ) (h : l ≤ u) :
    (black F n A).Load (fun j => F.meter n f (F.bottom j) l u) (chair F A l u f) :=
  Cart.load_ofReel (OldUnits.paint F F.R.toRecord n f h) _

lemma lit_scale : ReadingScaleBounds F A where
  taps _ _ _ _ _ _ _ _ h rd :=
    ⟨Up.mono rd (fun _ _ r => ⟨r.shows h,r.tap h⟩),Up.mono rd (fun _ _ r => r.tap h)⟩
  readLoad := chair_load F A
  reads _ _ _ _ _ h :=
    ⟨_, chair_load F A _ _ _ _ h,(F.bottom_le _).mono fun _ b => reads_meter b h _⟩
  late _ _ _ _ _ _ _ h :=
    ⟨_, Cart.load_delay _ (OldUnits.paint F F.R.toRecord _ _ h),
      (F.bottom_le _).mono fun _ b => reads_meter b h _⟩

end

theorem paths [PreservesMeans] [OldUnits] : Paths where
  prices F := {
    tilt_birth := tilt_birth F
    fourierGateBounds := fourierGateBounds F
    melt := fun _ _ _ _ => ⟨melt_price ..,lit_scale ..⟩
    ice := scale F
    controlledGateLaws := by intros; apply controlledGateLaws
  }
  tiny R {b B} hb hB := by
    obtain ⟨r,C,_,p,m,d⟩ := melodies.decay R hb zero_lt_one hB
    refine ⟨r,C,p,m,?_⟩
    rintro _ _ F _ _ _ m n Q _ _ _ l u a hl hu ha X c e x y warm ⟨_,h,t⟩ i w hw s z hz
    have b (j : F.J) {v : Dome F.C F.Bin (X j)} (tv : DigitWindows l v) :=
      (d F n Q hl hu tv).tiny a ha (w j) (hw j) (s j)
        (fun n => z ⟨j,n⟩) (fun _ => hz _)
    apply (h.pair i.2).deal (fun j => (b j (.bulb (warm j) le_rfl le_rfl)).floats)
    filter_upwards [t] with j tj
    rw [tilt, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (b j tj).le (F.unit_pos _).le

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
