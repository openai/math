/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteGates
import all OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FractionalShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.HigherShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.FiniteTemperature
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.BundleGrade
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeterBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallError

-- for frac and distant reuse via Golf

/-!
# Higher-coordinate proof

Adapts pieces of D (Gaze for controls), MetricCompletion
(Datum for ray), CuspComparison (Shift for distant-ray limits and fee
argument; Pass for robustness),
GateCosts (Cooled reading controls & agreement,
Accounting), all credits as there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
namespace Viewfinder
open GateCosts TemperatureCalibration Compression
open scoped Alphabet

/-! ## Limit coordinates -/

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  {n : ℕ} {X : Type} [Alphabet X] (c : Slide F n X)

abbrev take (l : ℝ) (s : ℝ≥0) (j : F.J) :=
  F.skein.sample (c j) (F.k * F.bottom j) (F.k * l) (F.k * (l+s))

variable [FiniteCalibration.{1}]

lemma findRate (j : F.J) : ∃ r, Rate (c j) r :=
  (audit F.skein (F.sites n) X).rate _

def plateSq (X : Type) (r l s k t : ℝ) :=
  (l+s-(k+t))^2 * r + (l-k)^2 * (width X-r)

lemma frame : ∃ r : ℝ, 0 ≤ r ∧ ∀ l s k t,
    Tendsto (fun j => (dist (take c l s j) (take c k t j) / F.unit n)^2)
      F.u (𝓝 (plateSq X r l s k t)) := by
  choose p h using findRate c
  have hB : 0 < (F.sites n).v := show (0:ℝ) < 2^n by positivity
  have bounded : Set.Icc 0 (width X) ∈ F.u.map p := by
    refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun j => ⟨?_, ?_⟩)
    · exact nonneg_of_mul_nonneg_right (key_cal (h j)).rate.nonneg hB
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (tail_cal (h j)).rate.nonneg hB)
  obtain ⟨r,hr,hp⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr bounded)
  change Tendsto p F.u (𝓝 r) at hp
  refine ⟨r,hr.1,fun l s k t => ?_⟩
  refine ((hp.const_mul _).add ((tendsto_const_nhds.sub hp).const_mul _)).congr' ?_
  filter_upwards [F.bottom_le l, F.bottom_le k] with j hl hk
  unfold take
  erw [div_pow, dist_sample_exact F.skein (h j) (h j) (fun _ => .refl _) (F.k_mono hl)
      (F.k_mono (le_add_of_nonneg_right s.2)) (F.k_mono hk) (F.k_mono (le_add_of_nonneg_right t.2))]
  rw [eq_div_iff (pow_ne_zero _ (F.unit_pos n).ne'), F.unit_sq,
    show (F.sites n).v = 2^n from rfl, sub_self, mul_zero, add_zero,
    ← mul_sub F.k, ← mul_sub F.k, mul_pow, mul_pow]
  exact (show ∀ a b u v r w : ℝ,
    (a*r+b*w)*(u*v/2) = u/2 * (v*a*r+v*b*w) from by intros; ring)
    ((l+s-(k+t))^2) ((l-k)^2) (2^n) (F.k^2) (p j) (width X-p j)

lemma start (l : ℝ) :
    ∀ᶠ j in (F.u : Filter F.J), take c l 0 j = F.flask n X (F.bottom j) l := by
  filter_upwards [F.bottom_le l] with j h
  obtain ⟨r,hr⟩ := findRate c j
  unfold take
  rw [NNReal.coe_zero, add_zero]
  exact sample_diag F.skein hr (F.k_mono h)

lemma develop (l : ℝ) (s : ℝ≥0) :
    ∃ x : F.room (F.old X), F.Paint n (take c l s) x := by
  obtain ⟨_,_,h⟩ := frame c
  obtain ⟨R,hR⟩ := (h l s 0 0).isBoundedUnder_le
  refine ThermalInput.paint_exists (Nat.zero_le n) (√R * F.unit n) ?_
  filter_upwards [hR, start c 0] with j hj ej
  refine (div_le_iff₀ (F.unit_pos n)).mp (Real.le_sqrt_of_sq_le ?_)
  change (dist (take c l s j) (take c 0 0 j) / F.unit n)^2 ≤ R at hj
  rw [ej] at hj
  exact hj

public lemma shots (l : ℝ) : ∃! r, Shot c l r := by
  choose x hx using develop c l
  obtain ⟨r,hr,h⟩ := frame c
  refine ⟨⟨x,√r,?_⟩, hx, fun _ h' => Ray.ext (fun s => (h' s).unique (hx s))⟩
  intro s t
  have g := tendsto_nhds_unique (((hx s).dist (hx t)).pow 2) (h l s l t)
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), g, plateSq, NNReal.dist_eq,
    mul_pow, Real.sq_sqrt hr, sq_abs]
  ring

variable {c} {l k : ℝ} {r r' : Ray (F.room (F.old X))}

public lemma anchor (h : Shot c l r) : r 0 = F.beam X l :=
  ((h 0).congr (start c l)).unique (F.paint_beam X n l)

public lemma nearby (h : Shot c l r) (g : Shot c k r') (s : ℝ≥0) :
    dist (r s) (r' s) = dist (r 0) (r' 0) := by
  obtain ⟨_,_,w⟩ := frame c
  have d t := tendsto_nhds_unique (((h t).dist (g t)).pow 2) (w l t k t)
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, d, d]
  simp only [plateSq, add_sub_add_right_eq_sub]

public lemma parallel (h : Shot c l r) (s : ℝ≥0) :
    r s ∈ (F.beamLine X).parallel := by
  let b := F.beamLine X
  obtain ⟨p,_,w⟩ := frame c
  have d (t : ℝ) : dist (r s) (b t)^2 = plateSq X p l s t 0 := by
    obtain ⟨q,g⟩ := (shots c t).exists
    rw [show b t = q 0 from (anchor g).symm]
    simpa only [NNReal.coe_zero] using tendsto_nhds_unique (((h s).dist (g 0)).pow 2) (w l s t 0)
  let a := b.pos.bus (r s) + b.neg.bus (r s)
  change a = 0
  apply le_antisymm _ (b.bus_add_nonneg _)
  by_contra! pos
  obtain ⟨t,ht⟩ := exists_nat_gt (plateSq X p l s 0 0 / a)
  have bound (u : ℝ≥0) : (u : ℝ) * a ≤ plateSq X p l s 0 0 := by
    have g := add_le_add (b.pos.dist_sq_lower (r s) u) (b.neg.dist_sq_lower (r s) u)
    rw [Line.pos_apply, Line.neg_apply, d, d, Line.pos_speed, Line.neg_speed,
      mul_pow, show b.speed^2 = width X from Real.sq_sqrt (width_nonneg X)] at g
    unfold plateSq at *
    unfold a
    linear_combination g / 2
  exact (div_lt_iff₀ pos).mp ht |>.not_ge (by simpa using bound t)

lemma lit (h : Shot c l r) (s : ℝ≥0) :
    TapUp (black F n X) (r s) l := by
  refine ⟨_, Cart.load_ofReel (h s) _, (F.bottom_le l).mono fun j hj => ?_⟩
  obtain ⟨_,q⟩ := findRate c j
  exact Lit.perm (out (c j)) (.pack
    (.bulb ((key_cal q).neat.warm F.allows_digit) hj (le_add_of_nonneg_right s.2))
    (.bulb ((tail_cal q).neat.warm F.allows_digit) hj le_rfl))

lemma record (h : Shot c l r) (s : ℝ≥0) {Y : Type} {f : X → Y} (hf : Records c f) :
    Up (black F n X) (r s) (fun _ a => Shows (l+s) a (stackKey F n f)) := by
  refine ⟨_, Cart.load_ofReel (h s) _, ?_⟩
  filter_upwards [hf, F.bottom_le (l+s)] with j gj hj
  obtain ⟨_,q⟩ := findRate c j
  exact ⟨Key (c j), TemperatureCalibration.Tail (c j), out (c j), bulb _ _ _, bulb _ (F.bottom j) l,
    Lit.bulb ((key_cal q).neat.warm F.allows_digit) hj le_rfl,
    trivial,rfl,gj⟩

open OAI.NumberTheory.Transcendence.Schanuel

lemma rescue {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (c : Slide F n X) (f : X → Y) (s : ℝ≥0) (j : F.J) (hj : F.bottom j ≤ l) :
    let z := run (F.zipG n X Y) (take c l s j ⊠ F.flask n Y (F.bottom j) l)
    run (F.mapG n (shear f)) z = z := by
  obtain ⟨_,rate⟩ := findRate c j
  let A := Key (c j)
  let B := TemperatureCalibration.Tail (c j)
  let D := F.page n Y
  let cool := F.k * l
  let hot := F.k * (l+s)
  let b := F.k * F.bottom j
  let gate : A ◇ B ◇ D ⇝ F.page n (X × Y) :=
    invG assocG ⨟ (AdmissibleGate.perm (out (c j)) ⨷ idG) ⨟ F.zipG n X Y
  let wig (i : F.ι) (a : A i) : Equiv.Perm (B i × D i) :=
    byKey fun u =>
      show Equiv.Perm (GateCosts.Site F n i → Y) from
        Equiv.subRight (f ∘ out (c j) i (a,u))
  let g : A ◇ B ◇ D ⇝ A ◇ B ◇ D := AdmissibleGate.perm fun i => byKey (wig i)
  have push : gate ⨟ F.mapG n (shear f) = g ⨟ gate := by
    focus_hatch
    hatch!
    rintro i ⟨a,u,d⟩
    rfl
  intro z
  have nb : B.Neat := (tail_cal rate).neat
  have nd : D.Neat := (F.sites n).neat_row Y
  have bc : b ≤ cool := F.k_mono hj
  let p := F.skein.heat A b hot ⊠ F.skein.heat (B ◇ D) b cool
  have expressed : z = run gate p := by
    unfold gate p
    rw [← F.skein.pack_heat nb nd bc, run_seq, run_seq, run_inv_assoc, run_par, run_id]
    rfl
  have ctrl : run g p = p :=
    F.skein.ctrl_heat (key_cal rate).neat (nb.pair nd) wig bc
      (F.k_mono (le_add_of_nonneg_right s.2))
  rw [expressed, ← run_seq, push, run_seq, ctrl]

lemma cooler (h : Shot c l r) (s : ℝ≥0) : LowerHere (r s) l := by
  obtain ⟨a,e⟩ := F.R.seekable (parallel h s)
  refine ⟨a,e,?_⟩
  intro Y _ _ f
  apply F.R.embed_injective
  rw [F.R.embed_run,F.R.embed_pack,F.R.embed_anchor,e]
  have zipped := ((h s).pack (F.paint_beam Y n l)).act
    (g := F.oldZip X Y) Reel.strict_ok (Nat.zero_le n)
  exact (zipped.act (g := F.oldMap (shear f)) Reel.strict_ok (Nat.zero_le n)).eq zipped
    ((F.bottom_le l).mono fun j hj => rescue c f s j hj)

/-! ## Flow -/

def span (s : ℝ≥0) (i : ℕ) : ℝ≥0 := (i+1)*s

omit [OriginalSpaceLaws] [Digit] [FiniteCalibration.{1}] in
lemma portion (s : ℝ≥0) (i : ℕ) : (frac i:ℝ) * (span s i:ℝ) = s := by
  simp [frac, span]
  field_simp

omit [OriginalSpaceLaws] [Digit] [FiniteCalibration.{1}] in
lemma nearbyLimit {Y : Type*} [MetricSpace Y] [Space Y] [CompleteSpace Y]
    (s : ℝ≥0) (x : Y) (r : Ray Y) (y : ℕ → Y) (C : ℝ)
    (e : ∀ i, dist (y i) (r (span s i)) = C) :
    Tendsto (fun i => chord x (y i) (frac i)) atTop (𝓝 (r.flow s x)) := by
  have z : Tendsto (fun i => (frac i:ℝ) * (C + dist (r 0) x)) atTop (𝓝 0) := by
    simpa using frac_lim.mul_const (C + dist (r 0) x)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) z
  rw [mul_add, ← e i]
  exact (dist_triangle ..).trans (add_le_add (dist_chord_tip ..)
    (Flow.chord_dist r x _ s _ (portion s i)))

/- For Golf (Shift). -/
omit [OriginalSpaceLaws] [Digit] [FiniteCalibration.{1}] in
lemma distantViaNearby : type_of% (@CuspComparison.distant) := by
  intro _ A X S _ l a f s
  apply nearbyLimit _ _ _ _ (dist l 0 * √(width X))
  intro i
  rw [reread,add_sub_cancel_left, ← show (span s i:ℝ) = (i+1:ℝ)*s by simp [span]]
  change dist (A.shift ((A.readRay f) (span s i)) l) _ = _
  simpa only [shift_zero] using A.dist_shift_time ((A.readRay f) (span s i)) l 0

variable (s : ℝ≥0) (x : F.room (F.old X))

lemma distant (h : Shot c l r) (g : Shot c k r') :
    Tendsto (fun i => chord x (r' (span s i)) (frac i)) atTop (𝓝 (r.flow s x)) := by
  exact nearbyLimit _ _ _ _ _ fun _ => nearby g h _

lemma stays (h : Shot c l r) (p : x ∈ (F.beamLine X).parallel) :
    r.flow s x ∈ (F.beamLine X).parallel :=
  (F.beamLine X).isClosed_parallel.mem_of_tendsto (distant s x h h) (.of_forall fun _ =>
    (F.beamLine X).geoconvex_parallel p (parallel h _) _)

lemma lower [Arena.Facts] (h : Shot c l r) (p : LowerHere x k) :
    LowerHere (r.flow s x) k := by
  obtain ⟨q,g⟩ := (shots c k).exists
  suffices r.flow s x ∈ F.R.embed '' {a | Lower k a} by
    obtain ⟨a,d,e⟩ := this
    exact ⟨a,e,d⟩
  apply (F.R.isometry_embed.isClosedEmbedding.isClosedMap _ (isClosed_lower k)).mem_of_tendsto
    (distant s x h g)
  refine .of_forall fun i => ?_
  obtain ⟨a,rfl,d⟩ := p
  obtain ⟨b,e,w⟩ := cooler g (span s i)
  exact ⟨_, d.chord w (frac i), by rw [F.R.isometry_embed.map_chord, e]⟩

variable {Y : Track F} (d : Cart n Y)

lemma fade (h : Shot c l r) (g : Shot c k r')
    (y : ℝ≥0 → F.room d.reel) (yc : ∀ i, chord (y 0) (y (span s i)) (frac i) = y s)
    (w : FourierGates (fun j => F.page n X ◇ Y j)) {b : ℝ} :
    let a := (black F n X).pair d
    (∀ t, a.Deal (r' t ⊠ y t) w b) →
    a.Usable w ∧ a.fee (r.flow s x ⊠ y s) w ≤ a.fee (x ⊠ y 0) w := by
  intro a lim
  refine ⟨(lim 0).usable, ?_⟩
  have iso : Isometry (a.act w) := Isometry.of_dist_eq (Cart.dist_act w)
  have c₁ : Continuous (fun z => a.fee z w) := iso.continuous.dist continuous_id'
  have c₂ : Continuous (fun z : F.room (F.old X) => a.fee (z ⊠ y s) w) :=
    c₁.comp (continuous_pack.comp (continuous_id'.prodMk continuous_const))
  let f := a.fee (x ⊠ y 0) w
  have tending : Tendsto (fun i => (1-(frac i:ℝ)) * f + frac i * b) atTop (𝓝 f) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub frac_lim |>.mul_const f).add (frac_lim.mul_const b)
  refine le_of_tendsto_of_tendsto' ((c₂.tendsto _).comp (distant s x h g)) tending (fun i => ?_)
  simp only [Function.comp_apply]
  rw [← yc i, ← chord_pack, Cart.fee, iso.map_chord]
  exact (dist_chord_le ..).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lim _).le (frac i).property.1))

variable (P : Prices F)
include P

lemma side (h : Shot c l r) (y : F.room d.reel) (ice : Ice d y k)
    (blocks : ∀ j i, F.page n X i → ComplexGL (Y j i)) (b : ℝ) :
    let a := (black F n X).pair d
    let w : FourierGates (fun j => F.page n X ◇ Y j) := fun j => Tube.blocks (blocks j)
    GateCosts.Ceiling w n b → a.Usable w ∧ a.fee (r.flow s x ⊠ y) w ≤ a.fee (x ⊠ y) w := by
  intro a w ceiling
  obtain ⟨q,g⟩ := (shots c k).exists
  refine fade s x d h g (fun _ => y) (by simp) w (b := b) (fun t => ?_)
  have id := P.fourierGateBounds.showId _ _ _ (lit g t)
  exact (P.fourierGateBounds.matched _ _ _ _ id _ _ ice).matched blocks
    (fun _ i _ _ he => congrArg (blocks _ i) he) b ceiling

public lemma pan [Fintype X] (h : Shot c l r) (u : ℝ)
    {Q : Type} [Fintype Q] [Nonempty Q] [F.Admit Q] [DecidableEq Q]
    {Z : Type} {f : X → Z} (hf : Records c f)
    (g : F.J → Spot F n → X → ComplexGL Q) (hg : ∀ j i, Refines f (g j i)) {b : ℝ} :
    let w := fun j => mail (localize (g j))
    let a := optic F X Q n
    GateCosts.Ceiling w n b → a.Usable w ∧
    a.fee (r.flow s x ⊠ frost F Q (u+s)) w ≤ a.fee (x ⊠ frost F Q u) w := by
  intro w a bound
  let blocks j i (v : F.page n X i) := spread F n i fun k => g j ⟨i,k⟩ (v k)
  have dep : ∀ j, Through (Same (stackKey F n f)) (blocks j) := by
    intro j i v v' hv
    apply congrArg (spread F n i)
    funext k
    exact hg j _ (congrFun hv k)
  obtain ⟨q,hq⟩ := (shots c u).exists
  let y (t : ℝ≥0) := frost F Q (u+t)
  have yc i : chord (y 0) (y (span s i)) (frac i) = y s := by
    unfold y frost
    rw [tile_chord F Q le_rfl le_rfl, NNReal.coe_zero, add_zero,
      mul_add, portion, ← add_assoc, ← add_mul, sub_add_cancel, one_mul]
  rw [show frost F Q u = y 0 by simp [y]]
  exact fade s x (white F n Q) h hq y yc w fun t =>
    (P.fourierGateBounds.matched _ _ _ _ (record hq t hf) _ _ ((P.ice Q).snow n _)).matched blocks dep _ bound

lemma phases (h : Shot c l r) (u : ℝ)
    {Q : Type} [Finite Q] [Nonempty Q] [F.Admit Q] (p : X → Q → ℂ) :
    flash F p u (r.flow s x) ≤ flash F p u x ∧
      ∀ {Z : Type} {f : X → Z}, Records c f → Refines f p →
      flash F p (u+s) (r.flow s x) ≤ flash F p u x := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Q
  let d := white F n Q
  let a := optic F X Q n
  let g (v) : ComplexGL Q := OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.wave fun q => F.k * p v q
  let blocks (_ : F.J) (i : F.ι) (v : F.page n X i) := spread F n i (g ∘ v)
  let w := drive F n g
  have bd : GateCosts.Ceiling w n _ := (P.controlledGateLaws X Q).cost n n g
  have ice := (P.ice Q).snow n
  have same t x' : flash F p t x' = a.fee (x' ⊠ frost F Q t) w :=
    congrArg (fun A => dist (A (x' ⊠ frost F Q t)) (x' ⊠ frost F Q t))
      (((P.controlledGateLaws X Q).high g).act n).symm
  constructor
  · rw [same, same]
    exact (side s x d P h _ (ice u) blocks _ bd).2
  · intro Z f hf hp
    rw [same, same]
    exact (pan s x P h u hf (fun _ _ => g) (fun _ _ _ _ e => by unfold g; rw [hp e]) bd).2

omit P

include P in
lemma films [Arena.Facts] : ModelSequence F n X where
  panorama c := {
    shots := shots c
    anchor h s := ⟨anchor h, parallel h s, lit h s⟩
    same h g s x := tendsto_nhds_unique (distant s x h g) (distant s x g g)
    records h s _ _ hf := record h s hf
    stays h s x := stays s x h
    lower h s x _ := lower s x h
    still h s x u := by intros; exact (phases s x P h u _).1
    rise h s x u := by
      intro _ _ _ _ _ _ hf p hp
      exact (phases s x P h u p).2 hf hp
    side h s x _ _ d y i := side s x d P h y i }
  grouped m _ _ _ e g := by
    refine ⟨fun h s => (h s).congr (.of_forall fun j =>
      (sample_run F.skein (F.sites n) (book (F.sites m) g) e ..).symm), ?_⟩
    intro Y f hf
    obtain ⟨d,hd⟩ := (recovers_iff _).mp (code_book (F.sites m) g).recovers
    refine .of_forall fun j => ⟨fun i a => stackKey F n f i (e i
        (Function.invFun (stackKey F m g i) (d i a))),
      (hd.perm (fun i => (e i).symm)).mono fun i x h => ?_⟩
    obtain ⟨z,rfl⟩ := (e i).surjective x
    apply hf i
    have hz : stackKey F m g i z =
        d i ((fromStatistic F n X m e g j i).key (e i z)) :=
      (congrArg (stackKey F m g i) ((e i).symm_apply_apply z).symm).trans h
    rw [← hz]
    symm; apply Function.apply_invFun_apply
  standard f := by
    refine ⟨fun s => ?_, .of_forall fun _ =>
      (recovers_iff _).mp (code_book (F.sites n) f).recovers⟩
    simp only [zero_add]
    exact F.R.paint_read_of_nonneg n f s.2

omit [FiniteCalibration.{1}] in
lemma tapFlash (y : F.room (F.old X)) (u : ℝ)
    {Q : Type} [Finite Q] [Nonempty Q] [F.Admit Q] (p : X → Q → ℂ) :
    0 ≤ flash F p u y ∧ flash F p u y ≤ flash F p u x + 2 * dist x y := by
  unfold flash Cart.fee
  simp only
  refine ⟨dist_nonneg,(dist_triangle4_left ..).trans (add_le_add le_rfl ?_)⟩
  rw [Cart.dist_act, dist_pack_right, two_mul]

end Viewfinder

public theorem higherShift_holds (paid : GateCosts.Paths) [TemperatureCalibration.FiniteCalibration.{1}] [Arena.Facts] :
    Camera where
  robust := by
    intro _ _ _ U G _ _ _ _ _ _ _ _ p u x y _ d fee
    exact faint_of_bound (faint_add fee (faint_mul 2 d))
      (.of_forall fun _ => Viewfinder.tapFlash ..)
  films := by
    intro _ _ F _ _ _ _ _ _
    exact Viewfinder.films (paid.prices F)

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
