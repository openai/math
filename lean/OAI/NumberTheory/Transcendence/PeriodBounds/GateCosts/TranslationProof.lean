module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.FourierTranslation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCrossing
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.CrossingTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallError
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FrequencyEstimates
import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ProductBound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Separation

/-!
# From Fourier inversion through a joint to classical translation

Reuses earlier proofs (adaptations in particular from CuspComparison.Median,
GateCosts.Lever, CuspComparison.Scan).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

namespace Trolley
open CuspComparison Arena

lemma fits {N : ℕ} {Q : Type} {m : Q → ℤ} (e : Equiv.Perm Q)
    (h : ∀ q, m (e q) = -m q) (b : ∀ q k, 0 < k →
      ‖freq k (m q)‖ ≤ Real.pi * N / k) : Fits N m where
  sym w := ⟨e, by simp [h]⟩
  test k hk := ⟨⟨e, by simp [h, freq, neg_div]⟩, fun _ => b _ k hk⟩

def sign (b : Bool) {A : Type} [Neg A] (a : A) := if b then -a else a

section
variable {N : ℕ} [NeZero N]

def repr (s : ZMod N × Bool) : ℤ :=
  sign s.2 (sign s.2 s.1).valMinAbs

lemma repr_iff (q : ZMod N) (b) (z : ℤ) :
    repr (q,b) = z ↔ (z : ZMod N) = q ∧ z ∈ side N b := by
  cases b
  · simp [repr, sign, ZMod.valMinAbs_spec, side, eq_comm (a := q), mul_comm]
  · simp [repr, sign, neg_eq_iff_eq_neg, ZMod.valMinAbs_spec, side]
    rw [eq_comm (a := q)]
    exact and_congr_right fun _ => by omega

lemma freq_bound (q : ZMod N) (b : Bool) {k : ℝ} (hk : 0 < k) :
    ‖freq k (repr (q,b))‖ ≤ Real.pi * N / k := by
  have h := ((repr_iff q b _).mp rfl).2
  exact central_freq (by cases b <;> simp [side] at h <;> omega) hk

end

lemma lists : Lists where
  single h := by
    intro N
    obtain ⟨b, c⟩ := central h
    choose m hm inv using fun q : ZMod N => b.surjOn (Set.mem_univ q)
    refine ⟨m, fits (Equiv.neg _) ?_ (fun q k hk => ((c _ (hm q)).2 k hk).1),
      fun _ => ⟨hm _,inv _⟩⟩
    intro q
    apply b.injOn (hm _) (c _ (hm q)).1
    simp [inv]
  double N _ := by
    refine ⟨repr, fits ((Equiv.neg _).prodCongr (Equiv.swap true false)) ?_
      (fun s _ => freq_bound s.1 s.2), fun qb => ((repr_iff qb.1 qb.2 _).mp rfl).1, ?_⟩
    · rintro ⟨q, _|_⟩ <;> simp [repr,sign]
    · intro b
      ext z
      simp [repr_iff]

lemma notes : Notes where
  atRoot {N} _ j q {m} r {k} hk := by
    have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [root, ← Complex.exp_int_mul]
    constructor
    · apply congrArg
      rw [fraction, freq]
      push_cast
      field_simp
    · refine Eq.trans (b := ZMod.stdAddChar (j*q)) ?_ ?_
      · rw [← show ((((j.val : ℤ)*m : ℤ) : ZMod N)) = j*q by simp [r],
          ZMod.stdAddChar_coe]
        apply congrArg
        ring
      · rw [← show ((((j.val : ℤ)*q.val : ℤ) : ZMod N)) = j*q by simp,
          ZMod.stdAddChar_coe]
        apply congrArg
        simp only [cycl, id_eq, Int.cast_mul, Int.cast_natCast]
        field_simp
  atLog {N} _ j m {q} hq {t k} ht hk := by
    nth_rw 2 [← Complex.exp_log hq]
    rw [← Complex.exp_int_mul]
    have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have : (N : ℂ) ≠ 0 := NeZero.ne _
    apply congrArg
    rw [fraction]
    push_cast
    field_simp

open scoped Matrix

lemma basis (F : ThermalInput) (N : ℕ) [NeZero N] :
    ∃ U : ComplexGL (ZMod N), Uni U ∧
      (∀ i q, U.val i q = ((root N ^ q.val) ^ i.val)⁻¹ / Real.sqrt N) ∧
      ∀ (X : Type) (j : X → ZMod N) x,
        U * struck F j x = perm (addBy j x) * U := by
  obtain _ | n := N
  · exact (NeZero.ne _ (rfl : 0 = (0:ℕ))).elim
  have a := Window.dft_mul_conjTranspose (n+1)
  have b := Window.dft_conjTranspose_mul (n+1)
  refine ⟨⟨Window.dft (n+1), (Window.dft (n+1))ᴴ, a, b⟩, ⟨b,a⟩, ?_, ?_⟩
  · intro i q
    have h := Window.dft_apply (n := n+1) i q
    erw [Window.coe_sample (n := n+1) q] at h
    exact h
  intro X j x
  ext i q
  rw [perm_mul_apply, Units.val_mul, struck, wave_val, Matrix.mul_diagonal,
    show (addBy j x).symm i = i - j x by simp [addBy, sub_eq_add_neg]]
  have h := Window.dft_mul_pow (n := n+1) i q (j x)
  erw [Window.coe_sample (n := n+1) q] at h
  have e := (notes.atRoot (j x) q (m := q.val) (by simp) F.k_pos).2
  rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast] at e
  change _ = Complex.exp (F.k * cycl F.k j x q) at e
  rw [← e]
  exact h

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {X Q : Type} [Alphabet X] [Alphabet Q] [AddCommGroup Q]
attribute [local instance low] Fintype.ofFinite in
open Classical Panel in
lemma wet_drive (j : X → Q) [Fintype Q] [DecidableEq Q] :
    (lens F 0 X Q).act (drive F 0 fun x => perm (addBy j x)) = run (wet F j) := by
  have e : block (fun x => perm (addBy j x)) = perm (shear (-j)) := by
    ext ⟨x,p⟩ ⟨y,q⟩
    by_cases h : x = y
    · simp [h,addBy]
    · simp [h]
  funext z
  refine (Transit.certify (drive_floats _) ?_).2
  apply Transit.strict _ Reel.strict_ok
  intro k
  rw [drive_glide,e,ride_perm]
  focus_hatch; hatch!
  intros; rfl

variable [F.MatchedTemperature] [PreservesMeans]

omit [AddCommGroup Q] in
lemma same [Fintype Q] [DecidableEq Q] (a : F.A X) (u : ℝ)
    (W s : X → ComplexGL Q)
    (h : License F a u W) :
    dues F a u (W * s * W⁻¹) = dues F a u s := by
  have b := due_conj h.inv (W * s * W⁻¹)
  rw [inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right] at b
  exact le_antisymm (due_conj h s) b

omit [OriginalSpaceLaws] [Digit] [PreservesMeans] in
lemma relate {X Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (j : X → Q) (U : ComplexGL Q) (s : X → ComplexGL Q)
    (e : ∀ x, U * s x = perm (addBy j x) * U) :
    (fun x => perm (addBy j x)) = (fun _ => U) * s * (fun _ => U)⁻¹ := by
  funext x
  change perm (addBy j x) = U * s x * U⁻¹
  rw [e,mul_inv_cancel_right]

lemma fare_eq [Fintype Q] [DecidableEq Q] (j : X → Q) (p : X → Q → ℂ)
    {U : ComplexGL Q} (h : Uni U) (e : ∀ x, U * Panel.note F (p x) = perm (addBy j x) * U)
    (a : F.A X) (u : ℝ) :
    wetCost F j a u = (glass F).fee u a p := by
  have e' : wetCost F j a u = dues F a u (fun x => perm (addBy j x)) := by
    rw [dues, Cart.fee, wet_drive]
    rfl
  change _ = charge F u a p
  rw [e', charge_dues, relate j U _ e]
  exact same F a u _ _ (license_all F a u U h)

open MatrixApprox

variable {κ : Type} [Fintype κ]

lemma fare_many [Fintype Q] [DecidableEq Q] (j : X → κ → Q) (p : κ → X → Q → ℂ)
    {u₀ : ComplexGL Q} (h : Uni u₀)
    (e : ∀ b x, u₀ * Panel.note F (p b x) = perm (addBy (fun x => j x b) x) * u₀)
    (a : F.A X) (u : ℝ) :
    wetCost F j a u = (glass F).fee u a (fun x (q : κ → Q) => ∑ b, p b x (q b)) := by
  classical
  have t := isUnit_piKronecker (fun _ : κ => u₀.isUnit)
  apply fare_eq F (U := t.unit)
  · rw [Uni, t.unit_spec, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      ← piKronecker_conjTranspose, ← piKronecker_mul]
    have : u₀.val * (u₀.val)ᴴ = 1 := h.2
    rw [this, piKronecker_one]
  intro x
  ext i q
  rw [perm_mul_apply, Units.val_mul, Panel.note, wave_val, Matrix.mul_diagonal, t.unit_spec,
    piKronecker_apply, piKronecker_apply, Finset.mul_sum, Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  have s := congrArg (fun v : ComplexGL Q => v.val (i b) (q b)) (e b x)
  rw [perm_mul_apply, Units.val_mul, Panel.note, wave_val, Matrix.mul_diagonal] at s
  exact s

omit [Alphabet X] [AddCommGroup Q] [OriginalSpaceLaws] [PreservesMeans] in
lemma bound {A : Arena} [Fold A] {meter : Meter A} {k toll} (L : meter.Laws k toll)
    (p : κ → X → Q → ℂ) (a : A X) (u : ℝ) :
    meter.fee u a (fun x (q : κ → Q) => ∑ b, p b x (q b)) ≤ ∑ b, meter.fee u a (p b) := by
  classical
  apply (L.sum_le _ _ (fun b x (q : κ → Q) => p b x (q b)) _).trans
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  exact (L.perm _ _ (Equiv.piSplitAt b (fun _ => Q)) (fun x q => p b x q.1)).trans (L.larger ..)

lemma together [PhaseCostControl] {N : ℕ} [NeZero N] [Alphabet (ZMod N)]
    (j : X → κ → ZMod N) (a : F.A X) (u : ℝ) :
    wetCost F j a u ≤ ∑ b, (glass F).fee u a (cycl F.k (fun x => j x b)) := by
  classical
  obtain ⟨V,h,-,e⟩ := basis F N
  let p b := cycl F.k (fun x => j x b)
  rw [fare_many F j p h (fun b => e X _)]
  obtain ⟨_,-,L⟩ := PhaseCostControl.ready
  exact bound (L F) p a u

end

section
open LeverCalc

variable {R : Type*} [GateSystem R] {X : R → Type*} [Wires X] [∀ a, MetricSpace (X a)] [IsometricGates X]
    {A B C : R}

variable (u : ℝ) (arc : ℝ → X (B ◇ C)) (b : ℝ → X B) (c : ℝ → X C) (k : B ◇ C ⇝ B ◇ C)

def Stroke : Prop :=
  (∀ t, t ≤ u → arc t = b t ⊠ c u) ∧ (∀ t, u ≤ t → arc t = run k (b u ⊠ c t))

omit [∀ a, MetricSpace (X a)] [IsometricGates X] in
lemma stroke_ok
    (h : ∀ t, arc t = if t ≤ u then b t ⊠ c u else run k (b u ⊠ c t))
    (e : run k (b u ⊠ c u) = b u ⊠ c u) : Stroke u arc b c k := by
  refine ⟨fun _ l => by rw [h, ite_eq_left l], fun t r => ?_⟩
  rw [h]
  split
  · obtain rfl : u = t := le_antisymm r (by assumption)
    exact e.symm
  · rfl

variable {u arc b c k}

lemma Stroke.geo (s : Stroke u arc b c k) (w : ℝ)
    (hb : ∀ x y, dist (b x) (b y) ^ 2 = (x-y)^2*w)
    (hc : ∀ {x y}, u ≤ x → u ≤ y →
      dist (c x) (c y) ^ 2 = ((u-u)^2 + (x-y)^2)*w)
    (hm : ∀ {x y}, x ≤ u → u ≤ y →
      dist (b x ⊠ c u) (run k (b u ⊠ c y)) ^ 2 = (y-x)^2*w) (x y : ℝ) :
    dist (arc x) (arc y) ^ 2 = (y-x)^2*w := by
  rcases le_total x u with l|r <;> rcases le_total y u with l'|r'
  · rw [s.1 _ l, s.1 _ l', dist_pack_right, hb]
    ring
  · rw [s.1 _ l, s.2 _ r', hm l r']
  · rw [dist_comm,s.1 _ l', s.2 _ r, hm l' r]
    ring
  · rw [s.2 _ r, s.2 _ r', dist_run, dist_pack_left, hc r r']
    ring

variable (g : A ◇ B ⇝ A ◇ B) (h : A ◇ C ⇝ A ◇ C) (a : X A)

lemma Stroke.near (s : Stroke u arc b c k) {t} (tu : t ≤ u)
    (free : run g (a ⊠ b t) = a ⊠ b t) :
    dist (run (sync g h) (a ⊠ arc t)) (a ⊠ arc t) =
      dist (run h (a ⊠ c u)) (a ⊠ c u) := by
  have i : run (gray g C) (a ⊠ b t ⊠ c u) = a ⊠ b t ⊠ c u := by
    rw [gray,run_seq,run_seq,run_inv_assoc,run_par,run_id,free,run_assoc]
  rw [s.1 _ tu,sync,run_seq,i,run_seq,run_seq, ← dist_run pivot,run_inv',
    pivot,run_seq,run_par,run_swap,run_id,run_inv_assoc,run_par,run_id, dist_pack_right]

lemma Stroke.far (s : Stroke u arc b c k)
    (row : idG ⨷ k ⨟ sync g h = gray g C ⨟ idG ⨷ k)
    {t} (ut : u ≤ t) :
    dist (run (sync g h) (a ⊠ arc t)) (a ⊠ arc t) =
      dist (run g (a ⊠ b u)) (a ⊠ b u) := by
  conv_lhs =>
    rw [s.2 _ ut, ← run_id a, ← run_par, ← run_seq,row, run_seq,dist_run]
  rw [gray, ← run_assoc a (b u) (c t), run_seq,dist_run,run_seq,run_inv,
    run_par,run_id,dist_pack_right]

lemma decreasing [Nice X] [∀ a, Space (X a)] (w : ℝ)
    (dist_eq : ∀ x y, dist (arc x) (arc y) ^ 2 = (y-x)^2*w)
    (m : A ◇ B ◇ C ⇝ A ◇ B ◇ C)
    (f : ℝ → ℝ) (val : ∀ t, f t = dist (run m (a ⊠ arc t)) (a ⊠ arc t))
    (p : ℝ) (h : ∀ t, u ≤ t → f t = p) : Antitone f := by
  have cv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r t hr ht e
    replace e : r = 1 - t := by linarith
    subst r
    let v : I := ⟨t, ht, by linarith⟩
    have s : a ⊠ arc ((1 - t)*x + t*y) = chord (a ⊠ arc x) (a ⊠ arc y) v := by
      rw [chord_pack,chord_same]
      apply congrArg
      apply eq_chord
      · apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
        rw [mul_pow,dist_eq,dist_eq]
        exact le_of_eq (by ring)
      · apply le_of_sq_le_sq _ (mul_nonneg hr dist_nonneg)
        rw [mul_pow,dist_eq,dist_eq]
        exact le_of_eq (by ring)
    rw [val,val,val,smul_eq_mul, smul_eq_mul,s, run_chord]
    exact dist_chord_le ..
  intro x y xy
  rcases xy.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨z,hz⟩ := exists_gt (max y u)
  obtain ⟨yz,uz⟩ := max_lt_iff.mp hz
  obtain ⟨d,zd⟩ := exists_gt z
  have s := (cv.slope_mono_adjacent trivial trivial lt yz).trans
    (cv.slope_mono_adjacent trivial trivial yz zd)
  rw [h _ uz.le, h _ (uz.trans zd).le, sub_self, zero_div,
    div_le_iff₀ (sub_pos.mpr lt), zero_mul, sub_nonpos] at s
  exact s

end

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {X Q : Type} [Alphabet X] [Alphabet Q] [AddCommGroup Q]
  (j : X → Q) (a : F.A X) (u : ℝ)

variable (Q) in
lemma strokeCross :
    Stroke u (arc F Q u) (F.beam Q) (F.tile Q u) (turn F Q) :=
  stroke_ok _ _ _ _ _ (fun _ => rfl) (curve_joint F Q u)

lemma geodesic [Crossing.Claims] (s t : ℝ) :
    dist (arc F Q u s) (arc F Q u t) ^ 2 = (t-s)^2 * width Q :=
  (strokeCross F Q u).geo _ (F.dist_beam_sq _) (fun h g => F.dist_tile_sq _ h g)
    (fun h g => curve_sq F Q h g) s t

lemma receipt (t) :
    let s := F.R.embed a ⊠ arc F Q u t
    fare F j a u t =
      dist (run (LeverCalc.sync (oldShear F (-j)) (wet F j)) s) s := by
  rw [show LeverCalc.sync (oldShear F (-j)) (wet F j) = both F j from rfl]
  rfl

lemma tail {t} (ut : u ≤ t) :
    fare F j a u t = displacement (-j) a (F.A.anchor Q u) :=
  (receipt F j a u t).trans (((strokeCross F Q u).far _ (wet F j) _ (row_shift F (-j)) ut).trans
    (old_cost F (-j) a u))

lemma down [Crossing.Claims] : Antitone (fare F j a u) :=
  decreasing (F.R.embed a) _ (geodesic F u) (both F j) _ (fun _ => rfl) _
    (fun _ => tail F j a u)

lemma bottomFare {l} (lu : l ≤ u) (ha : Lower l a) :
    fare F j a u l = wetCost F j a u :=
  (receipt F j a u l).trans ((strokeCross F Q u).near _ (wet F j) _ lu (old_fix F (-j) ha))

lemma trip [Crossing.Claims] : Trip F j a u where
  joint := curve_joint F Q u
  geodesic := geodesic F u
  leaves := row_shift F (-j)
  driveGate := wet_drive F j
  start lu ha := ⟨old_fix F (-j) ha, bottomFare F j a u lu ha⟩
  decreases := down F j a u
  tail := tail F j a u
  cheaper lu ha := by
    rw [← tail F j a u le_rfl, ← bottomFare F j a u lu ha]
    exact down F j a u lu

lemma fareOne [F.MatchedTemperature] {N : ℕ} [NeZero N] [Alphabet (ZMod N)]
    (j : X → ZMod N) :
    wetCost F j a u = (glass F).fee u a (cycl F.k j) := by
  have := drip
  obtain ⟨U,h,-,e⟩ := basis F N
  exact fare_eq F _ _ h (e _ j) a u

lemma rail [F.MatchedTemperature] [Crossing.Claims] [PhaseCostControl] : HodgeSystem F where
  trip j a u := trip F j a u
  fixes U h a u := by
    have := drip
    exact dist_eq_zero.mp (le_antisymm (license_all F a u U h 0).le dist_nonneg)
  basis := basis F
  fareOne j a u := fareOne F a u j
  fareJoint j a u := by
    have := drip
    exact together F j a u

end

open scoped NNReal

section
variable [Digit] {ι κ : Type} (B : DigitBand ι) (lead : κ ↪ ι) (d : ℕ)

open Classical in
def job (x : Labels B) : κ → DigitRing d :=
  if h : CuspComparison.slot B lead d ≤ B then
    insertSlot B lead d (((DigitBand.finish h).split
      ((B.cut (CuspComparison.slot B lead d).lo).split x).2).1)
  else 0

lemma exact_job (h : CuspComparison.slot B lead d ≤ B) :
    exactDigit B lead d (job B lead d) := by
  refine ⟨h, fun x b => ?_⟩
  rw [job,dite_eq_left h]
  exact spoolCast_val _ _

variable {B lead d} {D : ℝ} {z : κ → Labels B → ℂ}

lemma residual (h : Direct lead d D z) (b : κ) :
    Refines (fine B lead d) (z b - fun x => fraction (job B lead d x b)) := by
  intro x y e
  simp only [Pi.sub_apply, job, dite_eq_left h.room]
  exact h.predict b e

lemma residualFee {A : Arena} [Fold A] {m : Meter A} {k toll} (L : m.Laws k toll)
    {X : Type} [Alphabet X] {l : ℝ} {a : A X} (ha : Lower l a)
    {s v : ℝ≥0} (sv : s ≤ v)
    {Q : Type} [Alphabet Q] {w : Q → ℂ} (hw : EvenList w)
    {c : ℝ} (hc : ∀ q, ‖w q‖ ≤ c)
    {N : ℕ} [NeZero N] {j : X → ZMod N} {P : Type} {q : X → P}
    {y : X → ℂ} {D : ℝ} (hd : 0 ≤ D) (hz : ∀ x, ‖y x‖ ≤ D)
    (predict : Refines q (y - digit ∘ j)) :
    m.fee (l+s) ((A.readRay q).flow v a) (tone (digit ∘ j) w) ≤
      m.fee (l+s) a (tone y w) + 4 * ((D+1)*c) := by
  have : 0 ≤ c := (norm_nonneg _).trans (hc (Classical.ofNonempty))
  obtain ⟨r,rfl⟩ := exists_add_of_le sv
  rw [Ray.flow_add]
  apply (L.fee_flow ..).trans
  apply (L.sub_tone _ _ y _ _).trans
  refine add_le_add (L.fee_flow ..) (L.shift ha (by positivity) hw ?_ predict s).1
  intro x i
  rw [tone, norm_mul]
  exact mul_le_mul ((norm_sub_le ..).trans (add_le_add (hz _) (norm_digit _)))
    (hc i) (norm_nonneg _) (by positivity)

lemma through {A : Arena} [Fold A] {m : Meter A} {k toll} (L : m.Laws k toll)
    [Finite ι] (hD : 0 ≤ D) (h : Direct lead d D z) (b : κ)
    (t : Therm) {a : A (Labels B)} (ha : Lower t.l a) {time : ℝ≥0} (ht : t.width ≤ time)
    {Q : Type} [Alphabet Q] {w : Q → ℂ} (hw : EvenList w)
    {c : ℝ} (hc : ∀ q, ‖w q‖ ≤ c) :
    m.fee t.u ((A.readRay (fine B lead d)).flow time a)
      (tone (fun x => fraction (job B lead d x b)) w) ≤
    m.fee t.u a (tone (z b) w) + 4 * ((D+1) * c) := by
  let s : ℝ≥0 := ⟨_, sub_nonneg.mpr t.le⟩
  rw [show t.u = t.l + s from (add_sub_cancel ..).symm]
  exact residualFee L ha ht hw hc hD (h.bound b) (residual h b)

end

lemma lighter : type_of% (@Meter.Laws.heatBlock) := by
  intro _ A X _ m k toll L _ N _ _ _ P hk l a ha j q z D hd hz predict s v sv
  apply (L.test_defect hk (le_add_of_nonneg_right s.2) (lower_flow ha q v) j).trans
  gcongr
  exact residualFee L ha sv (even_wave ..) (norm_whistle hk) hd hz predict

lemma translationEstimates [OriginalSpaceLaws] [Digit] [PhaseCostControl] [Arena.Facts]
    {α : Type} (U : Filter α) (F : α → ThermalInput)
    [∀ i, (F i).Policy] [∀ i, Fact (PeriodBounds.FlagTests.FlagTemplateLaws (F i).C)] [∀ i, (F i).MatchedTemperature] :
    TranslationEstimates U F := by
  unfold TranslationEstimates
  intro k m hk t κ _ ι _ B lead d D z a time hD like blocks ha pass ht s
  have h := blocks.mono fun _ g => g.direct hD
  obtain ⟨toll,-,L⟩ := PhaseCostControl.ready
  have law i : (m i).Laws (k i) toll := L (F i)
  let j i := job (B i) (lead i) (d i)
  have p (b : κ) {β : Type} (key : α → β)
      (q : Pass U k key m t.u a (fun i => z i b)) :
      Pass U k key m t.u s (fun i x => fraction (j i x b)) := by
    rintro Q _ w ev ⟨c,hc⟩
    apply faint_of_bound (faint_add (q Q w ev ⟨c,hc⟩)
      (faint_const hk (4 * ((1+D+1) * c))))
    filter_upwards [h,ha,ht] with i g low le using
      ⟨(law i).nonneg .., through (law i) (by positivity) g b t low le (ev _) (hc _)⟩
  let f i b := (m i).fee t.u (s i) (cycl (k i) (fun x => j i x b))
  have faint (b : κ) : Faint U k (fun i => f i b) := by
    refine ((p b k (pass b)).whistle hk like).congr fun i => ?_
    dsimp only
    rw [show f i b = _ from (law i).fee_cycl (F i).k_pos _ _ _]
    rfl
  refine ⟨ha.mono (fun _ low => lower_flow low _ _), j,
    h.mono (fun _ g => exact_job _ _ _ g.room), p, faint, ?_⟩
  let := Fintype.ofFinite κ
  have t : Faint U k (fun i => ∑ b, f i b) := by
    unfold Faint
    simp only [Finset.sum_div]
    rw [show (0:ℝ) = ∑ _ : κ, (0:ℝ) by simp]
    exact tendsto_finsetSum _ fun b _ => faint b
  have := drip
  exact faint_of_bound t (Eventually.of_forall fun i => ⟨dist_nonneg, together (F i) ..⟩)

public theorem Crossings.of_prerequisites [Arena.Facts] [PhaseCostControl] [Crossing.Claims] :
    Crossings where
  lists := Trolley.lists
  notes := Trolley.notes
  rail F := Trolley.rail F
  translationEstimates := Trolley.translationEstimates

-- Golf sharing. Adapted from CuspComparison.Wave.
private lemma cyclWeights : type_of% (@Meter.Laws.fee_cycl) := by
  intro _ A X _ m k _ h N _ _ hk u a j
  let e : Equiv.Perm (ZMod N × ZMod N) :=
    ⟨fun q => (q.1 - q.2, q.2), fun q => (q.1 + q.2, q.2), by intro; simp, by intro; simp⟩
  rw [← h.larger (ZMod N) u a (cycl k j),
      ← h.perm u a e (fun x q => cycl k j x q.1)]
  apply h.periodic
  rintro x ⟨b,c⟩
  have p := notes.atRoot (j x) (b-c) (m := (b.val : ℤ) - c.val) (by simp) hk
  refine (p.1.trans p.2).symm.trans ?_
  have : freq k ((b.val : ℤ) - c.val) = whistle k N (b,c) := by
    have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    unfold freq whistle CuspComparison.wave CuspComparison.spike CuspComparison.digit
    push_cast
    field_simp
  rw [this]
  rfl

end Trolley
open Arena CuspComparison

public lemma transfer [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
    [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] {X : Type} [Alphabet X]
    [F.MatchedTemperature] [Crossing.Claims] {N : ℕ} [Alphabet (ZMod N)]
    {l u : ℝ} (h : l ≤ u) {a : F.A X} (ha : Lower l a) (f : X → ZMod N) :
    displacement f a (F.A.anchor (ZMod N) u) ≤ charge F u a (cycl F.k f) := by
  let := Arena.Proof.calculusFacts
  have : NeZero N := ⟨by rintro rfl; exact not_finite (ZMod 0)⟩
  rw [← displacement_neg f]
  exact ((Trolley.trip F f a u).cheaper h ha).trans_eq (Trolley.fareOne F a u f)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
