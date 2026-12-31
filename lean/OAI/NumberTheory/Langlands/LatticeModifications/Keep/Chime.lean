module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Rotate
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Take
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth

/-!
# Timing an unturned comparison

To certify a timed link with scalar p^N, given swing difference n,
certify one on unturned frames with scalar p^(N−n). Indeed the
relative amplitude at residual tags is exactly p^n (all shutter
factors cancel); apply prefixing then rotation of certificates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : Nat.Primes}

local notation "R" => FrameC p

open FieldSetup Coil MeterTree Real Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (b : Option S.clock.Aux) (d g : S.Dial)

private lemma swing_period (u : ℝ) (k : ℤ) :
    d.swing b p (u + k * logP p) = d.swing b p u := by
  simp [Dial.swing, after_turn']

private lemma ratio (hd : g.power = d.power) (u : ℝ) :
    amplitude g (fun _ => (pTag p).z) b u / amplitude d (fun _ => (pTag p).z) b u =
      (pTag p).z ^ (g.swing b p u - d.swing b p u) := by
  have pow (f : S.Tooth b → ℤ) (u) : (pTag p).z ^ (∑ i ∈ u, f i) = ∏ i ∈ u, (pTag p).z ^ f i := by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]
  have lo (k : ℤ) : load (pTag p).z k = (pTag p).z ^ k := by rw [load, tail_pTag, map_one, mul_one]
  rw [amplitude_eq, amplitude_eq, ← Finset.prod_div_distrib,
    Dial.swing, Dial.swing, ← Finset.sum_sub_distrib,
    pow]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  rw [show g.mult t = d.mult t by rw [Dial.mult, Dial.mult, hd], ← div_pow,
    Coil.single, Coil.single, div_div_div_cancel_right, lo, lo, ← mul_sub, sub_sub_sub_cancel_right,
    mul_comm (d.mult t : ℤ), zpow_mul, zpow_natCast, zpow_sub, div_eq_mul_inv]

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
    (X Y : l.Plate a s)

private abbrev front (u : ℝ) :=
  Fr.rat (X.ref b) * GeneralLinearGroup.scalar _ (amplitude d X.z b u) * (l.splitBasis b)⁻¹

private lemma front_scale (hd : g.power = d.power) (hz : X.z = fun _ => (pTag p).z)
    (u : ℝ) (n : ℕ) (swing : g.swing b p u - d.swing b p u = n) :
    ((p.val : ℚ)^n) • (front b d X u).val = (front b g X u).val := by
  have rr := ratio (p := p) b d g hd u
  rw [swing, zpow_natCast, div_eq_iff_eq_mul] at rr
  unfold front
  simp only [hz, Units.val_mul]
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j : 1
  change _ = (Matrix.scalar _ (amplitude g _ _ _).val) i j
  rw [rr, Units.val_mul, Units.val_pow_eq_pow_val]
  change (_ • (Matrix.scalar _ _)) i j = _
  simp [Matrix.scalar, Algebra.smul_def, diagonal_apply]

lemma chime (split : ∀ t, Mate t (l.splitBasis b) 1)
    (power : g.power = d.power)
    (res : X.z = fun _ => (pTag p).z) (z : Y.z = X.z) (ref : X.ref b = Y.ref b)
    (u : ℝ) (k : ℤ) (N n : ℕ) (le : n ≤ N) (swing : g.swing b p u - d.swing b p u = n)
    {high low : ℝ} {x y v w : S.Bank b R} {r : ℕ} {price : ℝ} :
    let t := u + k * logP p
    let shelf := S.rack b
    Cert (high * exp (-t)) (low * exp (-t)) ((p.val : ℚ)^(N-n))
      (shelf.fill x) (shelf.fill y) (shelf.fill v) (shelf.fill w) r price →
    Link (high * exp (-u)) (low * exp (-u)) ((p.val : ℚ)^N)
      (X.take d t k x) (Y.take g t k y) (X.take d t k v) (X.take g t k w)
      r ((p.val : ℝ)^k * price) := by
  intro t _ h
  have bnd : ((p.val : ℚ)^N) • (front b d X t).val =
      ((p.val : ℚ)^(N-n)) • (front b g X t).val := by
    rw [← front_scale b d g X power res t n, smul_smul, ← pow_add, Nat.sub_add_cancel le]
    simpa only [t, swing_period]
  have poses : Cert (high * exp (-t)) (low * exp (-t)) ((p.val : ℚ)^N)
      (X.pose d t x) (Y.pose g t y) (X.pose d t v) (X.pose g t w) r price := by
    rw [show Y.pose g t y = X.pose g t y from by
      unfold Scope.Plate.pose Scope.Plate.stage; rw [ref, z]]
    exact (h.prefixing _ _ _ bnd).adjust ((split _).unit _) ((split _).unit _)
      ((split _).unit _) ((split _).unit _)
  have ec : exp (k * logP p) = (p.val : ℝ)^k := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by exact_mod_cast p.property.pos), mul_comm]
  have tscale (T : ℝ) : (p.val : ℝ)^k * (T * exp (-t)) = T * exp (-u) := by
    rw [mul_left_comm, ← ec, ← exp_add]
    simp [t]
  simpa only [tscale, Scope.Plate.take] using (poses.rotate k).link

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
