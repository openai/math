module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Relative
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Ratio
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Two
import OAI.RingTheory.Langlands.NilLimit

/-!
# Two-direction vanishing for the period ratio

We use both versions of the ratio:
* It can be evaluated at log zero, giving good periods on the plus annulus.
* On the circle, we can instead evaluate using a special value of the log
  suited for jets along the vertical parameter. This ensures high joint
  vanishing: after the log shift, we automatically get a value suitable
  for horizontal jets as well modulo the two-direction ideal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF Family Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

variable [Theory] {Y : Type} [Nonempty Y] {S : Family p Y} [S.Full] (u : S.Path) (I : Region)

local notation "K" => Tilt p (Cp p)
local notation "c" => Subtype.val (Tilt.pFlat p)
local notation "s" => t p (Cp p) Region.unit

namespace Family.Path

def delta := algebraMap K (Tilt p S.R) (c⁻¹) * u.flat c

omit [Theory] in
lemma eval_delta (y : Y) : S.evalTilt y u.delta = (u.g y).delta := by
  rw [delta, map_mul, eval_flat, eval_algebraMap, Twist.delta, div_eq_inv_mul]

omit [Theory] in
lemma delta_lt {r : ℝ} (hr : r < 1) (h : ∀ y, ‖(u.g y).delta - 1‖ ≤ r) :
    ‖u.delta - 1‖ < 1 := by
  rw [S.tilt_norm_eq]
  simp only [map_sub, eval_delta, map_one]
  exact (ciSup_le h).trans_lt hr

def shift : S.Period I := B.logTeich p I u.delta

lemma atPt_shift (h : ‖u.delta - 1‖ < 1) (y : Y) :
    S.atPt I y (u.shift I) = B.res p _ I.le_allPlus (u.g y).shift := by
  rw [atPt, shift, B.map_logTeich h, Twist.shift, ← eval_delta, B.res_logTeich]
  rw [← map_one (S.evalTilt y), ← map_sub]
  exact (S.norm_evalTilt _ y).trans_lt h

end Family.Path

namespace Frame

open RingTheory.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : Gp p → Matrix ι ι ℚ_[p]} {w : ℕ} (b : Frame ρ w)

/-- Polynomial evaluation along a map to relative periods. -/
def along (C' : Bt p (Cp p) I →ₐ[ℚ_[p]] S.Period I) (x : S.Period I) :
    (Plus p)[X] →+* S.Period I :=
  eval₂RingHom ((C'.comp (B.res p _ I.le_allPlus)).toRingHom) x

def relative (x : S.Period I) : Matrix ι ι (S.Period I) :=
  b.Q.map (along I (S.vert _) x) * b.P.map (along I (u.hor _) (x + u.shift I))

omit [Theory] in
private lemma eval_poly {R T V : Type} [CommRing R] [CommRing T] [CommRing V]
    (f : T →+* V) {a : R →+* T} {d : R →+* V} {x : T} {y : V}
    (ha : ∀ z, f (a z) = d z) (hx : f x = y) (P : R[X]) :
    f (eval₂RingHom a x P) = eval₂RingHom d y P := by
  have e : f.comp (eval₂RingHom a x) = eval₂RingHom d y :=
    Polynomial.ringHom_ext (by simpa using ha) (by simpa using hx)
  exact DFunLike.congr_fun e P

lemma atPt_relative (x : S.Period I) (y : Y)
    (hd : ‖u.delta - 1‖ < 1) (hn : b.Nice (u.g y)) :
    (b.relative u I x).map (S.atPt I y) =
      (b.ratio (u.g y)).map (B.res p _ I.le_allPlus) := by
  change _ = (b.ratio _).map (B.res p _ I.le_allPlus).toRingHom
  rw [relative, Matrix.map_mul, hn.eval _ (S.atPt I y x)]
  apply congrArg₂ (· * ·)
  · exact Matrix.ext fun _ _ =>
      eval_poly (S.atPt I y).toRingHom (fun _ => S.atPt_vert ..) rfl _
  · refine Matrix.ext fun _ _ => eval_poly (S.atPt I y).toRingHom
      ?_ ?_ _
    · exact fun z => (u.atPt_hor I (B.res p _ I.le_allPlus z) y).trans ((u.g y).mapB_res _ z)
    · exact (map_add (S.atPt I y) x _).trans (by rw [u.atPt_shift _ hd]; rfl)

lemma good_ratio (hd : ‖u.delta - 1‖ < 1) (hn : ∀ y, b.Nice (u.g y)) (i j : ι) :
    S.Good (fun y => b.ratio (u.g y) i j) :=
  ⟨b.relative u .allPlus 0 i j, fun y =>
    (congrFun (congrFun (b.atPt_relative u _ _ y hd (hn y)) i) j).trans (B.res_self _)⟩

def cUnit : Circle p := (p : ℚ_[p])⁻¹ • B.teich p .unit c

def jetValue (w : ℕ) : Circle p := ∑ i ∈ Finset.range w, pLogTerm cUnit i

omit [S.Full] in
lemma along_jet (f : Circle p →ₐ[ℚ_[p]] S.Period .unit) (q) :
    along .unit f (f (jetValue w)) q = f (jet p w q) :=
  (eval_poly f.toRingHom (fun _ => rfl) rfl q).symm

lemma delta_mul :
    S.vert .unit cUnit * B.teich p .unit u.delta = u.hor .unit cUnit := by
  rw [cUnit, map_smul, smul_mul_assoc, map_smul, vert, Path.hor,
    B.map_teich _ False.elim, B.map_teich _ False.elim,
    ← B.teich_mul _ _ False.elim False.elim, Path.delta, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ Twist.c_ne_zero, map_one, one_mul]

variable [Theta] [TLaws]

lemma t_dvd_cUnit : s ∣ 1 - cUnit := by
  rw [← theta_eq_zero_iff, cUnit, map_sub, map_one, map_smul, theta_teich, Tilt.sharp_pFlat,
    Algebra.smul_def, map_inv₀, map_natCast,
    inv_mul_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), sub_self]

variable {R : Type} [CommRing R]

private lemma nil_jet (f : Circle p →+* R) (hf : f s ^ w = 0) :
    IsNilpotent (1 - f cUnit) ∧ f (jetValue w) = nilLog (f cUnit) := by
  have h := pow_dvd_pow_of_dvd (map_dvd f t_dvd_cUnit) w
  rw [map_sub, map_one, hf, zero_dvd_iff] at h
  rw [nilLog_eq h, jetValue, map_sum]
  exact ⟨⟨_, h⟩, Finset.sum_congr rfl fun i _ =>
    map_pLogTerm _ _ _ (isUnit_natCast_of_algebra ℚ_[p] _ (Nat.succ_ne_zero i))⟩

local notation "V" => vert S Region.unit
local notation "H" => Path.hor Region.unit u

lemma nil_shift (hd : ‖u.delta - 1‖ < 1) (r : S.Period .unit →+* R)
    (hv : r (V s) ^ w = 0) (hh : r (H s) ^ w = 0) :
    r (V (jetValue w) + u.shift .unit) = r (H (jetValue w)) := by
  obtain ⟨h, hv⟩ := nil_jet (r.comp (V).toRingHom) hv
  obtain ⟨k, hh⟩ := nil_jet (r.comp (H).toRingHom) hh
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h hv k hh
  rw [← delta_mul u, map_mul] at k hh
  let d := B.teich p .unit u.delta
  have l : IsNilpotent (1 - r d) := by
    rw [show 1 - r d = (1 - r (V cUnit) * r d) - (1 - r (V cUnit)) * r d by ring]
    exact (Commute.all ..).isNilpotent_sub k ((Commute.all ..).isNilpotent_mul_right h)
  let : Algebra ℚ_[p] R := (r.comp (algebraMap _ _)).toAlgebra
  rw [map_add, hv, hh, nilLog_mul ℚ_[p] h l, Path.shift, B.logTeich,
    map_pLog_eq_nilLog p r (B.norm_teich_sub_one_lt hd) l]

lemma nil_hor (hd : ‖u.delta - 1‖ < 1) (r : S.Period .unit →+* R)
    (hv : r (V s) ^ w = 0) (hh : r (H s) ^ w = 0) (q) :
    r (along _ H (V (jetValue w) + u.shift .unit) q) = r (H (jet p w q)) :=
  (eval_poly r (d := ((r.comp (H).toRingHom).comp circle.toRingHom))
    (fun _ => rfl) (nil_shift u hd r hv hh) q).trans
      ((eval_poly (r.comp (H).toRingHom) (fun _ => rfl) rfl q).symm)

def Agreement : Prop :=
  ∀ {D : Type} [CommRing D] (r : S.Period .unit →+* D),
    r (V s) ^ w = 0 → r (H s) ^ w = 0 →
    ∀ i j, r (V (b.split.A i j)) = r (H (b.split.A i j))

lemma vanish (hd : ‖u.delta - 1‖ < 1) (ha : b.Agreement u)
    (r : S.Period .unit →+* R) (nil : ∀ i ≤ w, r (V s) ^ (w-i) * r (H s) ^ i = 0) :
    (b.relative u .unit (V (jetValue w))).map r = 0 := by
  have hv : r (V s) ^ w = 0 := by simpa using nil 0 (Nat.zero_le _)
  have hh : r (H s) ^ w = 0 := by simpa using nil w le_rfl
  rw [relative, Matrix.map_mul, ← b.split.zero (r.comp (V).toRingHom)
    (r.comp (H).toRingHom) nil (ha r hv hh)]
  exact congrArg₂ (· * ·)
    (Matrix.ext fun _ _ => congrArg r (along_jet ..))
    (Matrix.ext fun _ _ => nil_hor u hd r hv hh _)

lemma joint_ratio (hd : ‖u.delta - 1‖ < 1) (ha : b.Agreement u)
    (hn : ∀ y, b.Nice (u.g y)) (i j : ι) :
    S.Joint u.param w (fun y => circle (b.ratio (u.g y) i j)) :=
  (u.joint_test w (b.relative u _ (V (jetValue w)) i j)
    (fun _ h => congrFun (congrFun (b.vanish u hd ha _ h) i) j)).congr
      (fun y => congrFun (congrFun (b.atPt_relative u _ _ y hd (hn y)) i) j)

private lemma nil_test [Perfectoid p S.R] (r : S.Period .unit →+* R)
    (hv : r (V s) ^ w = 0) (x) (hx : theta p _ x = 0) : IsNilpotent (r x) := by
  have h := pow_dvd_pow_of_dvd (map_dvd r ((theta_eq_zero_iff _).mp hx)) w
  rw [vert_t] at hv
  rw [hv, zero_dvd_iff] at h
  exact ⟨_, h⟩

lemma agreement_near (hw : w ≠ 0) :
    ∃ U ∈ 𝓝 (1 : Twist p),
      ∀ {Z : Type} [Nonempty Z] (T : Family p Z) [T.Full] [Perfectoid p T.R]
        (a : T.Path), (∀ y, a.g y ∈ U) → b.Agreement a := by
  choose ε he test using fun i j => (b.split.algebraic i j).agree hw
  let U : Set (Twist p) := {g | ∀ i j,
    dist (theta p _ (g.mapB _ (b.split.A i j))) (theta p _ (b.split.A i j)) < ε i j}
  have h : U ∈ 𝓝 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simpa only [Function.comp_def, Twist.mapB_one] using
      Metric.tendsto_nhds.mp
        ((continuous_theta.comp (Twist.continuous_act (b.split.A i j))).tendsto 1) _ (he i j)
  refine ⟨U, h, ?_⟩
  intro Z _ T _ _ a ha R _ r hv hh i j
  apply test i j T (theta p _) r theta_surjective (nil_test r hv) _ _ hv hh
  · intro y; rw [← theta_atPt, atPt_vert]
  · intro y; rw [← theta_atPt, Path.atPt_hor]
    exact (ha y i j).le

end Frame
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
