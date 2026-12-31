module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport.Model
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Polynomial approximation to substitution in the tilt
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {K : LExt p}

/-- Base point: a uniformizer with chosen tilt point over it. -/
structure Center (K : LExt p) where
  π : K
  unif : IsUnif π
  t : F p
  eq : t.sharp = K.inc π

lemma center_exists {π : K} (hπ : IsUnif π) : ∃ s : Center K, s.π = π := by
  obtain ⟨t, ht⟩ := K.root_exists π 1
  exact ⟨⟨π, hπ, t, ht⟩, rfl⟩

variable (s : Center K)

lemma Center.root : K.Root s.π 1 s.t := s.eq

lemma Center.depth : Depth p s.t (K.ht 1) := K.depth_root s.unif s.root

lemma Center.integral : Deep p s.t 0 := s.depth.deep.mono (K.ht_nonneg zero_le_one)

/-- Transport estimates for one test at one field. Slope-independent.

Cost b is for agreement; depth d the required accuracy. -/
structure Control (s : Center K) (x : F p) (d b : ℝ) : Prop where
  poly : ∃ Q : (F p)[X], ∀ j, IsMove j → Deep p (j x - Q.eval (j s.t)) d
  root : ∀ g ∈ cut p 0, ∀ j, IsMove j →
    K.Root s.π g (j s.t) → Deep p (j x - g • x) d
  close : K.ht b ≤ 1 → ∀ j j', IsMove j → IsMove j' →
    Deep p (j s.t - j' s.t) (K.ht b) → Deep p (j x - j' x) d

/-- Depth of defect of transporting the untilt kernel. -/
def Defect (s : Center K) (m : ℝ) : Prop :=
  ∀ g ∈ cut p 0, ∀ z, K.Root s.π g z →
    ∀ j, IsMove j →
    ∀ b, 0 ≤ b → K.ht b ≤ 1 → Deep p (j s.t - z) (K.ht b) →
      Deep p ((j (Tilt.pFlat p)).sharp - p) (min b m)

lemma IsMove.deep {j : F p →+* F p} (hj : IsMove j) {x : F p} {d}
    (h : Deep p x d) : Deep p (j x) d := by rwa [Deep, hj.norm]

lemma isMove_id : IsMove (RingHom.id (F p)) := ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

lemma other {R : Type} [NontriviallyNormedField R] [IsUltrametricDist R]
    {x y : R} (hx : Deep p x 0) (h : Deep p (x - y) 1) : Deep p y 0 := by
  simpa using hx.sub (h.mono zero_le_one)

lemma sharp {x : F p} {d} (hx : Deep p x d) : Deep p x.sharp d := by
  rwa [Deep, Tilt.norm_sharp]

open LExt

namespace Model

variable {s}
variable {a : K} {P : (Cp p)[X]} {Q : (F p)[X]}
variable (m : Model K s.π a P Q)
variable {x : F p}
variable (hx : Deep p x 0) (ha : Deep p (x.sharp - K.inc a) 1)

include m hx ha

lemma at_center : Deep p (x - Q.eval s.t) 1 := by
  have r := m.near s.integral
  have eq : P.eval (K.inc s.π) = K.inc a := by
    simpa using m.orbit 1 (K.tail 0).one_mem
  rw [s.eq, eq] at r
  have u : Deep p (Q.eval s.t) 0 :=
    deep_of_match (other (sharp hx) ha) r
  exact (sharp_deep hx u le_rfl).mpr (ha.trans r.symm)

lemma at_tilt {j} (hj : IsMove j) :
    Deep p (j x - Q.eval (j s.t)) 1 := by
  rw [m.moves j hj, ← map_sub]
  exact hj.deep (m.at_center hx ha)

lemma at_sharp {j} (hj : IsMove j) :
    Deep p ((j x).sharp - P.eval (j s.t).sharp) 1 := by
  have t := m.at_tilt hx ha hj
  have u := hj.deep hx
  exact ((sharp_deep u (other u t) le_rfl).mp t).trans (m.near (hj.deep s.integral))

variable [Theory p]

lemma at_root {g} (hg : g ∈ cut p 0) {j} (hj : IsMove j) (hr : K.Root s.π g (j s.t)) :
    Deep p (j x - g • x) 1 := by
  have u : Deep p (g • x) 0 := by rwa [Deep, Tilt.norm_smul_galois]
  rw [sharp_deep (hj.deep hx) u le_rfl, Tilt.sharp_smul]
  apply (m.at_sharp hx ha hj).trans
  rw [K.root_eq hr, m.orbit _ (K.proj_mem hg)]
  have e : g • K.inc a = K.inc (K.proj g a) := by
    change g • (algebraMap _ _ (a : QpBar p)) = algebraMap _ _ (K.proj g a : QpBar p)
    rw [Cp.smul_algebraMap, K.coe_proj]
    rfl
  apply Deep.symm
  rw [← e, Deep, ← dist_eq_norm, (isometry_smul (Cp p) g).dist_eq, dist_eq_norm]
  exact ha

lemma control {c b} (hc : 0 ≤ c) (hb : c + 1 ≤ b)
    (fix : ∀ i ∈ K.tail c, i a = a) :
    Control s x 1 b := by
  have hh : Deep p a 0 := by
    have u := other (sharp hx) ha
    rwa [Deep, K.norm_inc] at u
  refine ⟨⟨Q, fun _ ↦ m.at_tilt hx ha⟩,
    fun _ hg _ hj hr ↦ m.at_root hx ha hg hj hr, ?_⟩
  intro ht j j' hj hj' e
  rw [sharp_deep (hj.deep hx) (hj'.deep hx) le_rfl]
  have u := sharp (hj'.deep s.depth.deep)
  have v := (sharp_deep (hj.deep s.integral) (hj'.deep s.integral) ht).mp e
  exact (m.at_sharp hx ha hj).trans
    ((m.variation s.unif hh hc hb fix u v).trans (m.at_sharp hx ha hj').symm)

end Model

lemma cp_raise (n : ℕ) {x y : Cp p} (hx : Deep p x 0) (h : Deep p (x - y) 1) :
    Deep p (x ^ p ^ n - y ^ p ^ n) (n + 1) := by
  have hy := deep_zero_iff.mp (other hx h)
  rw [Deep, pRad, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_one] at h
  have t := PadicAlg.norm_pow_pow_sub_le p n hy (show ‖x - y‖ ≤ _ by simpa)
  rw [one_pow, mul_one] at t
  rw [Deep, pRad, ← Nat.cast_add_one, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_natCast, ← inv_pow]
  exact t

lemma tilt_raise (n : ℕ) {x y : F p} (h : Deep p (x - y) 1)
    {d : ℝ} (hd : d ≤ (p : ℝ) ^ n) :
    Deep p (x ^ p ^ n - y ^ p ^ n) d := by
  rw [← sub_pow_char_pow]
  exact (h.pow _).mono (by simpa)

lemma Control.raise {s : Center K} {x : F p} {b}
    (h : Control s x 1 b) (n : ℕ) {d : ℝ} (hd : d ≤ (p : ℝ) ^ n) :
    Control s (x ^ p ^ n) d b := by
  constructor
  · obtain ⟨Q, q⟩ := h.poly
    refine ⟨Q ^ p ^ n, fun j hj ↦ ?_⟩
    rw [map_pow, eval_pow]
    exact tilt_raise n (q j hj) hd
  · intro g hg j hj hr
    rw [map_pow, smul_pow']
    exact tilt_raise n (h.root g hg j hj hr) hd
  · intro ht j j' hj hj' e
    rw [map_pow, map_pow]
    exact tilt_raise n (h.close ht j j' hj hj' e) hd

def unpower (n : ℕ) (x : F p) : F p where
  val i := x.val (i + n)
  val_pow_p i := by rw [add_right_comm i 1 n, Tilt.val_pow_p]

lemma unpower_pow (n : ℕ) (x : F p) : unpower n x ^ p ^ n = x := by
  ext i
  rw [Tilt.val_pow]
  exact Tilt.val_pow_p_pow x n i

lemma unpower_deep {x : F p} (hx : Deep p x 0) (n : ℕ) :
    Deep p (unpower n x) 0 := by
  rw [deep_zero_iff]
  by_contra! h
  rw [deep_zero_iff, ← unpower_pow n x, norm_pow] at hx
  exact hx.not_gt (one_lt_pow₀ h (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

variable [Theory p]

lemma eventually_control {x : F p} (hx : Deep p x 0) (d : ℝ) :
    ∃ B : ℝ, ∀ᶠ K : LExt p in atTop, ∀ b ≥ B, ∀ s : Center K, Control s x d b := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt d hp
  obtain ⟨a, ha⟩ := cp_approx (unpower n x).sharp 1
  obtain ⟨c, hc, h⟩ := ((eventually_ge_atTop 0).and (eventually_fixed a)).exists
  refine ⟨c + 1, ?_⟩
  filter_upwards [eventually_mem a] with K hK
  intro b hb s
  let A : K := ⟨a, hK⟩
  change Deep p ((unpower n x).sharp - K.inc A) 1 at ha
  have u := unpower_deep hx n
  have hA := other (sharp u) ha
  rw [Deep, K.norm_inc] at hA
  obtain ⟨P, Q, m⟩ := model K s.unif hA
  rw [← unpower_pow n x]
  refine (m.control u ha hc hb ?_).raise n hn.le
  intro i hi
  obtain ⟨g, hg, rfl⟩ := K.lift hi
  exact Subtype.ext ((K.coe_proj _ _).trans (h g hg))

lemma eventually_defect (d : ℝ) :
    ∀ᶠ K : LExt p in atTop, ∀ s : Center K, Defect s d := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  let x := unpower n (Tilt.pFlat p).val
  have hx := unpower_deep (deep_zero_iff.mpr (show ‖(Tilt.pFlat p : F p)‖ ≤ 1 from
    (Tilt.pFlat p).prop)) n
  obtain ⟨a, ha⟩ : ∃ a : QpBar p, x.sharp = algebraMap _ _ a := by
    change ∃ a, (Tilt.scale p 1).val (0 + n) = algebraMap _ _ a
    exact ⟨_, Tilt.val_scale ..⟩
  filter_upwards [eventually_mem a] with K hK
  let A : K := ⟨a, hK⟩
  change x.sharp = K.inc A at ha
  have hA : Deep p A 0 := by
    rw [Deep, ← K.norm_inc, ← ha]
    exact sharp hx
  have xp : x ^ p ^ n = Tilt.pFlat p := unpower_pow ..
  have hp : A ^ p ^ n = p := K.inc.injective (by
    rw [map_natCast, map_pow, ← ha, ← map_pow, xp, Tilt.sharp_pFlat])
  intro s g hg z hz j hj b hb ht e
  obtain ⟨P, Q, m⟩ := model K s.unif hA
  have m1 := m.at_sharp hx (by rw [show _ = _ from ha, sub_self]; exact deep_zero) hj
  rw [← xp, map_pow, map_pow]
  apply ((cp_raise n (sharp (hj.deep hx)) m1).mono
    ((min_le_right b d).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one)))).trans
  refine (m.defect s.unif hp hb (K.proj_mem hg) ?_).mono (min_le_left ..)

  have iz := (K.depth_root s.unif hz).deep.mono (K.ht_nonneg zero_le_one)
  rw [← K.root_eq hz]
  exact (sharp_deep (hj.deep s.integral) iz ht).mp e

/-- Transport tests. -/
abbrev Tests (p : ℕ) [Fact p.Prime] := Finset (unitBall (F p))

lemma eventual_tests (U : Tests p) (d : ℝ) :
    ∃ B : ℝ, ∀ᶠ K : LExt p in atTop, ∀ b ≥ B, ∀ s : Center K,
      ∀ x ∈ U, Control s x.val d b := by
  choose c h using fun x : unitBall (F p) ↦ eventually_control
    (x := x.val) (deep_zero_iff.mpr x.prop) d
  obtain ⟨B, hB⟩ := ((eventually_all_finite U.finite_toSet).mpr
    (fun x _ ↦ eventually_ge_atTop (c x))).exists
  refine ⟨B, ?_⟩
  filter_upwards [(eventually_all_finite U.finite_toSet).mpr (fun x _ ↦ h x)] with K hK
  exact fun b hb s x hx ↦ hK x hx b ((hB x hx).trans hb) s

/-- Hypothesis deferred to closure. -/
def HasMoves (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : LExt p) (s : Center K) (z : F p), ‖z‖ = ‖s.t‖ →
    ∃ j, IsMove j ∧ j s.t = z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport
