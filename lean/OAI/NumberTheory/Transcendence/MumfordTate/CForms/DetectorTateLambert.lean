module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateCube
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LambertData
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
## Lambert expansions in the cube

Also specialize the torus variables to (algebraically independent) complex numbers,
and compare the expansions to analytic series in a neighborhood of the puncture.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate

open LaurentSeries HahnSeries Topology Filter MixedTate.Elliptic

variable {n : ℕ} {a b : Vertex n}

open Cardinal in
lemma exists_torusCharacter (n : ℕ) :
    ∃ f : Torus n ℚ →+* ℂ, Function.Injective f := by
  have : Countable (Torus n ℚ) := AddMonoidAlgebra.coeff_injective.countable
  obtain ⟨g⟩ : Nonempty (FractionRing (Torus n ℚ) →ₐ[ℚ] ℂ) := by
    apply Fields.algHom_trdeg
    rw [lift_id, lift_id]
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (FractionRing (Torus n ℚ))
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
        mk_le_aleph0 aleph0_lt_mk]
    refine (mk_subtype_le _).trans ?_
    rw [mk_fractionRing]
    exact mk_le_aleph0.trans aleph0_lt_mk.le
  exact ⟨g.toRingHom.comp (algebraMap _ _), g.injective.comp (IsFractionRing.injective ..)⟩

def torusCharacter (n : ℕ) : Torus n ℚ →+* ℂ :=
  (exists_torusCharacter n).choose

lemma torusCharacter_injective (n : ℕ) : Function.Injective (torusCharacter n) :=
  (exists_torusCharacter n).choose_spec

def sp (w : Shift a) : RingAt a →+* ℂ⸨X⸩ :=
  (mapHom (torusCharacter n)).comp (series w)

lemma sp_injective (w : Shift a) : Function.Injective (sp w) :=
  (mapHom_injective (torusCharacter_injective _)).comp (series_injective w)

lemma High.sp_order {x : RingAt a} {i} (hx : High x i) (w) : HasOrder (sp w x) i :=
  (hx w).mapHom _

open CategoryTheory in
lemma sp_face (f : a ⟶ b) (x : RingAt a) (w) :
    sp w (face f x) = sp (pull f w) x := rfl

def complexSeries : BaseField →+* ℂ⸨X⸩ :=
  (mapHom (algebraMap ℚ ℂ)).comp rationalSeries

lemma coeff_complexSeries (r : BaseField) (i : ℤ) :
    (complexSeries r).coeff i = (rationalSeries r).coeff i := rfl

lemma sp_base (w : Shift a) (r : BaseField) :
    sp w (base a r) = complexSeries r := by
  ext i
  change ((torusCharacter n).comp AddMonoidAlgebra.singleZeroRingHom) _ = _
  rw [Subsingleton.elim ((torusCharacter n).comp AddMonoidAlgebra.singleZeroRingHom)
    (algebraMap ℚ ℂ)]
  rfl
lemma sp_D (x : RingAt a) :
    sp (origin a) (D none x) =
      single 1 1 * LaurentSeries.derivative ℂ (sp (origin a) x) := by
  ext i
  rw [coeff_single_mul, coeff_derivative_complex, sub_add_cancel, one_mul, Int.cast_sub,
    Int.cast_one, sub_add_cancel, ← zsmul_eq_mul]
  change torusCharacter n ((series (origin a) (D none x)).coeff i) =
    i • torusCharacter n ((series (origin a) x).coeff i)
  rw [← map_zsmul]
  congr 1
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  change coef (i, j) (D none x) = i • coef (i, j) x
  rw [coef_D, zsmul_eq_mul]
  rfl

def tchar (e : Exponent n) : ℂ :=
  torusCharacter n (AddMonoidAlgebra.single e 1)

lemma tchar_zero : tchar (0 : Exponent n) = 1 :=
  map_one (torusCharacter n)

lemma sp_monoAt (w : Shift a) (k) :
    sp w (monoAt a k) = single (shear w.val k).1 (tchar k.2) :=
  mapHom_single _ _ _


/-! ### Leading-one estimates and Lambert recurrence -/

def Lead (x : RingAt a) := High (x-1) 1

namespace Lead
variable {x y : RingAt a}

lemma high (hx : Lead x) : High x 0 :=
  (High.mono hx (by decide : (0:ℤ) ≤ 1)).of_sub High.one

lemma one : Lead (1 : RingAt a) := by rw [Lead, sub_self]; exact High.zero

lemma add (hx : Lead x) (hy : High y 1) : Lead (x+y) := by
  rw [Lead, add_sub_right_comm]
  exact High.add hx hy

lemma mul (hx : Lead x) (hy : Lead y) : Lead (x*y) := by
  rw [Lead, show x*y-1 = (x-1)*y + (y-1) by ring]
  exact (High.mul₀ hx hy.high).add hy

lemma pow (hx : Lead x) (k : ℕ) : Lead (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul hx

lemma geom (hx : High x 1) : Lead (geom x) := by
  obtain ⟨e, h, _⟩ := geom_spec hx
  rw [Lead, show Tate.geom x - 1 = x * Tate.geom x by linear_combination e]
  exact hx.mul₀ h

end Lead


lemma D_mul (d : Dir n) (x y : RingAt a) :
    D d (x*y) = x * D d y + y * D d x :=
  Derivation.leibniz ..

lemma D_geom (d : Dir n) {x : RingAt a} (hx : High x 1) :
    D d (geom x) = geom x ^ 2 * D d x := by
  have e := (geom_spec hx).1
  have h := congrArg (D d) e
  rw [D_mul, map_sub, Derivation.map_one_eq_zero] at h
  linear_combination geom x * h - D d (geom x) * e

def forceR (x : RingAt a) := geom x ^ 2
def forceS (x : RingAt a) := (1+x) * geom x ^ 3

lemma lead_forceS {x : RingAt a} (hx : High x 1) : Lead (forceS x) :=
  (Lead.one.add hx).mul ((Lead.geom hx).pow _)

lemma D_forceR {x c : RingAt a} {d : Dir n} (hx : High x 1) (h : D d x = c * x) :
    D d (forceR x) = c * (forceS x - forceR x) := by
  rw [forceR, forceS, pow_two, D_mul, D_geom d hx, h]
  linear_combination - c * geom x ^ 2 * (geom_spec hx).1

structure Orbit (q u : RingAt a) where
  highq : High q 1
  highu : High u 1
  R : ℕ → RingAt a
  S : ℕ → RingAt a
  highR (m) : High (R m) 0
  highS (m) : High (S m) 0
  eqR (m) : R m = forceR (u*q^m) + q * R (m+1)
  eqS (m) : S m = forceS (u*q^m) + q * S (m+1)

variable {q u : RingAt a}

lemma high_iter (hq : High q 1) (hu : High u 1) (m : ℕ) : High (u*q^m) 1 :=
  hu.mul₀ ((hq.mono (by decide)).pow₀ m)

lemma exists_orbit (hq : High q 1) (hu : High u 1) : Nonempty (Orbit q u) := by
  have denom : ∀ᶠ p in cofinite, ∀ m : ℕ,
      forceR (u*q^m) ∈ O p a ∧ forceS (u*q^m) ∈ O p a := by
    filter_upwards [eventually_O q, eventually_O u] with p hp hp' m
    have hx := mul_mem hp' (pow_mem hp m)
    have hg := (geom_spec (high_iter hq hu m)).2.2 p hx
    exact ⟨pow_mem hg _, mul_mem (add_mem (one_mem _) hx) (pow_mem hg _)⟩
  obtain ⟨R, hr, er, _⟩ := recurrence Nat.succ (fun m => forceR (u*q^m)) hq
    (fun m => ((Lead.geom (high_iter hq hu m)).pow 2).high)
    (denom.mono fun _ h m => (h m).1)
  obtain ⟨S, hs, es, _⟩ := recurrence Nat.succ (fun m => forceS (u*q^m)) hq
    (fun m => (lead_forceS (high_iter hq hu m)).high)
    (denom.mono fun _ h m => (h m).2)
  exact ⟨⟨hq, hu, R, S, hr, hs, er, es⟩⟩

lemma Orbit.lead (P : Orbit q u) (m : ℕ) : Lead (P.S m) := by
  rw [P.eqS m]
  exact (lead_forceS (high_iter P.highq P.highu m)).add (P.highq.mul₀ (P.highS _))

def Orbit.r (P : Orbit q u) := u * P.R 0
def Orbit.s (P : Orbit q u) := u * P.S 0

lemma Orbit.deriv (P : Orbit q u) {d : Dir n} {c : RingAt a}
    (hc : High c 0) (hq : D d q = 0) (hu : D d u = c * u) :
    D d P.r = c * P.s := by
  have bit (m : ℕ) : D d (u*q^m) = c * (u*q^m) := by
    rw [D_mul, Derivation.leibniz_pow, hq, smul_zero, smul_zero, mul_zero, zero_add, hu]
    ring
  have eq (m : ℕ) : D d (P.R m) = c * (P.S m - P.R m) := by
    refine High.eq_of_forall fun l => ?_
    induction l generalizing m with
    | zero =>
      exact ((P.highR m).derive _).sub (hc.mul₀ ((P.highS m).sub (P.highR m)))
    | succ l ih =>
      have e : D d (P.R m) - c * (P.S m - P.R m) =
          q * (D d (P.R (m+1)) - c * (P.S (m+1) - P.R (m+1))) := by
        rw [P.eqR m, P.eqS m, map_add,
          D_forceR (high_iter P.highq P.highu m) (bit m), D_mul, hq]
        ring
      rw [e]
      exact (P.highq.mul (ih _)).mono (by omega)
  rw [r, s, D_mul, eq, hu]
  ring


/-! ### Analytic realization -/

def Expands (w : Shift a) (x : RingAt a) (f : ℂ → ℂ) :=
  AtZero (sp w x) f

variable {w : Shift a} {x y : RingAt a} {f g : ℂ → ℂ}

namespace Expands

lemma unique (hx : Expands w x f) (hy : Expands w y f) : x = y :=
  sp_injective w (AtZero.unique hx hy)

lemma congr (hx : Expands w x f) (h : f =ᶠ[𝓝[≠] 0] g) : Expands w x g :=
  AtZero.congr hx h

lemma zero : Expands w 0 (fun _ => 0) := by
  rw [Expands, map_zero]; exact AtZero.zero

lemma one : Expands w 1 (fun _ => 1) := by
  rw [Expands, map_one]; exact AtZero.one

lemma add (hx : Expands w x f) (hy : Expands w y g) :
    Expands w (x+y) (fun z => f z + g z) := by
  rw [Expands, map_add]; exact AtZero.add hx hy

lemma sub (hx : Expands w x f) (hy : Expands w y g) :
    Expands w (x-y) (fun z => f z - g z) := by
  rw [Expands, map_sub]; exact AtZero.sub hx hy

lemma mul (hx : Expands w x f) (hy : Expands w y g) :
    Expands w (x*y) (fun z => f z * g z) := by
  rw [Expands, map_mul]; exact AtZero.mul hx hy

lemma pow (hx : Expands w x f) (m : ℕ) :
    Expands w (x^m) (fun z => f z ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact one
  | succ m ih => simp only [pow_succ]; exact ih.mul hx

lemma inverse (hx : Expands w x f) (h : x*y = 1) :
    Expands w y (fun z => (f z)⁻¹) := by
  have e := congrArg (sp w) h
  rw [map_mul, map_one] at e
  rw [Expands, eq_inv_of_mul_eq_one_right e]
  exact AtZero.inv hx

lemma rational (c : ℚ) : Expands w (algebraMap ℚ _ c) (fun _ => (c : ℂ)) := by
  have e := DFunLike.congr_fun (Subsingleton.elim
    ((sp w).comp (algebraMap ℚ _)) (C.comp (algebraMap ℚ ℂ))) c
  rw [RingHom.comp_apply, RingHom.comp_apply] at e
  rw [Expands, e]
  exact AtZero.C _

lemma two : Expands w 2 (fun _ => 2) := by simpa [map_ofNat] using rational (w := w) 2
lemma three : Expands w 3 (fun _ => 3) := by simpa [map_ofNat] using rational (w := w) 3
lemma four : Expands w 4 (fun _ => 4) := by simpa [map_ofNat] using rational (w := w) 4
lemma twentySeven : Expands w 27 (fun _ => 27) := by simpa [map_ofNat] using rational (w := w) 27

lemma forceR (hx : Expands w x f) (h : High x 1) :
    Expands w (forceR x) (fun z => 1 / (1 - f z)^2) := by
  simp only [one_div, ← inv_pow]
  exact ((one.sub hx).inverse (geom_spec h).1).pow _
lemma forceS (hx : Expands w x f) (h : High x 1) :
    Expands w (forceS x) (fun z => (1 + f z) / (1 - f z)^3) := by
  simp only [div_eq_mul_inv, ← inv_pow]
  exact (one.add hx).mul (((one.sub hx).inverse (geom_spec h).1).pow _)

lemma of_recurrence {F : ℕ → ℂ → ℂ} {p : ℕ → RingAt a}
    (hq : High q 1) (he : Expands w q f)
    (ha : ∀ m, AnalyticAt ℂ (F m) 0) (hp : ∀ m, High (p m) 0)
    (h : ∀ m, Expands w (p m - q * p (m+1))
      (fun z => F m z - f z * F (m+1) z)) (m) :
    Expands w (p m) (F m) := by
  let s (m : ℕ) : ℂ⸨X⸩ := taylorSeries 0 (F m)
  have hs (m) : AtZero (s m) (F m) := .taylor (ha m)
  have approx (l : ℕ) : HasOrder (sp w (p m) - s m) l := by
    induction l generalizing m with
    | zero => exact ((hp m).sp_order w).sub (hasOrder_coe _)
    | succ l ih =>
      have e : sp w (p m) - s m = sp w q * (sp w (p (m+1)) - s (m+1)) := by
        rw [mul_sub, sub_eq_sub_iff_sub_eq_sub, ← map_mul, ← map_sub]
        exact AtZero.unique (h m) ((hs m).sub (AtZero.mul he (hs _)))
      rw [e]
      exact ((hq.sp_order w).mul (ih _)).mono (by omega)

  have e : sp w (p m) = s m :=
    sub_eq_zero.mp (eq_zero_of_forall_hasOrder fun i => (approx i.toNat).mono (by omega))
  rw [Expands, e]
  exact hs m

end Expands

structure Input (w : Shift a) (x : RingAt a) (f : ℂ → ℂ) : Prop where
  expands : Expands w x f
  analytic : AnalyticAt ℂ f 0
  vanishes : f 0 = 0

lemma Input.small (hx : Input w x f) : ∀ᶠ z in 𝓝[≠] 0, ‖f z‖ < 1 :=
  (hx.analytic.continuousAt.norm.eventually
    (gt_mem_nhds (by simp [hx.vanishes]))).filter_mono nhdsWithin_le_nhds

lemma Input.iter (hq : Input w q f) (hu : Input w u g) (m : ℕ) :
    Input w (u*q^m) (fun z => g z * f z ^ m) where
  expands := hu.expands.mul (hq.expands.pow _)
  analytic := hu.analytic.mul (hq.analytic.pow _)
  vanishes := by rw [hu.vanishes, zero_mul]

lemma Input.hol (hq : Input w q f) (hu : Input w u g) {F : ℂ → ℂ → ℂ}
    (ha : AnalyticAt ℂ (Function.uncurry F) (0, 0)) :
    AnalyticAt ℂ (fun z => F (f z) (g z)) 0 := by
  have ha' : AnalyticAt ℂ (Function.uncurry F) (f 0, g 0) := by rwa [hq.vanishes, hu.vanishes]
  exact AnalyticAt.comp (f := fun z => (f z, g z)) (x := 0) ha' (hq.analytic.prod hu.analytic)
lemma Orbit.expand_r (P : Orbit q u) (L : LambertData)
    (hq : Input w q f) (hu : Input w u g) :
    Expands w P.r (fun z => g z * L.R (f z) (g z)) := by
  have hh (m) : Expands w (P.R m) (fun z => L.R (f z) (g z * f z ^ m)) := by
    refine Expands.of_recurrence (F := fun l z => L.R (f z) (g z * f z ^ l))
      P.highq hq.expands (fun l => hq.hol (hq.iter hu l)
        (L.analytic_R (lambertDomain_zero zero_ne_one))) P.highR (fun l => ?_) m
    rw [P.eqR l, add_sub_cancel_right]
    refine ((hq.iter hu l).expands.forceR (high_iter P.highq P.highu _)).congr ?_
    filter_upwards [hq.small, (hq.iter hu l).small] with z hqz huz
    rw [L.recur_R (lambertDomain_ball hqz huz), pow_succ _ l, ← mul_assoc, add_sub_cancel_right]
  simpa only [Orbit.r, pow_zero, mul_one] using hu.expands.mul (hh 0)

lemma Orbit.expand_s (P : Orbit q u) (L : LambertData)
    (hq : Input w q f) (hu : Input w u g) :
    Expands w P.s (fun z => g z * L.S (f z) (g z)) := by
  have hh (m) : Expands w (P.S m) (fun z => L.S (f z) (g z * f z ^ m)) := by
    refine Expands.of_recurrence (F := fun l z => L.S (f z) (g z * f z ^ l))
      P.highq hq.expands (fun l => hq.hol (hq.iter hu l)
        (L.analytic_S (lambertDomain_zero zero_ne_one))) P.highS (fun l => ?_) m
    rw [P.eqS l, add_sub_cancel_right]
    refine ((hq.iter hu l).expands.forceS (high_iter P.highq P.highu _)).congr ?_
    filter_upwards [hq.small, (hq.iter hu l).small] with z hqz huz
    rw [L.recur_S (lambertDomain_ball hqz huz), pow_succ _ l, ← mul_assoc, add_sub_cancel_right]
  simpa only [Orbit.s, pow_zero, mul_one] using hu.expands.mul (hh 0)

/-! ### Coordinate series -/

abbrev Chart (n : ℕ) := Shift (Vertex.full n)

variable {M : ℕ}

def digit (w : Chart n) (i : Fin n) : ℕ :=
  if i ∈ w.val then 1 else 0

def uVal (w : Chart n) (i : Fin n) (z : ℂ) : ℂ :=
  tchar (vert i).2 * z ^ (1 + digit w i)

def vVal (M : ℕ) (w : Chart n) (i : Fin n) (z : ℂ) : ℂ :=
  tchar ((hor M - vert i).2) * z ^ (M - (1 + digit w i))

lemma input_mono (w : Chart n) (k : Lattice n) (m : ℕ) (hm : 0 < m)
    (he : (shear w.val k).1 = m) :
    Input w (monoAt _ k) (fun z => tchar k.2 * z ^ m) where
  expands := by
    rw [Expands, sp_monoAt, he]
    simpa only [zpow_natCast] using AtZero.single (m : ℤ) (tchar k.2)
  analytic := analyticAt_const.mul (analyticAt_id.pow _)
  vanishes := by rw [zero_pow hm.ne', mul_zero]

lemma inputQ (hM : 5 ≤ M) (w : Chart n) :
    Input w (Q M) (fun z => z ^ M) := by
  simpa only [Q, show ((hor M : Lattice n).2) = 0 from rfl, tchar_zero, one_mul] using
    input_mono w (hor M) M (by omega) (by rw [shear_hor]; rfl)

lemma inputU (w : Chart n) (i : Fin n) : Input w (U i) (uVal w i) :=
  input_mono w _ (1 + digit w i) (by omega) (by rw [shear_vert, digit]; split <;> norm_num)

lemma inputV (hM : 5 ≤ M) (w : Chart n) (i : Fin n) :
    Input w (V M i) (vVal M w i) :=
  input_mono w (hor M - vert i) (M - (1 + digit w i))
    (by rw [digit]; split <;> omega) (by
      rw [map_sub, shear_hor, Prod.fst_sub, shear_vert, digit]
      simp only [hor]
      split <;> omega)

lemma uv_eq (hM : 5 ≤ M) (w : Chart n) (i : Fin n) :
    (fun z => uVal w i z * vVal M w i z) =ᶠ[𝓝[≠] 0] fun z => z ^ M := by
  have h := (inputU w i).expands.mul (inputV hM w i).expands
  rw [UV] at h
  exact AtZero.eventuallyEq h (inputQ hM w).expands


structure Coordinates (M : ℕ) (i : Fin n) where
  X : TopRing n
  Y : TopRing n
  unit : IsUnit Y
  deriv (j) : D (some j) X = if i = j then Y else 0
  expX (w : Chart n) (L : LambertData) :
    Expands w X (fun z => L.X (z^M) (uVal w i z) (vVal M w i z))
  expY (w : Chart n) (L : LambertData) :
    Expands w Y (fun z => L.Y (z^M) (uVal w i z) (vVal M w i z))

lemma coordinates (hM : 5 ≤ M) (i : Fin n) : Nonempty (Coordinates M i) := by
  obtain ⟨P⟩ := exists_orbit (highQ hM) (highU i)
  obtain ⟨P'⟩ := exists_orbit (highQ hM) (highV hM i)
  obtain ⟨P0⟩ := exists_orbit (highQ (n := n) hM) (highQ hM)
  refine ⟨⟨algebraMap ℚ _ (1/12) + P.r + P'.r - 2 * P0.r, P.s - P'.s, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := ratioV hM i
    have h := (P.lead 0).add ((hx.mul₀ (P'.highS 0)).neg)
    have eq : P.s - P'.s = U i * (P.S 0 + -(x * P'.S 0)) := by
      rw [mul_add, mul_neg, ← mul_assoc, ← e]
      exact sub_eq_add_neg _ _
    rw [eq]
    exact (U_unit i).mul (High.isUnit h)
  · intro j
    have hc : High (if i = j then (1 : TopRing n) else 0) 0 := by
      split
      · exact High.one
      · exact High.zero
    have h0 := P0.deriv High.zero (D_Q j) (by rw [D_Q, zero_mul])
    rw [two_mul, map_sub, map_add, map_add, map_add, Derivation.map_algebraMap,
      h0, P.deriv hc (D_Q j) (D_U i j), P'.deriv hc.neg (D_Q j) (D_V i j)]
    split <;> ring

  · intro w L
    have hq := inputQ hM w
    refine ((((Expands.rational _).add (P.expand_r L hq (inputU w i))).add
      (P'.expand_r L hq (inputV hM w i))).sub
        (Expands.two.mul (P0.expand_r L hq hq))).congr ?_
    exact Eventually.of_forall fun _ => by simp [LambertData.X, mul_assoc]
  · intro w L
    exact (P.expand_s L (inputQ hM w) (inputU w i)).sub
      (P'.expand_s L (inputQ hM w) (inputV hM w i))

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate
