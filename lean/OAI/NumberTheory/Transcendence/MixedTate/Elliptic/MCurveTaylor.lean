module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LambertData
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Integral Taylor series in families

Taylor coefficients in a subring, e.g. polynomial in a parameter.
We use an elementary fixed-point argument for Lambert sums
of the kind R(q,u) = 1/(1−u)^2 + q R(q,qu).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology

variable {ι : Type*}

/-- A family of germs at zero with Taylor coefficients in T.
E.g. T may impose polynomial dependence on a parameter. -/
structure TaylorOver (T : Subring (ι → ℂ)) (f : ι → ℂ → ℂ) : Prop where
  analytic (i : ι) : AnalyticAt ℂ (f i) 0
  mem (n : ℕ) : (fun i => (taylorSeries 0 (f i)).coeff n) ∈ T

variable {T : Subring (ι → ℂ)} {f g : ι → ℂ → ℂ}

namespace TaylorOver

lemma congr (hf : TaylorOver T f) (e : ∀ i, f i =ᶠ[𝓝 0] g i) : TaylorOver T g where
  analytic i := (hf.analytic i).congr (e i)
  mem n := by simp_rw [← taylorSeries_congr (e _)]; exact hf.mem n

lemma C {c : ι → ℂ} (hc : c ∈ T) : TaylorOver T (fun i _ => c i) where
  analytic _ := analyticAt_const
  mem n := by
    simp only [taylorSeries_const, PowerSeries.coeff_C]
    split
    · exact hc
    · exact T.zero_mem

lemma one : TaylorOver T 1 := C T.one_mem

lemma zero : TaylorOver T 0 := C T.zero_mem

lemma nat (n : ℕ) : TaylorOver T (fun _ _ => n) :=
  C (show (fun _ => (n : ℂ)) ∈ T from natCast_mem T n)

lemma X : TaylorOver T (fun _ z => z) where
  analytic _ := analyticAt_id
  mem n := by
    rw [show (fun z : ℂ => z) = id from rfl, taylorSeries_id, map_zero, add_zero, PowerSeries.coeff_X]
    split
    · exact T.one_mem
    · exact T.zero_mem

lemma add (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f + g) where
  analytic i := (hf.analytic i).add (hg.analytic i)
  mem n := by
    simp_rw [Pi.add_apply, taylorSeries_add (hf.analytic _) (hg.analytic _), map_add]
    exact T.add_mem (hf.mem n) (hg.mem n)

lemma sub (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f - g) where
  analytic i := (hf.analytic i).sub (hg.analytic i)
  mem n := by
    simp_rw [Pi.sub_apply, taylorSeries_sub (hf.analytic _) (hg.analytic _), map_sub]
    exact T.sub_mem (hf.mem n) (hg.mem n)

private lemma mul_coeff (hf : TaylorOver T f) (hg : ∀ i, AnalyticAt ℂ (g i) 0)
    (n : ℕ) (hm : ∀ m, m ≤ n → ((∀ i, f i 0 = 0) → m < n) →
      (fun i => (taylorSeries 0 (g i)).coeff m) ∈ T) :
    (fun i => (taylorSeries 0 (f i * g i)).coeff n) ∈ T := by
  simp_rw [taylorSeries_mul (hf.analytic _) (hg _), PowerSeries.coeff_mul]
  let A (p : ℕ × ℕ) (i : ι) := (taylorSeries 0 (f i)).coeff p.1 * (taylorSeries 0 (g i)).coeff p.2
  suffices ∑ p ∈ Finset.antidiagonal n, A p ∈ T by
    convert! this using 1
    ext i; rw [Finset.sum_apply]
  apply T.sum_mem
  rintro ⟨a,b⟩ hab
  obtain rfl := Finset.mem_antidiagonal.mp hab
  by_cases h : a = 0 ∧ ∀ i, f i 0 = 0
  · convert! T.zero_mem
    ext
    simp [A, h.1, coeff_taylorSeries, h.2]
  · exact T.mul_mem (hf.mem a) (hm b (by omega) (fun hz => by
      have : a ≠ 0 := fun e => h ⟨e, hz⟩
      omega))

lemma mul (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f * g) where
  analytic i := (hf.analytic i).mul (hg.analytic i)
  mem n := hf.mul_coeff hg.analytic n fun m _ _ => hg.mem m

lemma pow (hf : TaylorOver T f) (n : ℕ) : TaylorOver T (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hf

lemma recursive (P : (ι → ℂ → ℂ) → Prop)
    (an : ∀ f, P f → ∀ i, AnalyticAt ℂ (f i) 0)
    (eq : ∀ f, P f → ∃ a q g,
      TaylorOver T a ∧ TaylorOver T q ∧ (∀ i, q i 0 = 0) ∧ P g ∧
      ∀ i, f i =ᶠ[𝓝 0] a i + q i * g i)
    (hf : P f) : TaylorOver T f where
  analytic := an f hf
  mem n := by
    induction n using Nat.strong_induction_on generalizing f with
    | h n ih =>
      obtain ⟨a, q, g, ha, hq, hz, hg, e⟩ := eq f hf
      simp_rw [taylorSeries_congr (e _),
        taylorSeries_add (ha.analytic _) ((hq.analytic _).mul (an g hg _)), map_add]
      exact T.add_mem (ha.mem n) <| hq.mul_coeff (an g hg) n fun m _ h => ih m (h hz) hg

lemma inv_one (hf : TaylorOver T f) (h : ∀ i, f i 0 = 1) : TaylorOver T f⁻¹ := by
  have hn (i) : f i 0 ≠ 0 := by simp [h]
  refine recursive (fun g => g = f⁻¹) ?_ ?_ rfl
  · rintro _ rfl i
    exact (hf.analytic i).inv (hn i)
  · rintro _ rfl
    refine ⟨_, _, _, one, one.sub hf, fun i => by simp [h], rfl, fun i => ?_⟩
    filter_upwards [(hf.analytic i).continuousAt.eventually_ne (hn i)] with z hz
    simp [sub_mul, hz]

lemma div_one (hf : TaylorOver T f) (hg : TaylorOver T g) (h : ∀ i, g i 0 = 1) :
    TaylorOver T (f / g) := by
  rw [div_eq_mul_inv]
  exact hf.mul (hg.inv_one h)

/-! ## Lambert sums -/

variable {q u v : ι → ℂ → ℂ}

lemma small (hf : TaylorOver T f) (h : ∀ i, f i 0 = 0) (i) :
    ∀ᶠ z in 𝓝 0, ‖f i z‖ < 1 :=
  (hf.analytic i).continuousAt.norm.eventually (gt_mem_nhds (by simp [h]))

private lemma lambert
    (F : ℂ → ℂ → ℂ) (A : ℂ → ℂ)
    (an : AnalyticAt ℂ (Function.uncurry F) (0,0))
    (recurrence : ∀ q u, LambertDomain q u → F q u = A u + q * F q (u*q))
    (int : ∀ u, TaylorOver T u → (∀ i, u i 0 = 0) → TaylorOver T (fun i z => A (u i z)))
    (hq : TaylorOver T q) (hu : TaylorOver T u) (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => F (q i z) (u i z)) := by
  refine recursive (fun f => ∃ u, TaylorOver T u ∧ (∀ i, u i 0 = 0) ∧
    f = fun i z => F (q i z) (u i z)) ?_ ?_ ⟨_, hu, u₀, rfl⟩
  · rintro _ ⟨v, hv, v₀, rfl⟩ i
    have hp := (hq.analytic i).prod (hv.analytic i)
    exact AnalyticAt.comp (g := Function.uncurry F) (by simpa [q₀, v₀]) hp
  · rintro _ ⟨v, hv, v₀, rfl⟩
    refine ⟨_, _, _, int v hv v₀, hq, q₀, ⟨_, hv.mul hq, fun i => by simp [v₀], rfl⟩, fun i => ?_⟩
    filter_upwards [hq.small q₀ i, hv.small v₀ i] with z h h'
    exact recurrence _ _ (lambertDomain_ball h h')

lemma R (L : LambertData) (hq : TaylorOver T q) (hu : TaylorOver T u)
    (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => L.R (q i z) (u i z)) := by
  refine lambert _ (fun u => 1 / (1-u)^2)
    (L.analytic_R (lambertDomain_zero zero_ne_one)) (fun _ _ => L.recur_R) ?_ hq hu q₀ u₀
  intro v hv v₀
  exact one.div_one ((one.sub hv).pow 2) (fun i => by simp [v₀])

lemma S (L : LambertData) (hq : TaylorOver T q) (hu : TaylorOver T u)
    (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => L.S (q i z) (u i z)) := by
  refine lambert _ (fun u => (1+u) / (1-u)^3)
    (L.analytic_S (lambertDomain_zero zero_ne_one)) (fun _ _ => L.recur_S) ?_ hq hu q₀ u₀
  intro v hv v₀
  exact (one.add hv).div_one ((one.sub hv).pow 3) (fun i => by simp [v₀])

end TaylorOver

/-! ## Padding the coordinates -/

def coord (k : ℕ) (x y : ℂ) : ℂ := if k = 2 then x else y

variable (L : LambertData)

def regularized (k : ℕ) (q u v : ℂ) : ℂ :=
  if k = 2 then
    12 * u + (1-u)^2 *
      (1 + 12 * ((u*q) * L.R q (u*q) + v * L.R q v - 2 * q * L.R q q))
  else
    12 * u * (1+u) + (1-u)^3 * (12 * ((u*q) * L.S q (u*q) - v * L.S q v))

lemma regularized_eq {k} (hk : k = 2 ∨ k = 3) {q u v} (h : LambertDomain q u) :
    regularized L k q u v = (1-u)^k * 12 * coord k (L.X q u v) (L.Y q u v) := by
  have hn : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using h.2 0))
  rcases hk with rfl | rfl
  · simp only [regularized, ↓reduceIte, coord, LambertData.X]
    rw [L.recur_R h]
    field_simp
    ring
  · simp only [regularized, show (3:ℕ) ≠ 2 by decide, ↓reduceIte, coord, LambertData.Y]
    rw [L.recur_S h]
    field_simp
    ring

namespace TaylorOver

lemma regularized_integral (k : ℕ) {q u v : ι → ℂ → ℂ}
    (hq : TaylorOver T q) (hu : TaylorOver T u) (hv : TaylorOver T v)
    (q₀ : ∀ i, q i 0 = 0) (v₀ : ∀ i, v i 0 = 0) :
    TaylorOver T (fun i z => regularized L k (q i z) (u i z) (v i z)) := by
  have h12 : TaylorOver T (fun _ _ => 12) := by simpa using nat (T := T) 12
  have h2 : TaylorOver T (fun _ _ => 2) := by simpa using nat (T := T) 2
  have h := hu.mul hq
  have h₀ : ∀ i, (u*q : ι → ℂ → ℂ) i 0 = 0 := fun i => by simp [q₀]
  unfold regularized
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact (h12.mul hu).add (((one.sub hu).pow 2).mul <| one.add <| h12.mul <|
      ((h.mul (R L hq h q₀ h₀)).add (hv.mul (R L hq hv q₀ v₀))).sub <|
      (h2.mul hq).mul (R L hq hq q₀ q₀))
  · simp only [ite_eq_right hk]
    exact ((h12.mul hu).mul (one.add hu)).add (((one.sub hu).pow 3).mul <| h12.mul <|
      (h.mul (S L hq h q₀ h₀)).sub (hv.mul (S L hq hv q₀ v₀)))

end TaylorOver

/-- Padded disk function. Use q=t^N, u=A*t^m, v=A^(N-1)*t^(N-m).
We ultimately specialize at A^N=1 with (A,m)≠(1,0), so uv=q and
(u,v) gives the exponential arguments for a torsion point. At these A
this is the corresponding Lambert series coordinate scaled by
`padFactor`. -/
def padDisk (N k m : ℕ) (A t : ℂ) : ℂ :=
  regularized L k (t^N) (A*t^m) (A^(N-1)*t^(N-m)) /
    (if m = 0 then 1 else (1-A*t^m)^k)

def padFactor (k m : ℕ) (A : ℂ) : ℂ :=
  (if m = 0 then (1-A)^k else 1) * 12

lemma padDisk_eq {N k m} (hk : k = 2 ∨ k = 3) (A t : ℂ) :
    let q := t^N
    let u := A*t^m
    let v := A^(N-1)*t^(N-m)
    LambertDomain q u →
    padDisk L N k m A t = padFactor k m A * coord k (L.X q u v) (L.Y q u v) := by
  dsimp
  intro hu
  rw [padDisk, regularized_eq L hk hu, padFactor]
  split
  · rename_i e; simp [e]
  · rw [one_mul, mul_assoc, mul_div_cancel_left₀]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (by simpa using hu.2 0)))

/-- Ring hom sending an integer polynomial to its evaluation function on ℂ. -/
def polyEval : Polynomial ℤ →+* (ℂ → ℂ) :=
  RingHom.pi fun z => (Polynomial.aeval z).toRingHom

lemma pad_integral {N m : ℕ} (hm : m < N) (k : ℕ) :
    TaylorOver polyEval.range (padDisk L N k m) := by
  have ha : TaylorOver polyEval.range (fun A _ => A) :=
    TaylorOver.C ⟨Polynomial.X, funext fun _ => Polynomial.aeval_X _⟩
  have hu := ha.mul (TaylorOver.X.pow m)
  have hv := (ha.pow (N-1)).mul (TaylorOver.X.pow (N-m))
  have hr := TaylorOver.regularized_integral L k (TaylorOver.X.pow N) hu hv
    (fun _ => zero_pow (by omega)) (fun i => by simp [zero_pow, show N - m ≠ 0 by omega])
  unfold padDisk
  by_cases e : m = 0
  · simp only [ite_eq_left e, div_one]
    exact hr
  · simp only [ite_eq_right e]
    exact hr.div_one ((TaylorOver.one.sub hu).pow k) (fun i => by simp [e])

lemma pad_poly {N m : ℕ} (hm : m < N) (k n : ℕ) :
    ∃ p : Polynomial ℤ, ∀ A, Polynomial.aeval A p =
      (taylorSeries 0 (padDisk L N k m A)).coeff n := by
  obtain ⟨p, hp⟩ := (pad_integral L hm k).mem n
  exact ⟨p, fun A => congrFun hp A⟩

lemma pad_one (N k n : ℕ) :
    (taylorSeries 0 (padDisk L N k 0 1)).coeff n =
      if n = 0 then if k = 2 then 12 else 24 else 0 := by
  have : padDisk L N k 0 1 = (fun _ => if k = 2 then 12 else 24) := by
    funext t
    norm_num [padDisk, regularized]
  rw [this, taylorSeries_const, PowerSeries.coeff_C]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
