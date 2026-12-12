module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Augment
public import OAI.NumberTheory.Transcendence.Deep.Integral.PDTools

/-!
# Tate's period and rational PD thickenings

* The convergent PD logarithm of a 1-unit for the filtration,
  even in the complete envelope. The Tate period `PD.t` and its leading symbol,
  Frobenius and covariance in the choice of roots (hence also Galois covariance).
* `BT p R L` is `PD` with p inverted, all lengths including ∞.
  For finite L identifies with `BPos` modulo Fil^L via `BPos.proj`.
  Thus in the limit an injection `BT.pos`: rational crystalline plus to dR plus;
  strictly respects filtration.
* `BPos.t` generates the filtration, by its leading symbol.
  Compatibility of Tate periods, augmentations and functoriality throughout.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

namespace PD

open Finset

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S]
variable [FontaineBase p R] [FontaineBase p S] {L L' N N' : ℕ∞}

private lemma cauchy (x : PD p R L N) (n : ℕ) {k : ℕ} (hk : p^n ≤ k) :
    (p : PD p R L N)^n ∣ pmLog (dp p R L N) k x - pmLog (dp p R L N) (p^n) x := by
  rw [pmLog, pmLog, ← sum_sdiff_eq_sub (range_mono hk)]
  apply dvd_sum
  intro i hi
  have hz : p^n ≤ i := by simpa using (mem_sdiff.mp hi).2
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  rw [← Nat.cast_pow]
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (pow_pos (Fact.out : p.Prime).pos n) hz)

private lemma log_ex (x : PD p R L N) :
    ∃ y, ∀ n : ℕ, (p : PD p R L N)^n ∣ y - pmLog (dp p R L N) (p^n) (x-1) :=
  (whole p R L N).complete _ (fun n => cauchy _ _ (pow_le_pow_right₀
    (Fact.out : p.Prime).one_lt.le n.le_succ))

/-- PD logarithm, for x ≡ 1 mod Fil¹. -/
def log (x : PD p R L N) : PD p R L N :=
  (log_ex x).choose

lemma log_spec (x : PD p R L N) (n : ℕ) :
    (p : PD p R L N)^n ∣ log x - pmLog (dp p R L N) (p^n) (x-1) :=
  (log_ex x).choose_spec n

lemma log_eq_pmLog {x} (hx : x-1 ∈ fil p R L N 1) {k : ℕ}
    (hk : L ≤ (↑(k+1) : ℕ∞)) :
    log x = pmLog (dp p R L N) k (x-1) := by
  apply (whole p R L N).eq
  intro n
  rw [pmLog_resize _ (le_max_left k (p^n)) _ (fun i hi =>
    dp_vanish (hk.trans (by exact_mod_cast hi)) hx)]
  have h := dvd_sub (log_spec x n) (cauchy (x-1) n (le_max_right k (p^n)))
  rw [sub_sub_sub_cancel_right] at h
  exact h

lemma push_log (f : PD p R L N →+* PD p S L' N') (x)
    (hf : ∀ i, f (dp p R L N i (x-1)) = dp p S L' N' i (f (x-1))) :
    f (log x) = log (f x) := by
  apply (whole p S L' N').eq
  intro n
  have h := map_dvd f (log_spec x n)
  rw [map_pow, map_natCast, map_sub, map_pmLog f _ _ _ _ hf, map_sub, map_one] at h
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h (log_spec (f x) n)

lemma lower_log (hl : L' ≤ L) (hn : N' ≤ N)
    {x} (hx : x-1 ∈ fil p R L N 1) :
    lower hl hn (log x) = log (lower hl hn x) :=
  push_log _ _ fun _ => ((lower_dp hl hn).dpow_comp _ hx).symm

lemma map_log (f : R →+* S) {x} (hx : x-1 ∈ fil p R L N 1) :
    map p L N f (log x) = log (map p L N f x) :=
  push_log _ _ fun _ => ((map_dp p L N f).dpow_comp _ hx).symm

lemma φ_log {x} (hx : x-1 ∈ fil p R ⊤ N 1)
    (hy : φ x-1 ∈ fil p R ⊤ N 1) :
    φ (log x) = log (φ x) := by
  refine push_log _ _ fun i => ?_
  rw [← map_one φ] at hy
  rw [← map_sub] at hy
  rw [dp_eq _ _ hx, dp_eq _ _ hy]
  exact (φ_dpJ.dpow_comp (n:=i) _ (fil_J _ _ _ _ hx)).symm

private lemma lower_one (hl : L' ≤ L) (hn : N' ≤ N)
    {x} (hx : x-1 ∈ fil p R L N 1) :
    lower hl hn x - 1 ∈ fil p R L' N' 1 := by
  simpa using lower_fil hl hn hx

lemma log_sub {x} (hx : x-1 ∈ fil p R L N 1) (k : ℕ) :
    log x - pmLog (dp p R L N) k (x-1) ∈ fil p R L N (k+1) := by
  rcases le_total L (↑(k+1) : ℕ∞) with h|h
  · rw [log_eq_pmLog hx h, sub_self]
    exact zero_mem _
  rw [← ker_len h, map_sub, lower_log h le_rfl hx,
    map_pmLog _ _ _ _ _ (fun i => ((lower_dp h le_rfl).dpow_comp (n:=i) _ hx).symm),
    log_eq_pmLog (lower_one h le_rfl hx) le_rfl, map_sub, map_one, sub_self]

lemma log_mem {x} (hx : x-1 ∈ fil p R L N 1) :
    log x ∈ fil p R L N 1 := by
  simpa [pmLog] using log_sub hx 0

lemma log_first {x} (hx : x-1 ∈ fil p R L N 1) :
    log x - (x-1) ∈ fil p R L N 2 := by
  simpa [pmLog, (dp _ _ _ _).dpow_one hx] using log_sub hx 1

lemma len_ext {x y : PD p R L N}
    (h : ∀ (k : ℕ) (hk : (k : ℕ∞) ≤ L), lower hk le_rfl x = lower hk le_rfl y) :
    x = y := by
  cases L with
  | top =>
    apply sub_eq_zero.mp
    apply sep
    intro k
    rw [← ker_len le_top, map_sub, h, sub_self]
  | coe L => simpa only [lower_self] using h L le_rfl

lemma log_one : log (1 : PD p R L N) = 0 := by
  apply (whole p R L N).sep
  intro n
  simpa [pmLog_zero] using log_spec (1 : PD p R L N) n

lemma one_mul_mem {x y} (hx : x-1 ∈ fil p R L N 1) (hy : y-1 ∈ fil p R L N 1) :
    x*y-1 ∈ fil p R L N 1 := by
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  exact add_mem (Ideal.mul_mem_left _ _ hy) hx

lemma one_pow_mem {x} (hx : x-1 ∈ fil p R L N 1) (k : ℕ) :
    x^k-1 ∈ fil p R L N 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]; exact one_mul_mem ih hx

lemma log_mul {x y} (hx : x-1 ∈ fil p R L N 1) (hy : y-1 ∈ fil p R L N 1) :
    log (x*y) = log x + log y := by
  apply len_ext
  intro k hk
  have lk : (k : ℕ∞) ≤ ↑(k+1) := by exact_mod_cast k.le_succ
  rw [lower_log _ _ (one_mul_mem hx hy), map_add,
    lower_log _ _ hx, lower_log _ _ hy,
    log_eq_pmLog (lower_one hk le_rfl (one_mul_mem hx hy)) lk,
    log_eq_pmLog (lower_one hk le_rfl hx) lk,
    log_eq_pmLog (lower_one hk le_rfl hy) lk, map_mul]
  simpa only [add_sub_cancel] using pmLog_mul (dp _ _ _ _) k
    (lower_one hk le_rfl hx) (lower_one hk le_rfl hy)
    (fun n hn _ hz => dp_vanish (by exact_mod_cast hn.le) hz)

lemma log_pow {x} (hx : x-1 ∈ fil p R L N 1) (k : ℕ) :
    log (x^k) = (k : PD p R L N) * log x := by
  induction k with
  | zero => simp [log_one]
  | succ k ih => rw [pow_succ, log_mul (one_pow_mem hx k) hx, ih, Nat.cast_succ]; ring

variable (L N) (e : Cyclo p R)

/-- The Tate period, logarithm of [ε]. -/
def t : PD p R L N :=
  log (of L N (Ainf.ε e 0))

lemma ε_mem : of L N (Ainf.ε e 0) - 1 ∈ fil p R L N 1 := by
  rw [← map_one (of L N), ← map_sub, ← Ainf.ξ_mul, map_mul]
  exact Ideal.mul_mem_right _ _ (of_ξ L N e)

lemma t_eq_log : t L N e = log (of L N (Ainf.ε e 0)) := by rfl

lemma t_mem : t L N e ∈ fil p R L N 1 :=
  log_mem (ε_mem L N e)

lemma t_first :
    t L N e - of L N (Ainf.ξ e * (Ainf.ε e 1 - 1)) ∈ fil p R L N 2 := by
  rw [Ainf.ξ_mul, map_sub, map_one]
  exact log_first (ε_mem L N e)

lemma φ_t : φ (t ⊤ N e) = (p : PD p R ⊤ N) * t ⊤ N e := by
  have aux : φ (of ⊤ N (Ainf.ε e 0)) = of ⊤ N (Ainf.ε e 0)^p := by
    rw [φ_of, Ainf.φ_ε, map_pow]
  rw [t_eq_log, φ_log (ε_mem ⊤ N e) (aux.symm ▸ one_pow_mem (ε_mem ⊤ N e) p),
    aux, log_pow (ε_mem ⊤ N e)]

variable {L N}

lemma map_t (f : R →+* S) : map p L N f (t L N e) = t L N (e.map f) := by
  rw [t_eq_log, map_log _ (ε_mem L N e), map_of, Ainf.map_ε, t_eq_log]

lemma lower_t (hl : L' ≤ L) (hn : N' ≤ N) :
    lower hl hn (t L N e) = t L' N' e := by
  rw [t_eq_log, lower_log _ _ (ε_mem L N e), lower_of, t_eq_log]

lemma t_eq_pmLog {k : ℕ} (hk : L ≤ ↑(k+1)) :
    t L N e = pmLog (dp p R L N) k (of L N (Ainf.ε e 0) - 1) :=
  log_eq_pmLog (ε_mem L N e) hk

lemma ε_tau {k : ℕ} (hk : N ≤ k) (j : ℕ) :
    of L N (Ainf.ε e j) = tau L hk (Red.of p R (e.z (j+k))) := by
  rw [Ainf.ε_def, ← tau_at L hk, Tilt.at_shift, Tilt.at_tilt]

lemma t_congr {k : ℕ} (hk : N ≤ k) (d : Cyclo p R) (a : ℕ)
    (hd : d.z k = e.z k ^ a) :
    t L N d = (a : PD p R L N) * t L N e := by
  rw [t_eq_log, t_eq_log, ← log_pow (ε_mem L N e), ε_tau d hk, ε_tau e hk,
    zero_add, hd, map_pow, map_pow]

lemma cast_congr (n : ℕ) (c : ℤ_[p]) (a : ℕ)
    (ha : (a : ZMod (p^n)) = PadicInt.toZModPow n c) :
    algebraMap ℤ_[p] (PD p R L n) c = (a : PD p R L n) := by
  have hd : (p : ℤ_[p])^n ∣ c - (a : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, ha, sub_self]
  have h := map_dvd (algebraMap ℤ_[p] (PD p R L n)) hd
  rwa [map_pow, map_natCast, killed, zero_dvd_iff, map_sub, map_natCast, sub_eq_zero] at h

lemma t_zpow (d : Cyclo p R) (c : ℤ_[p])
    (hd : ∀ n, d.z n = e.z n ^ (PadicInt.toZModPow n c).val) :
    t L N d = algebraMap ℤ_[p] (PD p R L N) c * t L N e := by
  have aux (n : ℕ) : t L n d = algebraMap ℤ_[p] (PD p R L n) c * t L n e := by
    let : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [t_congr e le_rfl d _ (hd n), cast_congr n c _ (ZMod.natCast_zmod_val _)]
  cases N with
  | coe n => exact aux n
  | top =>
    refine proj_ext fun n => ?_
    rw [proj, lower_t, map_mul, (whole _ _ _ _).map_zp, lower_t, aux]

lemma t_pow_fil (r : ℕ) :
    (t L N e)^r ∈ fil p R L N r := by
  simpa using pow_fil (t_mem L N e) r

lemma t_pow_first (r : ℕ) :
    (t L N e)^r -
      of L N ((Ainf.ε e 1 - 1)^r * (r.factorial : Ainf p R)) * γ L N e r ∈
      fil p R L N (r+1) := by
  rw [map_mul, map_natCast, mul_assoc, γ_fac, map_pow, mul_comm (_ ^ _) (_ ^ _),
    ← mul_pow, ← map_mul]
  set x := t L N e
  set y := of L N (Ainf.ξ e * (Ainf.ε e 1 - 1))
  have hy : y ∈ fil p R L N 1 := by
    unfold y
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (of_ξ L N e)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show x^(r+1)-y^(r+1) = x^r*(x-y) + (x^r-y^r)*y by ring]
    exact add_mem (mul_fil (i:=r) (j:=2) (t_pow_fil e r) (t_first L N e)) (mul_fil ih hy)

end PD

/-! ### Rational thickenings -/

universe u

section
variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [FontaineBase p R]
  (L : ℕ∞)

/-- Rational PD period ring. -/
def BT : Type u := Invert p (PD p R L ⊤)
deriving CommRing, Algebra ℚ, Algebra ℤ_[p], Algebra ℚ_[p],
  IsScalarTower ℤ_[p] ℚ_[p]

end

namespace BT

variable {p : ℕ} [Fact p.Prime]
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [FontaineBase p R]
variable {L L' L'' : ℕ∞}

def inc : PD p R L ⊤ →ₐ[ℤ_[p]] BT p R L :=
  { Invert.of p _ with commutes' := Invert.of_zp }

lemma inversion : Inversion (p : PD p R L ⊤) inc.toRingHom :=
  Invert.inversion p _

lemma inj : Function.Injective (inc (p:=p) (R:=R) (L:=L)) :=
  Invert.inj (PD.regular p R L)

lemma ext {i j : BT p R L →+* S}
    (h : ∀ x, i (inc x) = j (inc x)) (y) : i y = j y :=
  inversion.ext h y

lemma extAlg [Algebra ℚ_[p] S] {i j : BT p R L →ₐ[ℚ_[p]] S}
    (h : ∀ x, i (inc x) = j (inc x)) (y) : i y = j y :=
  ext (i:=i.toRingHom) (j:=j.toRingHom) h y

lemma clear (x : BT p R L) :
    ∃ (n : ℕ) (a : PD p R L ⊤), (p : BT p R L)^n * x = inc a :=
  Invert.clear x

lemma unit : IsUnit (p : BT p R L) := PA.qp_unit p _

def of (L : ℕ∞) : Ainf p R →+* BT p R L :=
  inc.toRingHom.comp (PD.of L ⊤)

lemma inc_of (x : Ainf p R) : inc (PD.of L ⊤ x) = of L x := by rfl

lemma of_zp (R : Type*) [CommRing R] [FontaineBase p R] (x : ℤ_[p]) :
    of L (algebraMap ℤ_[p] (Ainf p R) x) =
      algebraMap ℤ_[p] (BT p R L) x := by
  rw [← inc_of, (PD.whole _ _ _ _).map_zp, AlgHom.commutes]

def t (e : Cyclo p R) (L : ℕ∞) : BT p R L :=
  inc (PD.t L ⊤ e)

lemma inc_t (e : Cyclo p R) : inc (PD.t L ⊤ e) = t e L := by rfl

section
variable [FontaineBase p S]

def extend (f : PD p R L ⊤ →+* PD p S L' ⊤) :
    BT p R L →ₐ[ℚ_[p]] BT p S L' :=
  Invert.mapAlg ((PD.whole _ _ _ _).asAlg f)

lemma extend_inc (f : PD p R L ⊤ →+* PD p S L' ⊤) (x) :
    extend f (inc x) = inc (f x) := by
  change Invert.mapAlg ((PD.whole _ _ _ _).asAlg f) (Invert.of p _ x) = Invert.of p _ (f x)
  rw [Invert.mapAlg_apply, Invert.map_of, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Whole.asAlg_apply]

lemma injective_of_base {f : BT p R L →+* T}
    (h : ∀ x, f (inc x) = 0 → x = 0) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, he⟩ := clear y
  have ha := h a (by rw [← he, map_mul, hy, mul_zero])
  exact (unit.pow n).mul_right_inj.mp (by rw [he, ha, map_zero, mul_zero])

lemma surjective_of_base [Algebra ℚ_[p] T] (f : T →+* BT p R L)
    (h : ∀ x, ∃ a, f a = inc x) : Function.Surjective f :=
  inversion.map_surj _ _ f p (PA.qp_unit p _) (by rw [map_natCast, map_natCast]) h

lemma extend_surj {f : PD p R L ⊤ →+* PD p S L' ⊤} (h : Function.Surjective f) :
    Function.Surjective (extend f) := by
  apply surjective_of_base (extend f).toRingHom
  intro x
  obtain ⟨a,rfl⟩ := h x
  exact ⟨_, extend_inc f a⟩

lemma extend_inj {f : PD p R L ⊤ →+* PD p S L' ⊤} (h : Function.Injective f) :
    Function.Injective (extend f) := by
  apply injective_of_base (f:=(extend f).toRingHom)
  intro x hx
  apply h; apply inj
  rw [← extend_inc, map_zero, map_zero]
  exact hx
end

section
variable (hl : L' ≤ L)

def lower : BT p R L →ₐ[ℚ_[p]] BT p R L' :=
  extend (PD.lower hl le_rfl)

lemma lower_inc (x : PD p R L ⊤) :
    lower hl (inc x) = inc (PD.lower hl le_rfl x) :=
  extend_inc _ x

lemma lower_of (x : Ainf p R) : lower hl (of L x) = of L' x := by
  rw [← inc_of, lower_inc, PD.lower_of, inc_of]

lemma lower_t (e : Cyclo p R) : lower hl (t e L) = t e L' := by
  rw [← inc_t, lower_inc, PD.lower_t, inc_t]

lemma lower_lower (hl' : L'' ≤ L') (x : BT p R L) :
    lower hl' (lower hl x) = lower (hl'.trans hl) x := by
  refine extAlg (i:=(lower hl').comp (lower hl)) (fun y => ?_) x
  rw [AlgHom.comp_apply, lower_inc, lower_inc, lower_inc, PD.lower_lower]

lemma lower_self (x : BT p R L) : lower le_rfl x = x :=
  extAlg (j:=AlgHom.id ..)
    (fun _ => by rw [lower_inc, PD.lower_self, AlgHom.id_apply]) x

lemma lower_surj : Function.Surjective (lower (p:=p) (R:=R) hl) :=
  extend_surj (PD.lower_surj hl le_rfl)

end

section
variable (p L) [FontaineBase p S] (f : R →+* S)

def map : BT p R L →ₐ[ℚ_[p]] BT p S L :=
  extend (PD.map p L ⊤ f)

lemma map_inc (x) :
    map p L f (inc x) = inc (PD.map p L ⊤ f x) :=
  extend_inc _ x

lemma map_of (x : Ainf p R) :
    map p L f (of L x) = of L (Ainf.map p f x) := by
  rw [← inc_of, map_inc, PD.map_of, inc_of]

lemma map_t (e : Cyclo p R) : map p L f (t e L) = t (e.map f) L := by
  rw [← inc_t, map_inc, PD.map_t, inc_t]

variable {p L}

lemma map_id (x : BT p R L) : map p L (RingHom.id _) x = x :=
  extAlg (j:=AlgHom.id ..)
    (fun _ => by rw [map_inc, PD.map_id, AlgHom.id_apply]) x

lemma map_comp [FontaineBase p T] (g : S →+* T) (x : BT p R L) :
    map p L (g.comp f) x = map p L g (map p L f x) := by
  refine extAlg (j:=(map p L g).comp (map p L f)) (fun y => ?_) x
  rw [AlgHom.comp_apply, map_inc, map_inc, map_inc, PD.map_comp]

lemma lower_map (hl : L' ≤ L) (x) :
    lower hl (map p L f x) = map p L' f (lower hl x) := by
  refine extAlg (i:=(lower hl).comp (map p L f)) (j:=(map p L' f).comp (lower hl))
    (fun y => ?_) x
  simp only [AlgHom.comp_apply, map_inc, lower_inc, PD.lower_map]

end

def φ : BT p R ⊤ →ₐ[ℚ_[p]] BT p R ⊤ := extend PD.φ

lemma φ_inc (x : AC p R) : φ (inc x) = inc (PD.φ x) := extend_inc _ x

lemma φ_of (x : Ainf p R) : φ (of ⊤ x) = of ⊤ (Ainf.φ x) := by
  rw [← inc_of, φ_inc, PD.φ_of, inc_of]

lemma φ_t (e : Cyclo p R) :
    φ (t e ⊤) = (p : BT p R ⊤) * t e ⊤ := by
  rw [← inc_t, φ_inc, PD.φ_t, map_mul, map_natCast]

lemma φ_injective : Function.Injective (φ (p:=p) (R:=R)) :=
  extend_inj PD.φ_injective

lemma φ_map [FontaineBase p S] (f : R →+* S) (x) :
    φ (map p ⊤ f x) = map p ⊤ f (φ x) := by
  refine extAlg (i:=φ.comp (map p ⊤ f)) (j:=(map p ⊤ f).comp φ) (fun y => ?_) x
  simp only [AlgHom.comp_apply, map_inc, φ_inc, PD.φ_map]

variable (p R L) in
def fil (i : ℕ) : Ideal (BT p R L) :=
  RingHom.ker (lower (min_le_right (i : ℕ∞) L))

variable {i j : ℕ}

private lemma lower_eq {hl : L' ≤ L} {hl' : L'' ≤ L} (h : L' = L'') (x : BT p R L) :
    lower hl x = 0 ↔ lower hl' x = 0 := by subst L''; rfl
lemma mem_fil (hi : (i : ℕ∞) ≤ L) (x : BT p R L) :
    x ∈ fil p R L i ↔ lower hi x = 0 := by
  rw [fil, RingHom.mem_ker]
  exact lower_eq (min_eq_left hi) _

lemma mem_fil_end (hi : L ≤ i) (x : BT p R L) :
    x ∈ fil p R L i ↔ x = 0 := by
  rw [fil, RingHom.mem_ker]
  rw [lower_eq (hl':=le_rfl) (min_eq_right hi), lower_self]

lemma inc_fil (i) (x : PD p R L ⊤) :
    inc x ∈ fil p R L i ↔ x ∈ PD.fil p R L ⊤ i := by
  rcases le_total (i : ℕ∞) L with h|h
  · rw [mem_fil h, lower_inc, map_eq_zero_iff _ inj, PD.ker_len]
  · rw [mem_fil_end h, map_eq_zero_iff _ inj, PD.fil_bot h, Ideal.mem_bot]

lemma of_fil (e : Cyclo p R) (hi : (i : ℕ∞) ≤ L) (x) :
    of L x ∈ fil p R L i ↔ Ainf.ξ e ^ i ∣ x := by
  rw [← inc_of, inc_fil, PD.of_mem_top e hi]

lemma fil_clear {x : BT p R L} {a : PD p R L ⊤} {u : BT p R L} (hu : IsUnit u)
    (he : u*x = inc a) (i) :
    x ∈ fil p R L i ↔ a ∈ PD.fil p R L ⊤ i := by
  rw [← inc_fil, ← he, Ideal.unit_mul_mem_iff_mem _ hu]

lemma sep {x : BT p R L} (hx : ∀ i, x ∈ fil p R L i) : x = 0 := by
  obtain ⟨n,a,he⟩ := clear x
  have ha := PD.sep (fun i => (fil_clear (unit.pow n) he i).mp (hx i))
  exact (unit.pow n).mul_right_inj.mp (by rw [he, ha, map_zero, mul_zero])

lemma mem_zero (x : BT p R L) : x ∈ fil p R L 0 := by
  obtain ⟨n,a,he⟩ := clear x
  exact (fil_clear (unit.pow n) he 0).mpr (PD.mem_zero _)

lemma fil_anti (h : i ≤ j) : fil p R L j ≤ fil p R L i := by
  intro x
  obtain ⟨n,a,he⟩ := clear x
  rw [fil_clear (unit.pow n) he, fil_clear (unit.pow n) he]
  exact fun hx => PD.fil_anti h hx

lemma mul_fil {x y} (hx : x ∈ fil p R L i) (hy : y ∈ fil p R L j) :
    x*y ∈ fil p R L (i+j) := by
  obtain ⟨n,a,he⟩ := clear x
  obtain ⟨m,b,hf⟩ := clear y
  rw [fil_clear (unit.pow n) he] at hx
  rw [fil_clear (unit.pow m) hf] at hy
  exact (fil_clear (unit.pow (n+m)) (a:=a*b) (by
    rw [pow_add, mul_mul_mul_comm, he, hf, map_mul]) _).mpr (PD.mul_fil hx hy)

lemma t_pow_fil (e : Cyclo p R) (i) : t e L ^ i ∈ fil p R L i := by
  rw [← inc_t, ← map_pow, inc_fil]
  exact PD.t_pow_fil e i

lemma lower_fil_iff (hl : L' ≤ L) (hi : (i : ℕ∞) ≤ L') (x : BT p R L) :
    lower hl x ∈ fil p R L' i ↔ x ∈ fil p R L i := by
  rw [mem_fil hi, mem_fil (hi.trans hl), lower_lower]

lemma lower_fil (hl : L' ≤ L) {x} (hx : x ∈ fil p R L i) :
    lower hl x ∈ fil p R L' i := by
  rw [fil, RingHom.mem_ker, lower_lower]
  rw [fil, RingHom.mem_ker] at hx
  rw [← lower_lower (min_le_right (i : ℕ∞) L) (min_le_min_left _ hl), hx, map_zero]

lemma map_fil [FontaineBase p S] (f : R →+* S) {x} (hx : x ∈ fil p R L i) :
    map p L f x ∈ fil p S L i := by
  rw [fil, RingHom.mem_ker] at hx ⊢
  rw [lower_map, hx, map_zero]

lemma len_ext {x y : BT p R ⊤}
    (h : ∀ i : ℕ, lower (show (i : ℕ∞) ≤ ⊤ from le_top) x = lower le_top y) :
    x = y := by
  refine sub_eq_zero.mp (sep fun i => ?_)
  rw [mem_fil le_top, map_sub, h, sub_self]

lemma nilpotent (n : ℕ) (e : Cyclo p R) :
    IsNilpotent (of n (Ainf.ξ e)) :=
  ⟨n, by rw [← mem_fil_end le_rfl, ← map_pow, of_fil e le_rfl]⟩

lemma surjective_finite [Algebra ℚ_[p] S] (n : ℕ)
    (f : S →+* BT p R n) (h : ∀ x, ∃ y, f y = of n x) :
    Function.Surjective f := by
  apply surjective_of_base
  obtain ⟨e⟩ : Nonempty (Cyclo p R) := FontaineBase.cyclo
  refine PD.induction e (.inl (by simp)) (P:=fun x => ∃ a, f a = inc x) ?_ ?_ ?_
  · exact ⟨0, by rw [map_zero, map_zero]⟩
  · intro i a
    obtain ⟨b,hb⟩ := h (a*Ainf.ξ e^i)
    have hi : IsUnit (i.factorial : S) := by
      rw [← map_natCast (algebraMap ℚ_[p] S)]
      exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast i.factorial_ne_zero)).map _
    obtain ⟨c,rfl⟩ := hi.dvd (a:=b)
    refine ⟨c, (hi.map f).mul_right_inj.mp ?_⟩
    rw [← map_mul, hb, ← inc_of, map_natCast, ← map_natCast inc, ← map_mul,
      mul_left_comm, PD.γ_fac, map_mul, map_pow]
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by rw [map_add, map_add, ha, hb]⟩

lemma kernel_finite (e : Cyclo p R) (n : ℕ)
    (g : Invert p (Ainf p R) →+* BT p R n)
    (h : ∀ x, g (Invert.of p _ x) = of n x) (y) :
    g y = 0 ↔ Invert.of p _ (Ainf.ξ e) ^ n ∣ y := by
  rw [← map_pow]
  have aux (x) : g (Invert.of p _ x) = 0 ↔ Ainf.ξ e ^ n ∣ x := by
    rw [h, ← mem_fil_end le_rfl, of_fil e le_rfl]
  constructor
  · intro hy
    obtain ⟨k,a,ha⟩ := Invert.clear y
    rw [← ((Invert.unit p _).pow k).dvd_mul_left, ha]
    exact map_dvd _ ((aux a).mp (by rw [← ha, map_mul, hy, mul_zero]))
  · rintro ⟨z,rfl⟩
    rw [map_mul, (aux _).mpr dvd_rfl, zero_mul]

end BT

namespace BPos

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S] [FontaineBase p R]

private lemma proj_ex (n : ℕ) :
    ∃ f : BPos p R →ₐ[ℚ_[p]] BT p R n, ∀ x, f (of x) = BT.of n x := by
  obtain ⟨e⟩ : Nonempty (Cyclo p R) := FontaineBase.cyclo
  exact exists_liftAlg e _ (fun a => by rw [BT.of_zp,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BT p R n)])
    (Whole.of_nilpotent (BT.nilpotent n e))

def proj (n : ℕ) : BPos p R →ₐ[ℚ_[p]] BT p R n :=
  (proj_ex n).choose

lemma proj_of (n) (x : Ainf p R) : proj n (of x) = BT.of n x :=
  (proj_ex n).choose_spec x

lemma proj_surj (n) : Function.Surjective (proj (p:=p) (R:=R) n) :=
  BT.surjective_finite n (proj n).toRingHom (fun x => ⟨_,proj_of n x⟩)

lemma proj_zero (n) (x : BPos p R) : proj n x = 0 ↔ x ∈ fil p R n := by
  obtain ⟨e⟩ : Nonempty (Cyclo p R) := FontaineBase.cyclo
  rw [mem_fil e, ← inc_of]
  exact (adic e).trunc (proj n).toRingHom n
    (BT.kernel_finite e n ((proj n).toRingHom.comp inc)
      (fun a => by rw [RingHom.comp_apply, inc_of]; exact proj_of n a)) x

lemma proj_eq (n) {x y : BPos p R} :
    proj n x = proj n y ↔ x-y ∈ fil p R n := by
  rw [← proj_zero, map_sub, sub_eq_zero]

lemma proj_ext {x y : BPos p R} (h : ∀ n, proj n x = proj n y) : x = y := by
  obtain ⟨e⟩ : Nonempty (Cyclo p R) := FontaineBase.cyclo
  exact (ξ_whole e).eq (fun n => by rw [← mem_fil e, ← proj_eq]; exact h n)

lemma proj_ext_of {n : ℕ} (f : BT p R n →+* S)
    (g : BPos p R →+* S) (h : ∀ x, f (BT.of n x) = g (of x)) (x) :
    f (proj n x) = g x := by
  obtain ⟨e⟩ : Nonempty (Cyclo p R) := FontaineBase.cyclo
  refine ext e (i:=f.comp (proj n).toRingHom) ?_ (fun a => ?_) x
  · change Whole (f (proj n (of _)))
    rw [proj_of]
    exact Whole.of_nilpotent ((BT.nilpotent n e).map f)
  · change f (proj n (of _)) = _
    rw [proj_of, h]

variable {m n : ℕ}

lemma lower_proj (h : (m : ℕ∞) ≤ n) (x : BPos p R) :
    BT.lower h (proj n x) = proj m x :=
  proj_ext_of (BT.lower h).toRingHom (proj m).toRingHom
    (fun a => (BT.lower_of h a).trans (proj_of m a).symm) x

lemma map_proj [FontaineBase p S] (f : R →+* S) (n : ℕ) (x) :
    BT.map p n f (proj n x) = proj n (map p f x) :=
  proj_ext_of (BT.map p n f).toRingHom ((proj n).comp (map p f)).toRingHom
    (fun a => by
      change BT.map p n f _ = proj n (map p f _)
      rw [BT.map_of, map_of, proj_of]) x

lemma proj_fil_iff (h : m ≤ n) (x : BPos p R) :
    proj n x ∈ BT.fil p R n m ↔ x ∈ fil p R m := by
  rw [BT.mem_fil (by exact_mod_cast h), lower_proj, proj_zero]

lemma proj_fil (n : ℕ) {x} (hx : x ∈ fil p R m) :
    proj n x ∈ BT.fil p R n m := by
  rcases le_total m n with h|h
  · exact (proj_fil_iff h x).mpr hx
  · rw [(proj_zero n x).mpr (fil_anti p R h hx)]
    exact zero_mem _

lemma proj_limit (x : ∀ n : ℕ, BT p R n)
    (h : ∀ n : ℕ, BT.lower (show (n : ℕ∞) ≤ ↑(n+1) from by simp) (x (n+1)) = x n) :
    ∃ y, ∀ n, proj n y = x n := by
  obtain ⟨e⟩ : Nonempty (Cyclo p R) := FontaineBase.cyclo
  choose a ha using fun n => proj_surj n (x n)
  obtain ⟨y,hy⟩ := (ξ_whole e).complete a (fun n => by
    rw [← mem_fil e, ← proj_eq, ha, ← h n, ← ha, lower_proj])
  exact ⟨y, fun n => by rw [← ha, proj_eq, mem_fil e]; exact hy n⟩

end BPos

namespace BT

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S] [FontaineBase p R]

abbrev proj (n : ℕ) : BT p R ⊤ →ₐ[ℚ_[p]] BT p R n := lower le_top

private lemma pos_ex (x : BT p R ⊤) : ∃ y, ∀ n, BPos.proj n y = proj n x :=
  BPos.proj_limit _ (fun _ => lower_lower _ _ x)

def pos : BT p R ⊤ →ₐ[ℚ_[p]] BPos p R where
  toFun x := (pos_ex x).choose
  map_zero' := BPos.proj_ext (fun n => by rw [(pos_ex _).choose_spec, map_zero, map_zero])
  map_one' := BPos.proj_ext (fun n => by rw [(pos_ex _).choose_spec, map_one, map_one])
  map_add' x y := BPos.proj_ext fun n => by
    rw [map_add, (pos_ex _).choose_spec, (pos_ex _).choose_spec, (pos_ex _).choose_spec, map_add]
  map_mul' x y := BPos.proj_ext fun n => by
    rw [map_mul, (pos_ex _).choose_spec, (pos_ex _).choose_spec, (pos_ex _).choose_spec, map_mul]
  commutes' _ := BPos.proj_ext fun n => by
    rw [(pos_ex _).choose_spec, AlgHom.commutes, AlgHom.commutes]

lemma proj_pos (n) (x : BT p R ⊤) :
    BPos.proj n (pos x) = proj n x :=
  (pos_ex x).choose_spec n

lemma pos_injective : Function.Injective (pos (p:=p) (R:=R)) := by
  intro x y he
  exact len_ext (fun i => (proj_pos i x).symm.trans (he ▸ proj_pos i y))

lemma pos_of (a : Ainf p R) : pos (of ⊤ a) = BPos.of a :=
  BPos.proj_ext fun n => by rw [proj_pos, BPos.proj_of, proj, lower_of]

lemma pos_fil (i) (x : BT p R ⊤) :
    pos x ∈ BPos.fil p R i ↔ x ∈ fil p R ⊤ i := by
  rw [← BPos.proj_zero, proj_pos, mem_fil le_top]

lemma pos_map [FontaineBase p S] (f : R →+* S) (x) :
    pos (map p ⊤ f x) = BPos.map p f (pos x) :=
  BPos.proj_ext fun n => by rw [proj_pos, ← BPos.map_proj, proj_pos]; exact lower_map _ _ _

end BT

lemma Cyclo.sub_dvd {p : ℕ} {R : Type*} [CommRing R] (e : Cyclo p R) :
    e.z 1 - 1 ∣ (p : R) := by
  have h : e.z 1 - 1 ∣ ∑ i ∈ Finset.range p, (e.z 1 ^ i - 1) :=
    Finset.dvd_sum fun _ _ => sub_one_dvd_pow_sub_one _ _
  simpa [Finset.sum_sub_distrib, e.primitive] using h

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S] [FontaineBase p R]

lemma BT.t_zpow (e d : Cyclo p R) (c : ℤ_[p])
    (hd : ∀ n, d.z n = e.z n ^ (PadicInt.toZModPow n c).val) (L : ℕ∞) :
    BT.t d L = algebraMap ℤ_[p] (BT p R L) c * BT.t e L := by
  rw [← BT.inc_t, PD.t_zpow e d c hd, map_mul, AlgHom.commutes, BT.inc_t]

namespace BPos

variable (e : Cyclo p R)

def t : BPos p R := BT.pos (BT.t e ⊤)

lemma pos_t : BT.pos (BT.t e ⊤) = t e := by rfl

lemma proj_t (n : ℕ) : proj n (t e) = BT.t e n := by
  rw [← pos_t, BT.proj_pos, BT.proj, BT.lower_t]

lemma map_t [FontaineBase p S] (f : R →+* S) : map p f (t e) = t (e.map f) := by
  rw [← pos_t, ← BT.pos_map, BT.map_t, pos_t]

lemma t_zpow (d : Cyclo p R) (c : ℤ_[p])
    (hd : ∀ n, d.z n = e.z n ^ (PadicInt.toZModPow n c).val) :
    t d = algebraMap ℤ_[p] (BPos p R) c * t e := by
  rw [← pos_t, BT.t_zpow e d c hd, map_mul, AlgHom.map_algebraMap, pos_t]

lemma t_first :
    t e - of (Ainf.ξ e) * of (Ainf.ε e 1 - 1) ∈ fil p R 2 := by
  rw [← map_mul, ← pos_t, ← BT.pos_of, ← map_sub, BT.pos_fil, ← BT.inc_t,
    ← BT.inc_of, ← map_sub, BT.inc_fil]
  exact PD.t_first _ _ e

lemma unit_theta (x : BPos p R) : IsUnit x ↔ IsUnit (theta x) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  obtain ⟨d⟩ : Nonempty (Cyclo p R) := FontaineBase.cyclo
  obtain ⟨y,hy⟩ := h.dvd (a:=1)
  obtain ⟨z,rfl⟩ := theta_surj y
  exact isUnit_of_dvd_unit (dvd_mul_right x z)
    ((ξ_whole d).unit (by rw [← theta_zero d, map_sub, map_mul, map_one, ← hy, sub_self]))

lemma t_factor :
    ∃ u, t e = of (Ainf.ξ e) * u ∧ IsUnit u ∧
      theta u = Invert.of p _ (PadicFinish.of p R (e.z 1 - 1)) := by
  obtain ⟨z,hz⟩ := (mem_fil e _ _).mp (t_first e)
  rw [sq, mul_assoc, sub_eq_iff_eq_add, ← mul_add] at hz
  refine ⟨_,hz,?_⟩
  rw [unit_theta, map_add, map_mul, (theta_zero e _).mpr dvd_rfl, zero_mul, zero_add,
    theta_of, map_sub Ainf.θ, Ainf.θ_ε, map_one, map_sub, map_one]
  have h := map_dvd (Invert.of p _) (map_dvd (PadicFinish.of p R) e.sub_dvd)
  rw [map_natCast, map_natCast] at h
  simpa using isUnit_of_dvd_unit h (Invert.unit p _)

lemma ξ_assoc_t : Associated (of (Ainf.ξ e)) (t e) := by
  obtain ⟨u,h,hu,-⟩ := t_factor e
  exact ⟨hu.unit,h.symm⟩

lemma mem_fil_t (i) (x) : x ∈ fil p R i ↔ (t e)^i ∣ x := by
  rw [mem_fil e, (ξ_assoc_t e).pow_pow.dvd_iff_dvd_left]

lemma theta_zero_t (x) : theta x = 0 ↔ t e ∣ x := by
  rw [theta_zero e, (ξ_assoc_t e).dvd_iff_dvd_left]

lemma t_whole : Whole (t e) :=
  (ξ_whole e).associate (ξ_assoc_t e).dvd (ξ_assoc_t e).symm.dvd

lemma t_regular : IsRegular (t e) :=
  by
    obtain ⟨u,h,hu,-⟩ := t_factor e
    rw [h]
    exact (ξ_regular e).mul hu.isRegular

end BPos

namespace BT

lemma dvd_t_fil (e : Cyclo p R) (n i : ℕ) (x) :
    t e n ^ i ∣ x ↔ x ∈ fil p R n i := by
  constructor
  · rintro ⟨y,rfl⟩
    exact Ideal.mul_mem_right _ _ (t_pow_fil e i)
  · intro hx
    rcases le_total i n with h|h
    · obtain ⟨a,rfl⟩ := BPos.proj_surj n x
      rw [BPos.proj_fil_iff h, BPos.mem_fil_t e] at hx
      rw [← BPos.proj_t, ← map_pow]
      exact map_dvd _ hx
    · rw [mem_fil_end (by exact_mod_cast h)] at hx
      rw [hx]; exact dvd_zero _

variable {L L' : ℕ∞} (hl : 0 < L)

def theta : BT p R L →ₐ[ℚ_[p]] Invert p (PadicFinish p R) :=
  Invert.mapAlg ((PadicFinish.whole p R).asAlg (PD.θ hl))

lemma theta_inc (x : PD p R L ⊤) :
    theta hl (inc x) = Invert.of p _ (PD.θ hl x) := by
  change Invert.mapAlg ((PadicFinish.whole p R).asAlg (PD.θ hl)) (Invert.of p _ x) = _
  rw [Invert.mapAlg_apply, Invert.map_of, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Whole.asAlg_apply]

lemma theta_of (x : Ainf p R) :
    theta hl (of L x) = Invert.of p _ (Ainf.θ x) := by
  rw [← inc_of, theta_inc, PD.θ_of]

lemma theta_proj {n : ℕ} (hn : 0 < (n : ℕ∞)) (x : BPos p R) :
    theta hn (BPos.proj n x) = BPos.theta x :=
  BPos.proj_ext_of (theta hn).toRingHom BPos.theta.toRingHom
    (fun a => (theta_of hn a).trans (BPos.theta_of a).symm) x

lemma theta_lower (h : L ≤ L') (x : BT p R L') :
    theta hl (lower h x) = theta (hl.trans_le h) x := by
  refine extAlg (i:=(theta hl).comp (lower h)) (fun y => ?_) x
  rw [AlgHom.comp_apply, lower_inc, theta_inc, theta_inc, PD.θ_lower]

lemma theta_pos (x : BT p R ⊤) :
    BPos.theta (pos x) = theta (by simp) x := by
  rw [← theta_proj (n:=1) (by simp), proj_pos, proj, theta_lower]

lemma theta_map [FontaineBase p S] (f : R →+* S) (x : BT p R L) :
    theta hl (map p L f x) =
      Invert.map p (PadicFinish.map p f) (theta hl x) := by
  refine ext (i:=((theta hl).comp (map p L f)).toRingHom)
    (j:=(Invert.map _ _).comp (theta hl).toRingHom) (fun y => ?_) x
  change theta hl (map p L f _) = Invert.map _ _ (theta hl _)
  rw [map_inc, theta_inc, theta_inc, PD.θ_map, Invert.map_of]

lemma theta_surj : Function.Surjective (theta (p:=p) (R:=R) hl) := by
  apply (Invert.inversion p _).map_surj _ _ (theta hl).toRingHom _ unit
    (by rw [map_natCast, map_natCast])
  intro x
  obtain ⟨a,rfl⟩ := PD.θ_surj hl x
  exact ⟨_,theta_inc hl a⟩

lemma theta_zero (x : BT p R L) :
    theta hl x = 0 ↔ x ∈ fil p R L 1 := by
  obtain ⟨n,a,h⟩ := clear x
  rw [fil_clear (unit.pow n) h, ← PD.θ_zero hl, ← map_eq_zero_iff _
    (Invert.inj (PadicFinish.regular FontaineBase.regular)), ← theta_inc, ← h,
    map_mul, ((unit.pow n).map (theta hl)).mul_right_eq_zero]

end BT
end
end OAI.NumberTheory.Transcendence.Deep
