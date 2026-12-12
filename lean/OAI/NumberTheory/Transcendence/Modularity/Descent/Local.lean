module

public import OAI.NumberTheory.Transcendence.Modularity.Descent.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Descent.Jacquet
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalWhittaker
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Weighted
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Local testers and Whittaker vectors

For a high-precision stage, produce local Whittaker vectors on packets
whose Whittaker values give tester functions. At Taylor–Wiles primes
this uses the paired Jacquet lemma and local compatibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Descent

open Filter
open scoped Classical

open Arith Arith.Local
open Nat (Primes)

open GLq

variable {p : Primes}

/-- Quadratic splitting. -/
lemma roots (t d : ℂ) : ∃ a b : ℂ, t = a+b ∧ d = a*b := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t^2 - 4*d) (show 0 < 2 by decide)
  exact ⟨(t+r)/2, (t-r)/2, by ring, by linear_combination hr/4⟩

open Matrix in
lemma trace_zpow (A : GL (Fin 2) ℂ) {a b : ℂ} (ht : A.val.trace = a+b)
    (hd : A.val.det = a*b) (n : ℤ) :
    (A ^ n).val.trace = a^n + b^n := by
  let F (i : ℤ) := (A ^ i).val.trace - (a^i + b^i)
  have ne : a*b ≠ 0 := hd ▸ A.det.ne_zero
  have recu (i : ℤ) : F (i+1+1) + (a*b)*F i = (a+b)*F (i+1) := by
    have h (M : Matrix (Fin 2) (Fin 2) ℂ) :
        (M*A.val*A.val).trace + (a*b)*M.trace = (a+b)*(M*A.val).trace := by
      rw [← ht, ← hd]
      simp [trace, Fin.sum_univ_two, mul_apply, det_fin_two]
      ring
    obtain ⟨na, nb⟩ := mul_ne_zero_iff.mp ne
    simp only [F, zpow_add_one, zpow_add_one₀ na, zpow_add_one₀ nb, Units.val_mul]
    linear_combination h ((A ^ i).val)
  suffices F n = 0 ∧ F (n+1) = 0 from sub_eq_zero.mp this.1
  induction n using Int.inductionOn' (b := 0) with
  | zero => norm_num [F, ht]
  | succ i _ ih =>
    exact ⟨ih.2, by simpa [ih.1, ih.2] using recu i⟩
  | pred i _ ih =>
    simpa [ih.1] using show F (i-1) = 0 from
      (mul_eq_zero.mp (by simpa [ih.1, ih.2] using recu (i-1))).resolve_left ne

variable {q : Primes}

/-- Tame local parameters matching trace and determinant on Artin elements. -/
structure TamePair (r : GR GQ ℂ) (α β : X q) : Prop where
  left : Sections.Tame α
  right : Sections.Tame β
  trace : ∀ x, r.tr (loc q (art q x)) = α x + β x
  det : ∀ x, (r.det (loc q (art q x))).val = α x * β x

lemma prime_eq_pi : primeElt q = πq q := Units.ext (by simp)

lemma TamePair.gap {r : GR GQ ℂ} {α β : X q} (h : TamePair r α β) :
    r.gap q = localGap α β := by
  rw [GR.gap, FrobQ, Frob, h.trace, Units.val_inv_eq_inv_val, h.det]
  rw [prime_eq_pi, localGap]

lemma exists_pair_unram (r : GR GQ ℂ) (hu : (r.loc q).Unram) :
    ∃ (α β : X q), TamePair r α β ∧ BothUnram α β := by
  let A := r (FrobQ q)
  obtain ⟨a, b, ht, hd⟩ := roots A.val.trace A.val.det
  have ne : a*b ≠ 0 := hd ▸ A.det.ne_zero
  obtain ⟨na, nb⟩ := mul_ne_zero_iff.mp ne
  have ea := iner_byFrob q a na
  have eb := iner_byFrob q b nb
  have artpow x : r (loc q (art q x)) = A ^ ordq q x := by
    change (r.loc q) (art q x) = ((r.loc q) (Frob q)) ^ ordq q x
    rw [← mul_inv_eq_one, ← map_zpow, ← map_inv, ← map_mul]
    exact hu _ (by rw [mul_inv_mem_inertia_iff, map_zpow, residueAction_art, ordq_def])
  refine ⟨_, _, ⟨Sections.tame_of_unram ea, Sections.tame_of_unram eb, fun x => ?_, fun x => ?_⟩,
    ea, eb⟩
  · rw [GR.tr, artpow, trace_zpow A ht hd, byFrob_apply, byFrob_apply]
  · change (Matrix.GeneralLinearGroup.det (r (loc q (art q x)))).val = _
    rw [artpow, map_zpow, Units.val_zpow_eq_zpow_val, byFrob_apply, byFrob_apply, ← mul_zpow, ← hd]
    rfl

/-- A Whittaker function of controlled level. -/
def InModel (π : Rep.{0} ℂ (GLq q)) (H : Subgroup (GLq q)) (W : GLq q → ℂ) : Prop :=
  ∃ f, IsWhitt π f ∧ f ≠ 0 ∧ ∃ v ∈ π.Fixed H, ∀ x, W x = f (π.ρ x v)

namespace InModel

variable {π : Rep.{0} ℂ (GLq q)} {H : Subgroup (GLq q)} {w w' : GLq q → ℂ}

lemma right (h : InModel π H w) (x) {y} (hy : y ∈ H) : w (x*y) = w x := by
  obtain ⟨f, _, _, v, hv, e⟩ := h
  rw [e, e, map_mul, Module.End.mul_apply, (π.mem_Fixed.mp hv) _ hy]

variable [Whittaker]

private lemma adjust (hπ : Generic π) {f} (hf : IsWhitt π f) (hne : f ≠ 0)
    {g} (hg : IsWhitt π g) {v} (hv : v ∈ π.Fixed H) :
    ∃ u ∈ π.Fixed H, ∀ x, g (π.ρ x v) = f (π.ρ x u) := by
  obtain ⟨c, rfl⟩ := Whittaker.unique hπ hf hne hg
  exact ⟨c • v, Submodule.smul_mem _ _ hv, by simp⟩

lemma zero (hπ : Generic π) : InModel π H 0 := by
  obtain ⟨f, hf, hne⟩ := Whittaker.exists_functional hπ
  exact ⟨f, hf, hne, 0, zero_mem _, by simp⟩

lemma add (hπ : Generic π) (h : InModel π H w) (h' : InModel π H w') :
    InModel π H (w+w') := by
  obtain ⟨f, hf, hne, v, hv, e⟩ := h
  obtain ⟨g, hg, _, u, hu, e'⟩ := h'
  obtain ⟨u', hu', adj⟩ := adjust hπ hf hne hg hu
  exact ⟨f, hf, hne, v+u', add_mem hv hu', fun x => by simp [e, e', adj]⟩

lemma of_equiv (hπ : Generic π) {σ : Rep.{0} ℂ (GLq q)} (e : π.IsEquiv σ)
    {g} (hg : IsWhitt σ g) {v} (hv : v ∈ σ.Fixed H) :
    InModel π H (fun x => g (σ.ρ x v)) := by
  obtain ⟨f, hf, hne⟩ := Whittaker.exists_functional hπ
  obtain ⟨e⟩ := e
  obtain ⟨v, rfl⟩ := e.surjective v
  have emap x v : e (π.ρ x v) = σ.ρ x (e v) := e.isIntertwining ..
  have fix : v ∈ π.Fixed H :=
    π.mem_Fixed.mpr fun x hx => e.injective (by rw [emap, σ.mem_Fixed.mp hv x hx])
  have wh : IsWhitt π (g.comp e.toLinearMap) := by
    intro x u
    change g (e _) = _
    rw [emap, hg]
    rfl
  obtain ⟨v', hv', eq⟩ := adjust hπ hf hne wh fix
  refine ⟨f, hf, hne, v', hv', fun x => ?_⟩
  beta_reduce
  rw [← eq, ← emap]
  rfl

end InModel

namespace Jacquet

variable [Theory] {α β : X q}

lemma isWhitt : IsWhitt (PS α β) (J α β) := fun _ _ => J_n ..

def pairFn (f : PS α β) (g : PS β α) (x : GLq q) : ℂ :=
  J _ _ ((PS _ _).ρ x f) + J _ _ ((PS _ _).ρ x g)

variable [Whittaker] {f : PS α β} {g : PS β α}

lemma pairFn_inModel (hf : Scaled f) (hg : Scaled g)
    {π : Rep.{0} ℂ (GLq q)} (hπ : Generic π) (h : HasParam π α β) :
    InModel π (Kp q 1) (pairFn f g) := by
  rcases h with h | ⟨_, rfl⟩
  · exact InModel.add hπ (InModel.of_equiv hπ h isWhitt hf.fixed)
      (InModel.of_equiv hπ (Classify.ps_symm hπ h) isWhitt hg.fixed)
  · have : pairFn f g = 0 := by
      rw [hf.zero (localGap_steinberg _), hg.zero ((localGap_symm ..).trans (localGap_steinberg _))]
      ext
      simp [pairFn]
    rw [this]
    exact InModel.zero hπ

lemma pairFn_unram (hf : Scaled f) (hg : Scaled g) (hu : BothUnram α β)
    {k} (hk : k ∈ K q) (y) :
    pairFn f g (a q y * k) = (2 * localGap α β ^ 2) *
      sphW q (α (πq q) + β (πq q)) (α (πq q) * β (πq q)) y := by
  obtain ⟨xf, jf⟩ := hf.spherical hu
  obtain ⟨xg, jg⟩ := hg.spherical ⟨hu.2, hu.1⟩
  rw [pairFn, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    (Rep.mem_Fixed _).mp xf _ hk, (Rep.mem_Fixed _).mp xg _ hk,
    Whittaker.ps_spherical _ _ isWhitt xf, Whittaker.ps_spherical _ _ isWhitt xg, jf, jg,
    Satake, Satake, add_comm (β _), mul_comm (β _), localGap_symm α β]
  ring

end Jacquet

variable {D : Config p} {n : ℕ}

namespace Stage

variable (s : Stage D n)

/-- Tester ring on complex families. -/
def tests : Subring (Option s.I → ℂ) :=
  (RingHom.pi fun i => (oToC p).comp (tester.eval (OBar p) s.r i).toRingHom).range

lemma tests_mem (x : Option s.I → ℂ) :
    x ∈ s.tests ↔ ∃ t : tester (OBar p) s.r, ∀ i, oToC p (t.val i) = x i :=
  exists_congr fun _ => funext_iff

lemma tests_base {x} (hx : Integral p x) : (fun _ => x) ∈ s.tests := by
  obtain ⟨z, rfl⟩ := hx.exists_oToC
  exact (s.tests_mem _).mpr ⟨algebraMap _ _ z, fun _ => rfl⟩

def rep (i : Option s.I) : GR GQ ℂ := (s.r i).map (oToC p)

lemma tests_tr (g) : (fun i => (s.rep i).tr g) ∈ s.tests :=
  (s.tests_mem _).mpr ⟨tester.tr _ _ g, fun _ => by rw [rep, GR.tr_map]; rfl⟩

lemma tests_det (g) : (fun i => ((s.rep i).det g).val) ∈ s.tests :=
  (s.tests_mem _).mpr ⟨tester.det _ _ g, fun _ => by rw [rep, GR.det_map]; rfl⟩

lemma tests_gap (q) : (fun i => (s.rep i).gap q) ∈ s.tests :=
  (s.tests_mem _).mpr ⟨tester.gap _ _ q, fun _ => by rw [rep, GR.gap_map]; rfl⟩

lemma target_unram (hq : q ∉ D.S) : ((s.rep none).loc q).Unram := by
  rw [rep, s.target, GR.loc_map, GR.loc_map]
  exact ((D.unram _ hq).map _).map _

lemma target_trace (hq : q ∉ D.S) : (s.rep none).tr (FrobQ q) = D.a q := by
  rw [rep, s.target, GR.tr_map, GR.tr_map, D.tr q hq, map_intCast, map_intCast]

lemma target_det (hne : q ≠ p) : ((s.rep none).det (FrobQ q)).val = q.val := by
  simp [rep, s.target, D.candidate.det_cyc, cycQ_FrobQ hne]

lemma trace_packet (i) (hne : q ≠ p) (hg : (s.e i).Good q) :
    (s.rep (some i)).tr (FrobQ q) = (s.e i).T q := by
  rw [rep, GR.tr_map]; exact (s.attached i).trace_frob hne hg

lemma det_packet (i) (hne : q ≠ p) (hg : (s.e i).Good q) :
    ((s.rep (some i)).det (FrobQ q)).val = q.val * (s.e i).S q := by
  rw [rep, GR.det_map]; exact (s.attached i).det_frob hne hg

/-- The family on target plus packets is a tester. -/
def Matches (target : ℂ) (packets : s.I → ℂ) : Prop :=
  ∃ x ∈ s.tests, x none = target ∧ ∀ i, x (some i) = packets i

lemma matches_base {x} (hx : Integral p x) : s.Matches x (fun _ => x) :=
  ⟨_, s.tests_base hx, rfl, fun _ => rfl⟩

lemma matches_zero : s.Matches 0 (fun _ => 0) := s.matches_base (Integral.zero _)

lemma matches_one : s.Matches 1 (fun _ => 1) := s.matches_base (Integral.one _)

namespace Matches

variable {s} {x y : ℂ} {f g : s.I → ℂ}

lemma mul (h : s.Matches x f) (h' : s.Matches y g) :
    s.Matches (x * y) (fun i => f i * g i) := by
  obtain ⟨t, ht, rfl, et⟩ := h
  obtain ⟨u, hu, rfl, eu⟩ := h'
  exact ⟨_, mul_mem ht hu, rfl, fun i => by simp [et, eu]⟩

lemma congr (h : s.Matches x f) (hxy : x = y) (hfg : ∀ i, f i = g i) :
    s.Matches y g := hxy ▸ funext hfg ▸ h

lemma prod {ι : Type*} (t : Finset ι) (a : ι → ℂ) (b : ι → s.I → ℂ)
    (h : ∀ j, s.Matches (a j) (b j)) :
    s.Matches (∏ j ∈ t, a j) (fun i => ∏ j ∈ t, b j i) := by
  choose v hv ha hb using h
  exact ⟨_, prod_mem (t := t) (fun j _ => hv j), by simp [ha], fun i => by simp [hb]⟩

lemma sum {ι : Type*} (t : Finset ι) (a : ι → ℂ) (b : ι → s.I → ℂ)
    (h : ∀ j, s.Matches (a j) (b j)) :
    s.Matches (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  choose v hv ha hb using h
  exact ⟨_, sum_mem (t := t) (fun j _ => hv j), by simp [ha], fun i => by simp [hb]⟩

end Matches

end Stage

namespace Config

variable (D : Config p)

/-- Local Euler factors, depleted at S. -/
def t (q : Primes) : ℤ := if q ∈ D.S then 0 else D.a q
def d (q : Primes) : ℤ := if q ∈ D.S then 0 else q.val

/-- Spherical or depleted Whittaker. -/
def localW (q : Primes) (y : ℚ_[q]ˣ) : ℂ := sphW q (D.t q) (D.d q) y

lemma localW_good (hq : q ∉ D.S) :
    D.localW q = sphW q (D.a q) q.val := by ext; simp [localW, t, d, hq]

lemma localW_unit {y} (hy : ordq q y = 0) : D.localW q y = 1 := by
  simp [localW, sphW, hy]

lemma localW_depleted (hq : q ∈ D.S) (y) :
    D.localW q y = if ordq q y = 0 then 1 else 0 := by
  rcases lt_trichotomy (ordq q y) 0 with h|h|h
  · simp [h.ne, localW, sphW, h.not_ge]
  · simp [h, localW_unit D h]
  · have : ∃ k, (ordq q y).toNat = k+1 := ⟨(ordq q y).toNat-1, by omega⟩
    obtain ⟨_|k, e⟩ := this <;> simp [h.ne', localW, sphW, h.le, e, t, d, hq, eulerCoeff_add_two]

lemma ne_p (hq : q ∉ D.S) : q ≠ p := by rintro rfl; exact hq D.p_mem

/-- Fixed levels needed at S after depletion. -/
def depth [Whittaker] (q : Primes) : ℕ :=
  if q ∈ D.S then (Whittaker.deplete q (D.b q)).choose else 0

end Config

namespace Stage

variable (s : Stage D n)

lemma not_mem_S (hq : q ∈ s.Q) : q ∉ D.S := Finset.disjoint_left.mp s.disjoint hq

/-- Target normalization. -/
def z (q : Primes) : ℂ := if q ∈ s.Q then 2 * (s.rep none).gap q ^ 2 else 1

variable [Whittaker]

/-- Desired local Whittaker functions. -/
structure LocalSystem (q : Primes) (w : s.I → GLq q → ℂ) : Prop where
  inModel : ∀ i, InModel ((s.e i).loc q)
    (Kp q (if q ∈ s.Q then 1 else D.depth q)) (w i)
  compat : ∀ y k, k ∈ K q → (q ∉ s.Q → k = 1) →
    s.Matches (s.z q * D.localW q y) (fun i => w i (a q y * k))
  unit : q ∉ s.Q → ∀ y, ordq q y = 0 → ∀ i, w i (a q y) = 1
  depleted : q ∈ D.S → ∀ y i, w i (a q y) = if ordq q y = 0 then 1 else 0

variable [Packets]

private lemma core (hq : q ∈ D.S) : ∃ w, s.LocalSystem q w := by
  have nQ : q ∉ s.Q := fun h => s.not_mem_S h hq
  have ex i : ∃ w, InModel ((s.e i).loc q) (Kp q (D.depth q)) w ∧
      ∀ y, w (a q y) = if ordq q y = 0 then 1 else 0 := by
    obtain ⟨f, hf, hne⟩ := Whittaker.exists_functional ((s.e i).generic q)
    obtain ⟨v, hv, h⟩ := (Whittaker.deplete q (D.b q)).choose_spec _ ((s.e i).generic q)
      (s.bounded i q hq) f hf hne
    rw [Config.depth, ite_eq_left hq]
    exact ⟨fun g => f (((s.e i).loc q).ρ g v), ⟨f, hf, hne, v, hv, fun _ => rfl⟩, h⟩
  choose w hw e using ex
  refine ⟨w, fun i => by simpa only [ite_eq_right nQ] using hw i,
    fun y k _ hk => ?_, fun _ y hy i => by rw [e, ite_eq_left hy], fun _ y i => e i y⟩
  rw [hk nQ, z, ite_eq_right nQ, one_mul, D.localW_depleted hq]
  simp_rw [mul_one, e]
  split
  · exact s.matches_one
  · exact s.matches_zero

private lemma normalized (e : Entry) (hg : e.Good q) :
    ∃ w, InModel (e.loc q) (K q) w ∧ ∀ y,
      w (a q y) = sphW q (e.T q) (q.val * e.S q) y := by
  obtain ⟨f, hf, hne⟩ := Whittaker.exists_functional (e.generic q)
  obtain ⟨v, hv, nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((e.good_iff q).mp hg)
  have fn := Whittaker.spherical_ne (e.generic q) hf hne hv nv
  let u := (f v)⁻¹ • v
  have hu : u ∈ (e.loc q).Fixed (K q) := Submodule.smul_mem _ _ hv
  refine ⟨fun g => f ((e.loc q).ρ g u), ⟨f, hf, hne, u, hu, fun _ => rfl⟩, fun y => ?_⟩
  simpa [u, fn] using Whittaker.spherical hf hu (e.T_loc hu) (e.S_loc hg _) y

omit [Whittaker] [Packets] in
lemma tests_sphW (hne : q ≠ p) (y) {t d}
    (ht : t ∈ s.tests) (hd : d ∈ s.tests) :
    (fun i => sphW q (t i) (d i) y) ∈ s.tests := by
  have eu k : (fun i => eulerCoeff (t i) (d i) k) ∈ s.tests := by
    induction k using Nat.twoStepInduction with
    | zero => simp_rw [eulerCoeff_zero]; exact one_mem _
    | one => simpa
    | more k ih₁ ih₂ =>
      simp_rw [eulerCoeff_add_two]
      exact sub_mem (mul_mem ht ih₂) (mul_mem hd ih₁)
  simp only [sphW, div_eq_mul_inv, ← inv_pow]
  split
  · exact mul_mem (eu _) (s.tests_base ((integral_inv_prime hne).pow _))
  · exact zero_mem _

private lemma ordinary (hq : q ∉ D.S) (nQ : q ∉ s.Q) : ∃ w, s.LocalSystem q w := by
  choose w hw e using fun i => normalized (s.e i) (s.good i q hq nQ)
  refine ⟨w, fun i => by simpa [nQ, Config.depth, hq] using hw i,
    fun y k _ hk => ?_, fun _ y hy i => by simp [e, sphW, hy],
    fun h => (hq h).elim⟩
  rw [hk nQ, z, ite_eq_right nQ, one_mul, D.localW_good hq]
  have ne := D.ne_p hq
  refine ⟨_, s.tests_sphW ne y (s.tests_tr (FrobQ q)) (s.tests_det (FrobQ q)), ?_, ?_⟩
  · rw [s.target_trace hq, s.target_det ne]
  · intro i
    have hg := s.good i q hq nQ
    rw [s.trace_packet i ne hg, s.det_packet i ne hg, mul_one, ← e]

variable [Theory] [Weighted]

omit [Whittaker] in
lemma pairs (hq : q ∈ s.Q) :
    ∃ α β : Option s.I → X q, (∀ i, TamePair (s.rep i) (α i) (β i)) ∧
      BothUnram (α none) (β none) ∧
      ∀ i, HasParam ((s.e i).loc q) (α (some i)) (β (some i)) := by
  have nS := s.not_mem_S hq
  obtain ⟨a, b, pair, hu⟩ := exists_pair_unram _ (s.target_unram nS)
  have ex i : ∃ α β : X q, TamePair (s.rep (some i)) α β ∧ HasParam ((s.e i).loc q) α β := by
    obtain ⟨x, y, h⟩ := s.dia i q hq
    obtain ⟨α, β, hp, ha, hb⟩ := (Types.dia_iff ((s.e i).generic q) _ x y).mp h
    have hc := (s.attached i).compat D.candidate.good (D.ne_p nS)
    exact ⟨α, β, ⟨⟨_, ha⟩, ⟨_, hb⟩, fun _ => hc.trace hp (isArt_art _),
      fun _ => hc.det_param hp (isArt_art _)⟩, hp⟩
  choose α β pairs hp using ex
  exact ⟨(Option.elim · a α), (Option.elim · b β), (fun | none => pair | some i => pairs i), hu, hp⟩

omit [Whittaker] [Packets] [Theory] [Weighted] in
lemma tests_symm {α β : Option s.I → X q}
    (h : ∀ i, TamePair (s.rep i) (α i) (β i)) (x y) :
    (fun i => α i x * β i y + β i x * α i y) ∈ s.tests := by
  convert mul_mem (s.tests_tr (loc q (art q (x/y)))) (s.tests_det (loc q (art q y))) using 1
  funext i
  have na := (α i).ne_zero y
  have nb := (β i).ne_zero y
  rw [Pi.mul_apply, (h i).trace, (h i).det, map_div, map_div]
  field_simp

open Jacquet in
private lemma auxiliary (iw : ∀ g : GLq q, ∃ (b : B q) (k : K q), g = b.val * k.val)
    (hq : q ∈ s.Q) : ∃ w, s.LocalSystem q w := by
  obtain ⟨α, β, hpair, hu, hp⟩ := s.pairs hq
  have nS := s.not_mem_S hq
  have gap : (fun i => localGap (α i) (β i)) ∈ s.tests :=
    (funext fun i => (hpair i).gap) ▸ s.tests_gap q
  obtain ⟨f, g, hf, hg, mem⟩ := exists_pair iw (D.ne_p nS) s.tests (fun h => s.tests_base h)
    α β (fun i => (hpair i).left) (fun i => (hpair i).right) (s.tests_symm hpair) gap
  refine ⟨fun i => pairFn (f (some i)) (g (some i)), ?_, ?_,
    fun h => (h hq).elim, fun h => (nS h).elim⟩
  · intro i
    rw [ite_eq_left hq]
    exact pairFn_inModel (hf _) (hg _) ((s.e i).generic q) (hp i)
  · intro y k hk _
    refine ⟨fun i => pairFn (f i) (g i) (a q y * k), mem _, ?_, fun i => rfl⟩
    have pi : loc q (art q (πq q)) = FrobQ q := by rw [FrobQ, Frob, prime_eq_pi]
    beta_reduce
    rw [pairFn_unram (hf _) (hg _) hu hk, ← (hpair none).trace, ← (hpair none).det, pi,
      s.target_trace nS, s.target_det (D.ne_p nS), z, ite_eq_left hq,
      D.localW_good nS, (hpair none).gap]

lemma exists_local (q : Primes)
    (iw : ∀ g : GLq q, ∃ (b : B q) (k : K q), g = b.val * k.val) :
    ∃ w, s.LocalSystem q w := by
  by_cases h : q ∈ D.S
  · exact s.core h
  by_cases hq : q ∈ s.Q
  · exact s.auxiliary iw hq
  exact s.ordinary h hq

end Stage

/-! ## Testing the weight -/

/-- Determinant formula on all Galois elements. -/
lemma det_weight [FrobeniusDensity] {r : GR GQ (OBar p)} {ρ : Res p} {e : Entry}
    (h : e.Attached ρ r) (g : GQ) :
    oToC p (r.det g).val =
      oToC p (algebraMap _ _ (cycQ p g).val) ^ (e.wt - 1) *
      e.f.eps (modCyc e.f.level g).val := by
  have tt : ∀ᶠ q in cofinite, q ≠ p ∧ e.Good q :=
    Eventually.and (Set.finite_singleton p).compl_mem_cofinite e.f.good_cofinite
  refine closure_minimal (t := {g | oToC p (r.det g).val =
      oToC p (algebraMap _ _ (cycQ p g).val) ^ (e.wt - 1) *
      e.f.eps (modCyc e.f.level g).val}) ?_ ?_ (dense_FrobQ _ tt g)
  · rintro _ ⟨q, k, ⟨hne, hq⟩, rfl⟩
    have conj {A : Type} [CommGroup A] (f : GQ →* A) :
        f (k * FrobQ q * k⁻¹) = f (FrobQ q) := by
      rw [map_mul, map_inv, map_mul, mul_comm (f k), mul_inv_cancel_right]
    rw [Set.mem_ofPred_eq, GR.det_conj, conj (cycQ p), conj (modCyc _), cycQ_FrobQ hne,
      modCyc_FrobQ hq, map_natCast, map_natCast, oToC_apply, h.det_frob hne hq, e.S_wt,
      ← mul_assoc, ← pow_succ']
    congr 2
    unfold Entry.wt
    omega
  · conv =>
      enter [1, 1, g]
      rw [← (ιp p).symm.injective.eq_iff, map_mul, map_pow, oToC_apply, oToC_apply,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    refine isClosed_eq (continuous_subtype_val.comp (Units.continuous_val.comp (GR.continuous_det h.continuous))) ?_
    have hc := continuous_subtype_val.comp ((continuous_algebraMap _ (OBar p)).comp
        (Units.continuous_val.comp (continuous_cycQ p)))
    exact (hc.pow (e.wt - 1)).mul (((isLocallyConstant_modCyc e.f.level).comp
        (fun u => (ιp p).symm (e.f.eps u.val))).continuous)

private lemma choose_weight_g (p : Primes) {x k : ℕ}
    (hx : x ≡ 1 [MOD p.val ^ (k+1)]) :
    ∃ g : GQ, (cycQ p g).val = x ∧
      ∀ n : ℕ, n ≠ 0 → n.factorization p.val ≤ k → modCyc n g = 1 := by
  have u : IsUnit (x : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast,
      (ZMod.natCast_eq_natCast_iff ..).mpr (hx.of_dvd (dvd_pow_self _ (by omega))), Nat.cast_one]
    exact one_ne_zero
  obtain ⟨i, hi, e⟩ := cyc_inertia_surjective p u.unit
  have cg : (cycQ p (loc p i)).val = x := by rw [cycQ_loc, e, u.unit_spec]
  refine ⟨_, cg, ?_⟩
  intro n hn h
  have : NeZero n := ⟨hn⟩
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p.val p.prop.ne_one
  have ak : a ≤ k+1 := le_trans
    ((p.prop.pow_dvd_iff_le_factorization hn).mp (dvd_mul_right ..))
    (le_trans h (Nat.le_succ k))
  apply Units.ext
  rw [Units.val_one]
  apply (ZMod.chineseRemainder ((p.prop.coprime_iff_not_dvd.mpr hm).pow_left a)).injective
  rw [map_one]
  let cr := ZMod.chineseRemainder ((p.prop.coprime_iff_not_dvd.mpr hm).pow_left a)
  have eq : cr.toRingHom = (ZMod.castHom (dvd_mul_right ..) _).prod
      (ZMod.castHom (dvd_mul_left ..) _) := Subsingleton.elim ..
  rw [show ⇑cr = ⇑cr.toRingHom from rfl, eq, RingHom.prod_apply, ZMod.castHom_apply, ZMod.castHom_apply]
  have free : modCyc m (loc p i) = 1 := modCyc_inertia _ hi hm
  rw [cast_modCyc (dvd_mul_right ..), cast_modCyc (dvd_mul_left ..), free, Units.val_one,
    ← cycQ_toZModPow, cg, map_natCast,
    (ZMod.natCast_eq_natCast_iff ..).mpr (hx.of_dvd (pow_dvd_pow _ ak)), Nat.cast_one]
  rfl

lemma Config.matches_weight [FrobeniusDensity] [Packets] [Theory] (D : Config p) :
    ∃ k, ∀ {n} (s : Stage D n) (x : ℕ), x ≡ 1 [MOD p.val ^ k] →
      s.Matches ((x : ℂ)^2) (fun i => (x : ℂ) ^ (s.e i).wt) := by
  obtain ⟨k, bound⟩ := Levels.kOne_bounded p (D.b p)
  refine ⟨k+1, fun {n} s x hx => ?_⟩
  obtain ⟨g, cg, triv⟩ := choose_weight_g p hx
  refine ⟨_, mul_mem (s.tests_base (Integral.natCast p x)) (s.tests_det g), ?_, ?_⟩
  · simp [Stage.rep, s.target, D.candidate.det_cyc, cg, sq]
  · intro i
    have low := ((s.e i).kOne_iff p k).mp (bound _ ((s.e i).generic p) (s.bounded i p D.p_mem))
    beta_reduce
    rw [Pi.mul_apply, Stage.rep, GR.det_map]
    change _ * oToC p ((s.r (some i)).det g).val = _
    rw [det_weight (s.attached i), triv _ (NeZero.ne _) low, cg, map_natCast, map_natCast,
      Units.val_one, map_one, mul_one, ← pow_succ']
    rw [Nat.sub_add_cancel (by unfold Entry.wt; omega)]

end OAI.NumberTheory.Transcendence.Modularity.Descent
