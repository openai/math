module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.BLog

/-!
# Boundedness and the log period

Finite jets of Ainf[T], T=[p♭]/p−1. This lattice contains A_cris
and has strict division by T. Use the unbounded coefficients of
log(1+T) to prove it is not in Frac(B_cris).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]

namespace PRoots

variable (r : PRoots p)

/-- [p♭]−p. -/
def zeta : Ainf p O := Ainf.teich r.seq.tilt - p

lemma θ_teich : Ainf.θ (Ainf.teich r.seq.tilt) = p := by
  rw [RootSeq.θ_tilt, seq_z, start, map_natCast]

lemma θ_zeta : Ainf.θ r.zeta = 0 := by
  rw [zeta, map_sub, θ_teich, map_natCast, sub_self]

/- Adapt `Ainf.θ_zero` to our generator. -/
open Ainf in
lemma zeta_dvd (y : Ainf p O) (hy : θ y = 0) : r.zeta ∣ y := by
  let sharp : Tilt p O →* PadicFinish p O := θ.toMonoidHom.comp teich
  have h : sharp (red r.zeta) = p := by
    rw [zeta, map_sub, red_teich, red_zero.mpr dvd_rfl, sub_zero]
    exact r.θ_teich
  obtain ⟨hreg, hdiv⟩ := FontaineBase.tiltKernel sharp
    (fun x => by change Red.of p _ (θ (teich x)) = _; rw [mod_θ, red_teich])
    (dvd_of_eq h.symm) (dvd_of_eq h)
  have strict : PA.Strict (p : Ainf p O) r.zeta :=
    ⟨regular p O, fun _ hx => red_zero.mp (hreg (by beta_reduce; rw [← map_mul, red_zero.mpr hx, mul_zero]))⟩
  refine strict.dvd_of_kernel (whole p O) θ r.θ_zeta
    (by rw [map_natCast]; exact PadicFinish.regular FontaineBase.regular) ?_ hy
  intro x hx
  have hx' : Tilt.atN 0 (red x) = 0 :=
    (Red.map_complete p O).1 (by rw [← mod_θ, hx, map_zero, map_zero])
  obtain ⟨t, ht⟩ := hdiv _ hx'
  exact ⟨teich t, red_eq.mp (by rw [map_mul,red_teich]; exact ht)⟩

def ofA (p : ℕ) [Fact p.Prime] : Ainf p (integers ℂ_[p]) →+* BD p :=
  (BD.inc p).toRingHom.comp BPos.of

lemma ofA_def (x : Ainf p O) : ofA p x = BD.inc p (BPos.of x) := rfl

lemma ofA_zeta : ofA p r.zeta = r.param * p := by
  rw [zeta, map_sub, map_natCast, param, sub_mul, one_mul, div_mul_cancel₀ _ (NeZero.ne _),
    BT.toBD_def, BT.pos_of]
  rfl

lemma inc_param : BD.inc p (r.bracket - 1) = r.param := by
  rw [map_sub, map_one, param_eq]

lemma parameter : BD.Parameter (r.bracket - 1) := by
  let e := FontaineBase.root p O
  apply BD.parameter_of_dvd (BDPlus.trait e)
  · rw [← BDPlus.θ_zero, map_sub, θ_bracket, map_one, sub_self]
  · have hz : r.bracket - 1 ∣ BPos.of r.zeta :=
      ⟨p, (BD.inj p) (by rw [← ofA_def, ofA_zeta, map_mul, inc_param, map_natCast])⟩
    rw [BDPlus.ξ_def]
    exact hz.trans (map_dvd BPos.of (r.zeta_dvd _ (Ainf.θ_ξ e)))

lemma shift_fil (i : ℤ) (x : BD p) :
    r.param * x ∈ BD.fil p (i+1) ↔ x ∈ BD.fil p i := by
  rw [add_comm, ← inc_param, ← BD.shift_fil r.parameter 1 i, zpow_one]

lemma param_ne : r.param ≠ 0 := r.inc_param ▸ BD.parameter_ne r.parameter

/-- Image of Ainf[T] plus Filⁿ. -/
def lattice (n : ℕ) : Subring (BD p) :=
  Subring.closure (insert r.param (Set.range (ofA p) ∪ (BD.fil p n : Set (BD p))))

lemma param_mem (n) : r.param ∈ r.lattice n :=
  Subring.subset_closure (Or.inl rfl)

lemma ofA_mem (n) (x) : ofA p x ∈ r.lattice n :=
  Subring.subset_closure (Or.inr (Or.inl ⟨x,rfl⟩))

lemma ofA_fil (x) : ofA p x ∈ BD.fil p 0 :=
  BD.inc_fil_zero _

lemma zp_mem (n) (x : ℤ_[p]) : algebraMap ℤ_[p] _ x ∈ r.lattice n := by
  simpa only [ofA_def, BPos.of_zp, AlgHom.map_algebraMap] using
    r.ofA_mem n (algebraMap _ _ x)

variable {x : BD p} {n : ℕ}

lemma mem_of_fil (hx : x ∈ BD.fil p n) : x ∈ r.lattice n :=
  Subring.subset_closure (Or.inr (Or.inr hx))

lemma lattice_anti : Antitone r.lattice :=
  fun _ _ h => Subring.closure_mono (Set.insert_subset_insert
    (Set.union_subset_union_right _ (BD.fil_anti p (by exact_mod_cast h))))

variable {r}

lemma fil_of_mem (hx : x ∈ r.lattice n) : x ∈ BD.fil p 0 := by
  have h : r.lattice n ≤ (BD.inc p).toRingHom.range := by
    rw [lattice, Subring.closure_le]
    rintro y (rfl|⟨z,rfl⟩|hy)
    · exact ⟨_, r.inc_param⟩
    · exact ⟨_, rfl⟩
    · exact (BD.fil_zero _).mp (BD.fil_anti p (Int.natCast_nonneg _) hy)

  exact (BD.fil_zero _).mpr (h hx)

lemma decomp (hx : x ∈ r.lattice (n+1)) :
    ∃ a, ∃ y ∈ r.lattice n, x = ofA p a + r.param * y := by
  rw [lattice] at hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl|⟨a,rfl⟩|hx
    · exact ⟨0, 1, one_mem _, by simp⟩
    · exact ⟨a, 0, zero_mem _, by simp⟩
    · refine ⟨0, x/r.param, r.mem_of_fil ?_, by rw [map_zero, zero_add, mul_div_cancel₀ _ r.param_ne]⟩
      rw [← r.shift_fil, mul_div_cancel₀ _ r.param_ne]
      simpa only [SetLike.mem_coe, Nat.cast_add, Nat.cast_one] using hx
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, 0, zero_mem _, by simp⟩
  | neg _ _ ih =>
    obtain ⟨a,y,hy,rfl⟩ := ih
    exact ⟨-a,-y,neg_mem hy, by rw [map_neg]; ring⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨a,y,hy,rfl⟩ := ih
    obtain ⟨b,z,hz,rfl⟩ := ih'
    exact ⟨a+b,y+z,add_mem hy hz, by rw [map_add]; ring⟩
  | mul x _ hx _ ih ih' =>
    obtain ⟨a,y,hy,h⟩ := ih
    obtain ⟨b,z,hz,rfl⟩ := ih'
    exact ⟨a*b,x*z+y*ofA p b,
      add_mem (mul_mem (r.lattice_anti (Nat.le_succ n) hx) hz) (mul_mem hy (r.ofA_mem _ _)),
      by rw [map_mul, h]; ring⟩

lemma θ_mul_param (hx : x ∈ BD.fil p 0) : BD.θ p (r.param * x) = 0 :=
  BD.θ_smaller (by simpa using BD.mul_fil r.param_fil hx)

lemma θ_integral (hx : x ∈ r.lattice (n+1)) : BD.θ p x ∈ O := by
  obtain ⟨a,y,hy,rfl⟩ := decomp hx
  rw [map_add, θ_mul_param (fil_of_mem hy), add_zero, ofA_def, BD.θ_inc, BDPlus.θ_of]
  exact Subtype.property _

lemma strict (hx₀ : x ∈ BD.fil p 0) (hx : r.param * x ∈ r.lattice (n+1)) :
    x ∈ r.lattice n := by
  obtain ⟨a,y,hy,h⟩ := decomp hx
  have hθ := congrArg (BD.θ p) h
  rw [θ_mul_param hx₀, map_add, θ_mul_param (fil_of_mem hy), add_zero,
    ofA_def, BD.θ_inc, BDPlus.θ_of] at hθ
  have hz : Ainf.θ a = 0 := by
    have h' : Ainf.full (PA.whole_int p ℂ_[p]) a = 0 := Subtype.ext hθ.symm
    rw [← Ainf.of_full (PA.whole_int p ℂ_[p]), h', map_zero]
  obtain ⟨b,rfl⟩ := r.zeta_dvd a hz
  rw [map_mul, ofA_zeta, mul_assoc, ← mul_add] at h
  rw [mul_left_cancel₀ r.param_ne h]
  exact add_mem (mul_mem (natCast_mem _ _) (r.ofA_mem n b)) hy

lemma strict_pow (hx₀ : x ∈ BD.fil p 0) (k : ℕ)
    (hx : r.param^k * x ∈ r.lattice (n+k)) : x ∈ r.lattice n := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hx
    refine ih (strict ?_ hx)
    simpa using BD.mul_fil (fil_of_mem (pow_mem (r.param_mem 0) k)) hx₀

lemma div_fil {i : ℤ} (hx : x ∈ BD.fil p i) (k : ℕ) : x / p^k ∈ BD.fil p i := by
  rw [div_eq_mul_inv, mul_comm]
  simpa [Algebra.smul_def] using BD.smul_fil ((p:Qpbar p)^k)⁻¹ hx

lemma sep_lattice (hx : ∀ k : ℕ, x / p^k ∈ r.lattice n) : x ∈ BD.fil p n := by
  have hx' : x ∈ r.lattice n := by simpa using hx 0
  induction n generalizing x with
  | zero => exact fil_of_mem hx'
  | succ n ih =>
    have hz : BD.θ p x = 0 := by
      have h : (⟨BD.θ p x, θ_integral hx'⟩ : O) = 0 := by
        refine (PA.whole_int p ℂ_[p]).sep fun k => ⟨⟨_,θ_integral (hx k)⟩, ?_⟩
        apply Subtype.ext
        have h := (BD.θ p).map_smul ((p:Qpbar p)^k) (x/p^k)
        rw [Algebra.smul_def, map_pow, map_natCast, mul_div_cancel₀ _ (pow_ne_zero k (NeZero.ne _)),
          Algebra.smul_def, map_pow, map_natCast] at h
        simpa using h
      exact congrArg Subtype.val h

    have hy₀ : x/r.param ∈ BD.fil p 0 := by
      rw [← r.shift_fil, mul_div_cancel₀ _ r.param_ne]
      exact (BD.θ_zero (fil_of_mem hx')).mp hz
    have hy (k : ℕ) : x/r.param/p^k ∈ r.lattice n := by
      apply strict (div_fil hy₀ k)
      rw [← mul_div_assoc, mul_div_cancel₀ _ r.param_ne]
      exact hx k
    have := (r.shift_fil _ _).mpr (ih hy (by simpa using hy 0))
    rw [mul_div_cancel₀ _ r.param_ne] at this
    simpa using this

def ofAC (p : ℕ) [Fact p.Prime] : AC p (integers ℂ_[p]) →+* BD p :=
  (BT.toBD p).toRingHom.comp BT.inc.toRingHom

lemma ofAC_def (x) : ofAC p x = BT.toBD p (BT.inc x) := rfl

lemma ofAC_of (x) : ofAC p (PD.of ⊤ ⊤ x) = ofA p x := by
  rw [ofAC_def, BT.inc_of, BT.toBD_def, BT.pos_of, ofA_def]

variable (r)

open DivSeq.Model in
lemma γ_mem (e : Cyclo p O) (n i : ℕ) : ofAC p (PD.γ ⊤ ⊤ e i) ∈ r.lattice n := by
  obtain ⟨a, ha⟩ := r.zeta_dvd _ (Ainf.θ_ξ e)
  have eq : ofAC p (PD.γ ⊤ ⊤ e i) =
      algebraMap ℤ_[p] _ (pDP p i) * (r.param * ofA p a)^i := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := BD p) |>.mpr i.factorial_ne_zero)
    rw [← mul_assoc (a := (i.factorial : BD p)), pDP_eq, ← map_natCast (ofAC p),
      ← map_mul, PD.γ_fac, map_pow, ofAC_of, ha, map_mul, ofA_zeta, ← mul_pow]
    ring
  rw [eq]
  exact mul_mem (r.zp_mem _ _) (pow_mem (mul_mem (r.param_mem _) (r.ofA_mem _ _)) _)

lemma ac_mem (n) (x) : ofAC p x ∈ r.lattice n := by
  suffices ∀ {m}, m ≤ n → ∀ {y}, y ∈ PD.fil p O ⊤ ⊤ m → ofAC p y ∈ r.lattice n from
    this (Nat.zero_le _) (PD.mem_zero x)
  intro m h
  induction h using Nat.decreasingInduction with
  | self =>
    intro y hy
    apply r.mem_of_fil
    rwa [ofAC_def, BT.toBD_fil, BT.inc_fil]
  | of_succ k hk ih =>
    intro y hy
    obtain ⟨a,h⟩ := PD.step (FontaineBase.root p O) hy
    have := ih h
    rw [map_sub, map_mul, ofAC_of] at this
    simpa only [sub_add_cancel] using
      add_mem this (mul_mem (r.ofA_mem _ a) (r.γ_mem (FontaineBase.root p O) _ k))

lemma low_coeff_mem (k n i : ℕ) (hi : i+1 < 2*p^(k+1)) (hne : i+1 ≠ p^(k+1)) :
    (p:BD p)^k / (i+1) ∈ r.lattice n := by
  have h : ((i+1:ℕ) : ℤ_[p]) ∣ (p:ℤ_[p])^k := by
    refine (ValuationRing.dvd_total _ _).elim id ?_
    rintro ⟨a, ha⟩
    rcases a.norm_le_one.lt_or_eq with h | h
    · have hh : (p:ℤ_[p])^(k+1) ∣ (↑(i+1:ℕ)) := by
        rw [ha, pow_succ]
        exact mul_dvd_mul_left _ ((PadicInt.norm_lt_one_iff_dvd _).mp h)
      refine False.elim (hne (Nat.eq_of_dvd_of_lt_two_mul (by omega) ?_ hi))
      have := (PadicInt.pow_p_dvd_int_iff (p := p) (k+1) (i+1:ℕ)).mp (by simpa using hh)
      exact_mod_cast this
    · rw [ha]
      rw [← PadicInt.isUnit_iff] at h
      simpa only [mul_one] using mul_dvd_mul_left ((p:ℤ_[p])^k) (show a ∣ 1 from h.dvd)
  obtain ⟨a, ha⟩ := h
  have eq := congrArg (algebraMap ℤ_[p] (BD p)) ha
  rw [map_pow, map_natCast, map_mul, map_natCast] at eq
  rw [← Nat.cast_one, ← Nat.cast_add, eq, mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero i)]
  exact r.zp_mem _ _

/-- Through length L+P, P=p^(k+1)>L: p^k log(1+T)
is lattice-integral except possibly the term at P, which has a
single p in the denominator. -/
lemma log_peak (k L : ℕ) (hL : L < p^(k+1)) :
    (p:BD p)^k * r.log - (-1:BD p)^(p^(k+1)-1) * r.param^(p^(k+1)) / p ∈
      r.lattice (L + p^(k+1)) := by
  let n := L + p^(k+1)
  let j := p^(k+1)-1
  have hj : j+1 = p^(k+1) := by unfold j; omega
  have hj' : j ∈ Finset.range n := Finset.mem_range.mpr (by dsimp [n]; omega)
  have h : r.log - _ ∈ r.lattice n :=
    r.mem_of_fil (BD.fil_anti p (by omega) (r.isLog n))
  replace h := mul_mem (pow_mem (natCast_mem (r.lattice n) p) k) h
  rw [mul_sub, ← Finset.add_sum_erase _ _ hj', mul_add, ← sub_sub,
    ← Nat.cast_one (R := BD p), ← Nat.cast_add (m := j), hj] at h
  have eq (b : BD p) : (p:BD p)^k * (b / ((p^(k+1):ℕ):BD p)) = b/p := by
    rw [Nat.cast_pow, pow_succ', ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (NeZero.ne _))]
  rw [Nat.cast_one, eq, Finset.mul_sum] at h
  have cancel {a b : BD p} (ha : a - b ∈ r.lattice n) (hb : b ∈ r.lattice n) : a ∈ r.lattice n :=
    by simpa using add_mem ha hb
  refine cancel h (sum_mem fun i hi => ?_)
  obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
  rw [Finset.mem_range] at hi
  rw [← mul_div_assoc, mul_comm ((p:BD p)^k), mul_div_assoc]
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem (r.param_mem _) _))
    (r.low_coeff_mem _ _ _ (by unfold n at hi; omega) (by omega))

lemma no_bounded (hx : ∀ n, x ∈ r.lattice n) (hm : ∀ n, r.log * x ∈ r.lattice n) : x = 0 := by
  suffices h : ∀ s n : ℕ, x / p^s ∈ r.lattice n from
    BD.sep (fun i => BD.fil_anti p (Int.self_le_toNat i) (sep_lattice (fun s => h s _)))
  intro s
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    intro L
    let k := L+s
    have hL : L < p^(k+1) := lt_of_le_of_lt (by dsimp [k]; omega)
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    apply strict_pow (div_fil (fil_of_mem (hx 0)) _) (p^(k+1))
    have hp := mul_mem (r.log_peak k L hL) (ih _)
    have heq : (p:BD p)^k * r.log * (x / p^s) = (p:BD p)^L * (r.log * x) := by
      unfold k
      rw [pow_add]
      have : (p:BD p) ≠ 0 := NeZero.ne _
      field_simp
    rw [sub_mul, heq, div_mul_div_comm, ← pow_succ', mul_div_assoc, mul_assoc] at hp

    replace hp := sub_mem (mul_mem (pow_mem (natCast_mem _ p) L) (hm _)) hp
    rw [sub_sub_cancel] at hp
    rcases neg_one_pow_eq_or (BD p) (p^(k+1)-1) with h | h
    · rwa [h, one_mul] at hp
    · rw [h, neg_one_mul] at hp
      simpa using neg_mem hp

end PRoots

def fracB (B : Subalgebra ℚ_[p] (BD p)) : IntermediateField ℚ_[p] (BD p) :=
  IntermediateField.adjoin ℚ_[p] (B : Set (BD p))

lemma mem_fracB {B : Subalgebra ℚ_[p] (BD p)} {x} (hx : x ∈ B) : x ∈ fracB B :=
  IntermediateField.mem_adjoin_of_mem _ hx

lemma fracB_clear {B : Subalgebra ℚ_[p] (BD p)} {x} (hx : x ∈ fracB B) :
    ∃ b ∈ B, b ≠ 0 ∧ x*b ∈ B := by
  rw [fracB, IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  by_cases h : b = 0
  · exact ⟨1, one_mem _, one_ne_zero, by rw [h, div_zero, zero_mul]; exact zero_mem _⟩
  exact ⟨b, hb, h, by rwa [div_mul_cancel₀ _ h]⟩

lemma PRoots.ac_t (e : Cyclo p O) : BD.t e ∈ ACBD p := by
  refine ⟨PD.t ⊤ ⊤ e, ?_⟩
  change BT.toBD p (BT.inc _) = _
  rw [BT.inc_t, BT.toBD_t]

lemma ACBD_clear {x} (hx : x ∈ BC p) : ∃ b ∈ ACBD p, b ≠ 0 ∧ x*b ∈ ACBD p := by
  let e := FontaineBase.root p O
  obtain ⟨n, y, hy⟩ := (BC.mem e _).mp hx
  obtain ⟨k, a, ha⟩ := BT.clear y
  refine ⟨(p:BD p)^k * BD.t e ^ n, mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (PRoots.ac_t _) _),
    mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (pow_ne_zero _ (BD.t_ne _)), a, ?_⟩
  change BT.toBD p (BT.inc a) = _
  rw [← ha, map_mul, map_pow, map_natCast, ← hy]; ring

lemma ACBD_frac_clear {x} (hx : x ∈ fracB (BC p)) :
    ∃ b ∈ ACBD p, b ≠ 0 ∧ x*b ∈ ACBD p := by
  obtain ⟨a,ha,hna,hx⟩ := fracB_clear hx
  obtain ⟨b,hb,hnb,hab⟩ := ACBD_clear ha
  obtain ⟨c,hc,hnc,hx⟩ := ACBD_clear hx
  refine ⟨a*b*c, mul_mem hab hc, mul_ne_zero (mul_ne_zero hna hnb) hnc, ?_⟩
  rw [show x*(a*b*c) = (x*a*c)*b by ring]
  exact mul_mem hx hb

lemma PRoots.log_not_frac (r : PRoots p) : r.log ∉ fracB (BC p) := by
  intro h
  obtain ⟨_,⟨a,rfl⟩,hne,b,hb⟩ := ACBD_frac_clear h
  exact hne (r.no_bounded (fun n => r.ac_mem n a) fun n => by
    rw [← hb]; exact r.ac_mem n b)

theorem BSGen.assemblyStep : BSGen := by
  intro p _ e
  obtain ⟨r⟩ : Nonempty (PRoots p) := inferInstance
  obtain ⟨κ,hκ,h⟩ := r.exists_kummer e
  exact ⟨r,κ,r.log,hκ,hκ.continuous,r.log_mem,r.log_fil,h,r.log_not_frac⟩

end OAI.NumberTheory.Transcendence.Deep
