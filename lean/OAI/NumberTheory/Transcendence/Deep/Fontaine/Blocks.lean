module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Augment
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Block decomposition mod p

At exponent one, use blocks of p consecutive divided powers.
The power-lift map `tau` gives coefficients from R/p and is
additive. At full length we get an additive direct sum, with
generator γ_{pn} in block n.

-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S]
  [FontaineBase p R] [FontaineBase p S]

namespace Ainf

def shift₀ : Ainf p R →+* Red p R := θ₀.comp φ.symm.toRingHom

omit [FontaineBase p R] in
lemma shift₀_eq (x : Ainf p R) : shift₀ x = θ₀ (φ.symm x) := by rfl

omit [FontaineBase p R] in
lemma shift₀_φ (x : Ainf p R) : shift₀ (φ x) = θ₀ x := by
  rw [shift₀_eq,RingEquiv.symm_apply_apply]

omit [FontaineBase p R] in
lemma shift₀_pow (x : Ainf p R) : shift₀ x ^ p = θ₀ x := by
  rw [shift₀_eq,← θ₀_φ,RingEquiv.apply_symm_apply]

lemma shift₀_surj : Function.Surjective (shift₀ (p:=p) (R:=R)) := by
  intro y
  obtain ⟨x,rfl⟩ := θ₀_surj y
  exact ⟨_,shift₀_φ x⟩

def rootξ (e : Cyclo p R) : Red p R := shift₀ (ξ e)

omit [FontaineBase p R] in
lemma rootξ_eq (e : Cyclo p R) : rootξ e = shift₀ (ξ e) := by rfl

omit [FontaineBase p R] in
lemma rootξ_pow (e : Cyclo p R) : rootξ e ^ p = 0 := by
  rw [rootξ_eq,shift₀_pow,θ₀_ξ]

lemma rootξ_dvd (e : Cyclo p R) (x : Red p R) :
    rootξ e ∣ x ↔ x ^ p = 0 := by
  refine ⟨?_,?_⟩
  · rintro ⟨y,rfl⟩
    rw [mul_pow,rootξ_pow,zero_mul]
  · obtain ⟨a,rfl⟩ := shift₀_surj x
    rw [shift₀_pow,θ₀_zero e]
    rintro ⟨b,hb⟩
    have := map_dvd shift₀ hb
    rw [map_natCast,Red.kill,zero_dvd_iff,map_sub,map_mul,sub_eq_zero] at this
    exact ⟨_,this⟩

end Ainf

namespace PD

variable {L L' : ℕ∞}

lemma p_zero : (p : PD p R L 1) = 0 := by
  have := killed p R L 1
  rw [pow_one] at this
  exact this

lemma enat_one_le : (1 : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_rfl

lemma tau_one (L : ℕ∞) (x : Ainf p R) :
    tau L enat_one_le (Ainf.θ₀ x) = of L 1 (Ainf.φ x) := by
  rw [tau_of,pow_one]
  have := map_dvd (of L 1) (Ainf.φ_mod x)
  rw [map_natCast,p_zero,zero_dvd_iff,map_sub,map_pow,sub_eq_zero] at this
  exact this.symm

def block (L : ℕ∞) : Red p R →+* PD p R L 1 where
  __ := tau L enat_one_le
  map_zero' := tau_zero _ _
  map_add' x y := by
    obtain ⟨a,rfl⟩ := Ainf.θ₀_surj x
    obtain ⟨b,rfl⟩ := Ainf.θ₀_surj y
    rw [← map_add]
    change tau L enat_one_le _ = tau L enat_one_le _ + tau L enat_one_le _
    rw [tau_one,tau_one,tau_one,map_add,map_add]

lemma block_tau (x : Red p R) :
    block L x = tau L enat_one_le x := by rfl

lemma block_shift (x : Ainf p R) :
    block L (Ainf.shift₀ x) = of L 1 x := by
  rw [block_tau,Ainf.shift₀_eq,tau_one,RingEquiv.apply_symm_apply]

lemma block_root (e : Cyclo p R) :
    block L (Ainf.rootξ e) = of L 1 (Ainf.ξ e) := by
  rw [Ainf.rootξ_eq,block_shift]

lemma θ₀_block (hl : 0 < L) (x : Red p R) :
    θ₀ hl (by simp) (block L x) = x^p := by
  rw [block_tau,θ₀_tau,pow_one]

lemma map_block (f : R →+* S) (x : Red p R) :
    map p L 1 f (block L x) = block L (Red.map p f x) :=
  map_tau _ _ _ _

lemma lower_block (h : L' ≤ L) (x : Red p R) :
    lower h le_rfl (block L x) = block L' x :=
  lower_tau _ _ _ _

omit [FontaineBase p R] in
private lemma unit {i : ℕ} (h : i < p) :
    IsUnit (i.factorial : Red p R) := by
  have hp := Fact.out (p:=p.Prime)
  have co : p.Coprime i.factorial := by rwa [hp.coprime_iff_not_dvd,hp.dvd_factorial,not_le]
  have := co.isCoprime.map (Int.castRingHom (Red p R))
  rw [map_natCast,map_natCast,Red.kill] at this
  exact this.symm.isUnit_of_dvd (dvd_zero _)

section

variable (e : Cyclo p R) (n : ℕ)

def piece (L : ℕ∞) (e : Cyclo p R) (n : ℕ) : Red p R →+ PD p R L 1 where
  toFun x := block L x * γ L 1 e (p*n)
  map_zero' := by rw [map_zero,zero_mul]
  map_add' x y := by rw [map_add,add_mul]

lemma piece_eq (x) : piece L e n x = block L x * γ L 1 e (p*n) := by rfl

lemma piece_mem (x) : piece L e n x ∈ fil p R L 1 (p*n) := by
  rw [piece_eq]; exact Ideal.mul_mem_left _ _ (γ_mem ..)

lemma piece_first (x) : piece L e 0 x = block L x := by
  rw [piece_eq,mul_zero,γ_zero,mul_one]

lemma piece_mul (x y) :
    piece L e n (x*y) = block L x * piece L e n y := by
  rw [piece_eq,map_mul,mul_assoc,piece_eq]

lemma piece_root (i : ℕ) (x) :
    piece L e n (Ainf.rootξ e^i*x) = block L ((i.factorial : Red p R)*x) * γ L 1 e (p*n+i) := by
  induction i with
  | zero => simp [piece_eq]
  | succ i ih =>
    have step : of L 1 (Ainf.ξ e) * γ L 1 e (p*n+i) =
        ((i+1 : ℕ) : PD p R L 1) * γ L 1 e (p*n+i+1) := by
      have := (seq L 1 e).step (p*n+i)
      simpa only [seq_base,seq_g,Nat.cast_add,Nat.cast_mul,p_zero,zero_mul,zero_add] using this
    rw [pow_succ',mul_assoc,piece_mul,ih,block_root,mul_left_comm,step,← mul_assoc,
      mul_comm (block L _), Nat.factorial_succ,Nat.cast_mul,mul_assoc _ _ x,
      map_mul (block L) _ (_*x),map_natCast,Nat.add_assoc]

lemma piece_dvd_mem {i : ℕ} {x} (h : Ainf.rootξ e^i ∣ x) :
    piece L e n x ∈ fil p R L 1 (p*n+i) := by
  obtain ⟨y,rfl⟩ := h
  rw [piece_root]
  exact Ideal.mul_mem_left _ _ (γ_mem ..)

lemma piece_flag {i : ℕ} (hi : i ≤ p) (hl : (↑(p*n+i) : ℕ∞) ≤ L) (x) :
    piece L e n x ∈ fil p R L 1 (p*n+i) ↔ Ainf.rootξ e ^ i ∣ x := by
  refine ⟨fun hx => ?_, piece_dvd_mem e n⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have ht : (↑(p*n+i) : ℕ∞) < L :=
      lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)) hl
    obtain ⟨y,rfl⟩ := ih (Nat.le_of_succ_le hi) ht.le (fil_anti (Nat.le_succ _) hx)
    rw [piece_root] at hx
    have hz := (graded_ker e ht _).mp hx
    have hd := (θ₀_zero (zero_le.trans_lt ht) (by simp) _).mpr (fil_J _ _ _ _ hz)
    rw [θ₀_block,← Ainf.rootξ_dvd e] at hd
    rw [pow_succ]
    exact mul_dvd_mul_left _ ((unit hi).dvd_mul_left.mp hd)

lemma piece_zero (hl : (↑(p*n+p) : ℕ∞) ≤ L) {x}
    (hx : piece L e n x ∈ fil p R L 1 (p*n+p)) : x = 0 := by
  rwa [piece_flag e n le_rfl hl,Ainf.rootξ_pow,zero_dvd_iff] at hx

lemma piece_surj {i : ℕ} (hi : i < p) (a) :
    ∃ x, piece L e n x = of L 1 a * γ L 1 e (p*n+i) := by
  obtain ⟨b,hb⟩ := (unit hi).dvd (a:=Ainf.shift₀ a)
  exact ⟨_,(piece_root e n i b).trans (by rw [← hb,block_shift])⟩

lemma map_piece (f : R →+* S) (x) :
    map p L 1 f (piece L e n x) =
      piece L (e.map f) n (Red.map p f x) := by
  rw [piece_eq,map_mul,map_block,map_γ,piece_eq]

lemma lower_piece (h : L' ≤ L) (x) :
    lower h le_rfl (piece L e n x) = piece L' e n x := by
  rw [piece_eq,map_mul,lower_block,lower_γ,piece_eq]

end

lemma block_flag (e : Cyclo p R) {i : ℕ} (hi : i ≤ p) (hl : (i : ℕ∞) ≤ L) (x) :
    block L x ∈ fil p R L 1 i ↔ Ainf.rootξ e ^ i ∣ x := by
  simpa only [mul_zero,zero_add,piece_first] using piece_flag e 0 hi (L:=L) (by simpa) x

lemma block_ker (e : Cyclo p R) {i : ℕ} (hi : i ≤ p) (x) :
    block (i : ℕ∞) x = 0 ↔ Ainf.rootξ e ^ i ∣ x := by
  rw [← block_flag e hi le_rfl,fil_bot le_rfl]
  exact Iff.rfl

lemma block_inj (hl : (p : ℕ∞) ≤ L) :
    Function.Injective (block L (p:=p) (R:=R)) := by
  intro x y h
  apply sub_eq_zero.mp
  rw [← zero_dvd_iff,← Ainf.rootξ_pow (FontaineBase.root p R),
    ← block_flag _ le_rfl hl,map_sub,h,sub_self]
  exact zero_mem _

lemma block_surj (hl : L ≤ p) :
    Function.Surjective (block L (p:=p) (R:=R)) := by
  intro x
  let e := FontaineBase.root p R
  induction x using PD.induction e (Or.inl (ne_top_of_le_ne_top (by simp) hl)) with
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_,map_add _ x y⟩
  | term i a =>
    rcases lt_or_ge i p with hi | hi
    · simpa only [piece_first,mul_zero,zero_add] using piece_surj (L:=L) e 0 hi a
    · rw [γ_vanish _ _ _ (hl.trans (ENat.natCast_le_natCast.mpr hi)),mul_zero]
      exact ⟨0,map_zero _⟩

lemma block_bij : Function.Bijective (block (p : ℕ∞) (p:=p) (R:=R)) :=
  ⟨block_inj le_rfl,block_surj le_rfl⟩

/-! Infinite direct sum -/

private def plain (e : Cyclo p R) : (ℕ →₀ Red p R) →+ PD p R ⊤ 1 :=
  Finsupp.liftAddHom (piece ⊤ e)

variable (e : Cyclo p R)

private lemma plain_single (n x) :
    plain e (Finsupp.single n x) = piece ⊤ e n x :=
  Finsupp.liftAddHom_apply_single _ _ _

private lemma plain_surj : Function.Surjective (plain e) := by
  intro x
  induction x using PD.induction (N:=1) e (Or.inr (by simp)) with
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_,map_add _ x y⟩
  | term i a =>
    obtain ⟨x,hx⟩ := piece_surj (L:=⊤) e (i/p)
      (Nat.mod_lt i (Fact.out (p:=p.Prime)).pos) a
    rw [Nat.div_add_mod] at hx
    exact ⟨_, (plain_single ..).trans hx⟩

private lemma plain_mem (n : ℕ) (x : ℕ →₀ Red p R)
    (h : ∀ i < n, x i = 0) :
    plain e x ∈ fil p R ⊤ 1 (p*n) := by
  rw [plain,Finsupp.liftAddHom_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro i hi
  have le : n ≤ i := le_of_not_gt (fun lt => Finsupp.mem_support_iff.mp hi (h i lt))
  exact fil_anti (Nat.mul_le_mul_left p le) (piece_mem ..)

private lemma plain_flag (n : ℕ) (x : ℕ →₀ Red p R) :
    plain e x ∈ fil p R ⊤ 1 (p*n) ↔ ∀ i < n, x i = 0 := by
  refine ⟨fun hx => ?_,plain_mem e n x⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fil_anti (Nat.mul_le_mul_left p (Nat.le_succ n)) hx)
    intro i hi
    obtain lt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact h i lt
    have hm := plain_mem e (i+1) (x-Finsupp.single i (x i)) (by
      intro j hj
      rw [Finsupp.sub_apply,Finsupp.single_apply]
      obtain lt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hj)
      · rw [ite_eq_right lt.ne',h j lt,sub_self]
      · simp)
    have := sub_mem hx hm
    rw [map_sub,plain_single,sub_sub_cancel,Nat.mul_succ] at this
    exact piece_zero e _ le_top this

private lemma plain_inj : Function.Injective (plain e) := by
  intro x y h
  apply Finsupp.ext
  intro i
  have hm := (plain_flag e (i+1) (x-y)).mp (by rw [map_sub,h,sub_self]; exact zero_mem _)
  exact sub_eq_zero.mp (hm i (Nat.lt_succ_self _))

/-- Additive block decomposition. -/
def blocks : (ℕ →₀ Red p R) ≃+ PD p R ⊤ 1 :=
  AddEquiv.ofBijective (plain e) ⟨plain_inj e, plain_surj e⟩

lemma blocks_single (n x) :
    blocks e (Finsupp.single n x) = piece ⊤ e n x :=
  plain_single ..

lemma blocks_flag (n) (x : ℕ →₀ Red p R) :
    blocks e x ∈ fil p R ⊤ 1 (p*n) ↔ ∀ i < n, x i = 0 :=
  plain_flag ..

lemma map_blocks (f : R →+* S) (x) :
    map p ⊤ 1 f (blocks e x) =
      blocks (e.map f) (Finsupp.mapRange (Red.map p f) (map_zero _) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,Finsupp.mapRange_add (map_add _),map_add]
  | single => rw [Finsupp.mapRange_single,blocks_single,blocks_single,map_piece]

lemma blocks_smul (a : Red p R) (x : ℕ →₀ Red p R) :
    blocks e (a • x) = block ⊤ a * blocks e x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [smul_add,map_add,map_add,hx,hy,mul_add]
  | single => rw [Finsupp.smul_single,smul_eq_mul,blocks_single,blocks_single,piece_mul]

lemma blocks_coeff_map (f : R →+* S) (x : PD p R ⊤ 1) (n) :
    (blocks (e.map f)).symm (map p ⊤ 1 f x) n =
      Red.map p f ((blocks e).symm x n) := by
  obtain ⟨x,rfl⟩ := (blocks e).surjective x
  rw [map_blocks,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  exact Finsupp.mapRange_apply

end PD
end
end OAI.NumberTheory.Transcendence.Deep
