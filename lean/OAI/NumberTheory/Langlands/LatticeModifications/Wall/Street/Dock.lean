module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Coin
public import OAI.NumberTheory.Langlands.WittFrobenius
import OAI.NumberTheory.Langlands.TeichMul

/-!
# Witt quotients in a prescribed depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open AG _root_.WittVector WittVector

structure Dock (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] where
  r : R
  fund : Token (teichmuller p r)

namespace Dock

open Langlands

variable {p : ℕ} [Fact p.Prime] {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (d : Dock p R) (e : Dock p S) (k : ℕ)

def all (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] : Dock p R :=
  ⟨0, Token.full (by simp)⟩

abbrev A := d.fund.Purse
abbrev pay := d.fund.pay
abbrev token := cut p k d.A
abbrev Slip := (d.token k).Purse
abbrev print : WittVector p R →+* d.Slip k := (d.token k).pay.comp d.pay

lemma print_surj : Function.Surjective (d.print k) :=
  (d.token k).surj.comp d.fund.surj

-- cf. WingDepth
lemma test [PerfectRing R p] (x : WittVector p R) :
    d.pay x = 0 ↔ ∀ i, d.r ∣ x.digit i := by
  rw [Token.ker]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [digit_teichmuller_mul]; exact dvd_mul_right ..
  · intro h
    choose z hz using h
    obtain ⟨y,hy⟩ := exists_digit (p := p) z
    refine ⟨y, ext_digit fun i => ?_⟩
    rw [digit_teichmuller_mul,hy,hz]

lemma reg [PerfectRing R p] [ZeroCast R p] : IsRegular (p : d.A) := by
  suffices h : IsRightRegular (p : d.A) by exact ⟨h.left_of_commute fun _ => Commute.all .., h⟩
  intro x y he
  rw [← sub_eq_zero]
  obtain ⟨z,hz⟩ := d.fund.surj (x - y)
  have h : d.pay (z * (p : WittVector p R)^1) = 0 := by
    rw [map_mul, pow_one, map_natCast, hz, sub_mul]
    exact sub_eq_zero.mpr he
  rw [test] at h
  rw [← hz, test]
  intro i; simpa only [digit_mul_pow_add] using h (i+1)

/-- Tag. -/
def bar (t : R) := d.pay ((p : WittVector p R) - teichmuller p t)

lemma bar_dvd (t : R) (h : d.r ∣ t^k) : d.bar t ∣ (p : d.A)^k := by
  have h0 : d.pay (teichmuller p t)^k = 0 := by
    rw [← map_pow, Token.ker, ← map_pow]
    exact map_dvd _ h
  unfold bar
  rw [map_sub, map_natCast]
  simpa only [h0, sub_zero] using sub_dvd_pow_sub_pow (p : d.A) (d.pay (teichmuller p t)) k

lemma reg_bar [PerfectRing R p] [ZeroCast R p] (t : R) (h : d.r ∣ t^k) :
    IsRegular (d.bar t) := by
  obtain ⟨_,h⟩ := d.bar_dvd k t h
  exact IsRegular.of_mul_left (h ▸ d.reg.pow k)

def along (f : R →+* S) (h : e.r ∣ f d.r) : d.A →+* e.A :=
  d.fund.map e.fund (WittVector.map f) (by
    rw [map_teichmuller]; exact map_dvd _ h)

@[simp] lemma along_pay (f : R →+* S) (h) (x) :
    d.along e f h (d.pay x) = e.pay (WittVector.map f x) := Token.map_pay ..

@[simp] lemma along_bar (f : R →+* S) (h) (t) :
    d.along e f h (d.bar t) = e.bar (f t) := by
  unfold bar
  rw [along_pay, map_sub (WittVector.map _), map_teichmuller, map_natCast]

lemma along_print (f : R →+* S) (h) (x) :
    trim p k (d.along e f h) (d.print k x) = e.print k (WittVector.map f x) := by
  unfold print; rw [RingHom.comp_apply, trim_pay, along_pay]; rfl

variable [ZeroCast R p] [ZeroCast S p]

def F : d.A →+* d.A :=
  d.along d (pfrob R p) (dvd_pow_self _ (Fact.out : p.Prime).ne_zero)

@[simp] lemma F_pay (x) : d.F (d.pay x) = d.pay (WittVector.map (pfrob R p) x) := d.along_pay ..

lemma F_print (x) :
    trim p k d.F (d.print k x) = d.print k (WittVector.map (pfrob R p) x) :=
  d.along_print ..

lemma along_F (f : R →+* S) (h) (x) :
    d.along e f h (d.F x) = e.F (d.along e f h x) := by
  obtain ⟨x, rfl⟩ := d.fund.surj x
  rw [F_pay, along_pay, along_pay, F_pay]
  apply congrArg e.pay
  ext i
  simp
  exact map_pow f _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock
