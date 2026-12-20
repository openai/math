module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Cover

/-!
# Integrality factor for spin traces

Our tolerance `b` from Glacier is taken as the order of GL₂ mod q.
When taking traces at arbitrarily deep levels, the large part of the
trace length is a power of q and can be ignored for integrality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

/-- Uniform tolerance. -/
def toll (q : Primes) := Nat.card (GL2 (ZMod (q.val ^ 1)))

lemma toll_pos (q) : 0 < toll q := Nat.card_pos

/-- Trace length c permits recovery up to b. -/
def Fees (q : Primes) (b c : ℕ) : Prop :=
  ∃ a : ℕ, c ∣ b * q.val ^ a

namespace Fees

variable {b c : ℕ}

lemma of_dvd (h : Fees q b c) (l : d ∣ c) : Fees q b d :=
  let ⟨_,m⟩ := h
  ⟨_,l.trans m⟩

lemma pay (h : Fees q b c) (cold : Cool q n) (kill : n • w = 0) :
    ∃ d : ℕ, d • (c • w) = b • w := by
  obtain one|lt := eq_or_lt_of_le (show 1 ≤ n from cold.pos)
  · subst n
    rw [one_smul] at kill
    exact ⟨0,by simp [kill]⟩
  obtain ⟨a,e,k⟩ := h
  obtain ⟨m,_,im⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((q.2.coprime_iff_not_dvd.mpr cold).pow_left a) lt
  have t := Nat.mod_add_div (q.val ^ a * m) n
  rw [im] at t
  refine ⟨e*m,?_⟩
  rw [← mul_smul,mul_comm _ c,← mul_assoc,← k,mul_assoc,← t,mul_smul,add_smul,
    one_smul,mul_smul,smul_comm n,kill,smul_zero,add_zero]

private lemma kernel {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : ∀ x, f x = 1 → IsUnit x) :
    Nat.card (GL2.map f).ker ∣ Nat.card R ^ 4 := by
  let K := f.toAddMonoidHom.ker
  let g (x : K × K × K × K) : (GL2.map f).ker := by
    have zero (a : K) : f a = 0 := a.property
    refine ⟨⟨1+x.1.1, x.2.1.1, x.2.2.1.1, 1+x.2.2.2.1, h _ (by simp [zero])⟩, ?_⟩
    rw [MonoidHom.mem_ker]
    ext <;> simp [zero]
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
      simp [g]
    rintro ⟨⟨a,b,c,d,_⟩,e⟩
    simp [MonoidHom.mem_ker,GL2.ext_iff] at e
    exact ⟨(⟨a-1, show f _ = 0 by simp [e]⟩,⟨b,e.2.1⟩,⟨c,e.2.2.1⟩,
      ⟨d-1, show f _ = 0 by simp [e]⟩),Subtype.ext (by simp [g])⟩
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_prod,Nat.card_prod,Nat.card_prod]
  rw [show ∀ k : ℕ, k*(k*(k*k)) = k^4 from fun _ => by ring]
  exact pow_dvd_pow_of_dvd K.card_addSubgroup_dvd_card 4

abbrev crop (q : Primes) (dn : 1 ≤ d) :=
  GL2.map (ZMod.castHom (pow_dvd_pow q.val dn) (ZMod (q.val ^ 1)))

lemma crop_res (dn : 1 ≤ d) (k : Kq q) :
    crop q dn (Kq.res q d k) = Kq.res q 1 k := by
  ext <;> exact castHom_residue q dn _

lemma crop_kernel (q) (dn : 1 ≤ d) : Fees q 1 (Nat.card (crop q dn).ker) := by
  refine ⟨d*4,?_⟩
  conv_rhs => rw [one_mul,pow_mul,← Nat.card_zmod (q.val ^ d)]
  apply kernel
  intro x
  obtain ⟨a,rfl⟩ : ∃ a, residue q d a = x := ⟨x.val,by simp⟩
  rw [castHom_residue q dn]
  exact fun h => ((isUnit_residue q 1 one_ne_zero a).mp (by simp [h])).map _

lemma total (q) (dn : 1 ≤ d) :
    Fees q (toll q) (Nat.card (GL2 (ZMod (q.val ^ d)))) := by
  obtain ⟨_,e⟩ := crop_kernel q dn
  rw [one_mul] at e
  rw [(crop q dn).ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv]
  exact ⟨_, mul_dvd_mul (Subgroup.card_subgroup_dvd_card _) e⟩

end Fees

namespace Page

variable (A : Page q)

/-- The integral spin motions at depth j, viewed at this page's depth. -/
def fleet (j : ℕ) : Subgroup (GL2 (ZMod (q.val ^ A.n))) :=
  stopDelta (((ball q j) ⊓ GL2.det.ker).map (Kq.res q A.n))

abbrev Fleet (j : ℕ) := ↥(A.fleet j)

instance (j : ℕ) : Fintype (A.Fleet j) := Fintype.ofFinite _

lemma fleet_size (pos : 1 ≤ A.n) (j) : Fees q (toll q) (Nat.card (A.Fleet j)) :=
  (Fees.total q pos).of_dvd (A.fleet j).card_subgroup_dvd_card

variable {j : ℕ}

def join (g : Reel q) (m : g.1 ∈ ball q j) : A.Fleet j :=
  ⟨Kq.res q A.n g.1, by rw [fleet,stopDelta_eq]; exact ⟨g.1,⟨m,g.2⟩,rfl⟩⟩

namespace Fleet

variable {A} (i : A.Fleet j)

lemma exists_reel : ∃ g : Reel q, g.1 ∈ ball q j ∧ Kq.res q A.n g.1 = i.1 := by
  rcases i with ⟨i,h⟩
  change i ∈ A.fleet j at h
  rw [fleet,stopDelta_eq] at h
  obtain ⟨_,⟨m,k⟩,e⟩ := h
  exact ⟨⟨_,k⟩,m,e⟩

def reel : Reel q := i.exists_reel.choose

lemma deep : i.reel.1 ∈ ball q j := i.exists_reel.choose_spec.1
lemma res : Kq.res q A.n i.reel.1 = i.1 := i.exists_reel.choose_spec.2

end Fleet

lemma fleet_one (pos : 1 ≤ A.n) : Fees q 1 (Nat.card (A.Fleet 1)) := by
  have le : A.fleet 1 ≤ (Fees.crop q pos).ker := by
    rw [fleet,stopDelta_eq]
    rintro _ ⟨_,⟨m,_⟩,rfl⟩
    rw [MonoidHom.mem_ker,Fees.crop_res]
    exact m
  exact (Fees.crop_kernel q pos).of_dvd (Subgroup.card_dvd_of_le le)

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
