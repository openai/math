module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Box
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Residue
public import OAI.NumberTheory.Langlands.FinPlace.Residue

/-! Arithmetic environment for marker signals. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open _root_.NumberField Inverse

variable {E : Type} [Field E] [NumberField E]

/-- The two places. -/
structure Dial (E : Type) [Field E] [NumberField E] where
  v : FinPlace E
  r : Readout E

namespace Dial
variable (d : Dial E)

abbrev Local := PitchLocal d.v
abbrev Word (n : ℕ) := ResRing d.v.Comp n
abbrev mark (n : ℕ) := reduction d.v n
abbrev real : d.Local →+* ℝ := d.r.σ.comp d.Local.subtype

def int : (𝓞 E) →+* d.Local :=
  (algebraMap _ E).codRestrict d.Local (fun x => integral_mem d.v x.prop)

lemma from_int (n : ℕ) (z : 𝓞 E) :
    d.mark n (d.int z) = d.v.resRingEquiv n (Ideal.Quotient.mk _ z) := by
  rw [FinPlace.resRingEquiv_mk]
  rfl

lemma card (n : ℕ) : Nat.card (d.Word n) = Ideal.absNorm (d.v.asIdeal ^ n) := by
  rw [← Nat.card_congr (d.v.resRingEquiv n).toEquiv]
  rfl


/-- Marker lifts with active and inactive budgets. -/
lemma lift : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ∀ b : ℝ, 0 < b → ∀ x : d.Word n, ∃ z : 𝓞 E,
    d.mark n (d.int z) = x ∧
    d.r.Box z 0 (C * (Nat.card (d.Word n) / b ^ d.r.dim)) (C*b) := by
  obtain ⟨C,hC,h⟩ := d.r.covering
  refine ⟨C,hC,fun n b hb x => ?_⟩
  obtain ⟨x,rfl⟩ := (d.v.resRingEquiv n).surjective x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  have nz : Ideal.absNorm (d.v.asIdeal ^ n) ≠ 0 := d.card n ▸ (Nat.card_pos (α := d.Word n)).ne'
  rw [Ne,Ideal.absNorm_eq_zero_iff] at nz
  obtain ⟨z,hz,bz⟩ := h ⟨d.v.asIdeal ^ n, by simpa using nz⟩
    (Nat.card (d.Word n) / b ^ d.r.dim) b (by positivity) hb.le
    (by rw [div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'), d.card]) x 0
  exact ⟨z, by rw [from_int]; exact congrArg _ (Ideal.Quotient.eq.mpr hz).symm,bz⟩

/-- Expense excludes the active place. -/
structure Paid (x : d.Local) (b : ℝ) : Prop where
  two : 2 ≤ b
  small : d.r.Small x b
  denom : ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ b ∧ IsIntegral ℤ (m * (x:E))

namespace Paid
variable {d} {x y : d.Local} {b c : ℝ}

lemma int (z : 𝓞 E) (hb : 2 ≤ b) (hz : d.r.Small z b) : d.Paid (d.int z) b :=
  ⟨hb,hz,⟨1,by decide,by norm_num; linarith,by rw [Nat.cast_one,one_mul]; exact z.prop⟩⟩

lemma neg (h : d.Paid x b) : d.Paid (-x) b := by
  obtain ⟨m,h1,h2,h3⟩ := h.denom
  exact ⟨h.two,fun w hw => (w.1.map_neg _).le.trans (h.small w hw),
    ⟨m,h1,h2, by simpa using h3.neg⟩⟩

lemma add (h : d.Paid x b) (k : d.Paid y c) : d.Paid (x+y) (b*c) := by
  have hb : b + c ≤ b*c := by nlinarith [h.two,k.two]
  obtain ⟨m,h1,h2,h3⟩ := h.denom
  obtain ⟨n,k1,k2,k3⟩ := k.denom
  refine ⟨by linarith [h.two,k.two],
    fun w hw => le_trans ((w.1.add_le _ _).trans (add_le_add (h.small w hw) (k.small w hw))) hb,
    m*n,by positivity,by push_cast; gcongr; linarith [h.two], ?_⟩
  push_cast
  rw [mul_add, mul_assoc, mul_left_comm (m:E), mul_assoc]
  exact ((isIntegral_natCast _).mul h3).add ((isIntegral_natCast _).mul k3)

lemma mul (h : d.Paid x b) (k : d.Paid y c) : d.Paid (x*y) (b*c) := by
  obtain ⟨m,h1,h2,h3⟩ := h.denom
  obtain ⟨n,k1,k2,k3⟩ := k.denom
  have : 0 ≤ b := by linarith [h.two]
  refine ⟨by nlinarith [h.two,k.two],fun w hw => ?_, m*n, by positivity, by push_cast; gcongr, ?_⟩
  · push_cast; rw [map_mul]; exact mul_le_mul (h.small w hw) (k.small w hw) (by positivity) this
  · push_cast; rw [mul_mul_mul_comm]; exact h3.mul k3

/-- Determinant bound when residue vanishes. -/
lemma gap (h : d.Paid x b) (hx : x ≠ 0) {n} (hz : d.mark n x = 0) :
    Nat.card (d.Word n) ≤ b * |d.real x| * (b*b)^d.r.dim := by
  obtain ⟨m,h1,h2,h3⟩ := h.denom
  let z : 𝓞 E := ⟨_,h3⟩
  have eq : d.int z = m * x := Subtype.ext (by push_cast; rfl)
  have nz : z ≠ 0 := fun he =>
    mul_ne_zero (show (m : d.Local) ≠ 0 by exact_mod_cast h1.ne') hx (by rw [← eq,he,map_zero])
  have mm : z ∈ d.v.asIdeal ^ n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (d.v.resRingEquiv n).injective
    rw [← from_int,eq,map_mul,hz,mul_zero,map_zero]

  have bz : d.r.Small z (b*b) := by
    intro w hw
    change w (m * (x:E)) ≤ _
    rw [map_mul, InfinitePlace.map_natCast]
    exact mul_le_mul h2 (h.small w hw) (by positivity) (by linarith [h.two])
  rw [d.card]
  apply (d.r.separation _ nz mm bz).trans
  change |d.real (d.int z)| * _ ≤ _
  rw [eq,map_mul,map_natCast,abs_mul, Nat.abs_cast]
  gcongr
  · exact pow_nonneg (mul_self_nonneg _) _

lemma unit_gap (h : d.Paid x b) (hx : x ≠ 0) :
    1 ≤ b * |d.real x| * (b*b)^d.r.dim := by
  have hc : Nat.card (d.Word 0) = 1 := by simp
  let := (Nat.card_eq_one_iff_unique.mp hc).1
  simpa [hc] using h.gap hx (n := 0) (Subsingleton.elim _ _)

end Paid
end Dial
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
