module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsobarDefs
public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.UCusp.Satake

/-! Elementary isobar operations. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
  {n : ℕ} [NeZero n] (π : UCusp F n)

namespace TotalCusp

def dual (p : TotalCusp F) := of p.cusp.dual

@[simp] lemma rank_dual (p : TotalCusp F) : p.dual.rank = p.rank := rfl

@[simp] lemma dual_of : (of π).dual = of π.dual := rfl

end TotalCusp

namespace Isobar

variable (I J L : Isobar F) (p q : TotalCusp F)

/-- A single unitary cuspidal. -/
def Cuspidal : Prop := ∃ p, I = {p}

/-- Contragredient. -/
def dual : Isobar F := I.map TotalCusp.dual

/-- Unramified sum. -/
def Unramified (v : FinPlace F) : Prop :=
  ∀ p ∈ I, (p.cusp.loc v).Spherical

/-- Satake multiset, for use at unramified places. -/
def satake (v : FinPlace F) := I.bind fun p ↦ p.cusp.satake v

open Classical in
/-- Cuspidal multiplicity. -/
def mult : ℕ := I.count p

/-- Multiplicity pairing. -/
def pairing : ℕ := (I.map J.mult).sum

@[simp] lemma cuspidal_singleton : Cuspidal {p} := ⟨_,rfl⟩

@[simp] lemma cuspidal_of : (of π).Cuspidal := ⟨_,rfl⟩

lemma cuspidal_iff_card : I.Cuspidal ↔ I.card = 1 :=
  Multiset.card_eq_one.symm

lemma cuspidal_iff_of (hr : I.rank = n) : I.Cuspidal ↔ ∃ π : UCusp F n, I = of π := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [rank_singleton] at hr
    subst n
    exact ⟨p.cusp,rfl⟩
  · rintro ⟨π,rfl⟩; exact cuspidal_of π

@[simp] lemma of_inj (τ : UCusp F n) : of π = of τ ↔ π = τ := by simp [of]

@[simp] lemma dual_zero : dual (0 : Isobar F) = 0 := by simp [dual]

@[simp] lemma dual_add : dual (I + J) = I.dual + J.dual := by simp [dual]

@[simp] lemma dual_singleton : dual {p} = {p.dual} := by simp [dual]

@[simp] lemma dual_cons : dual (p ::ₘ I) = p.dual ::ₘ I.dual := by simp [dual]

@[simp] lemma dual_of : (of π).dual = of π.dual := by simp [of]

@[simp] lemma rank_dual : I.dual.rank = I.rank := by
  induction I using Multiset.induction <;> simp_all

variable (v : FinPlace F)

@[simp] lemma unramified_zero : Unramified 0 v := by simp [Unramified]

@[simp] lemma unramified_add : Unramified (I + J) v ↔ I.Unramified v ∧ J.Unramified v := by
  simp [Unramified, or_imp, forall_and]

@[simp] lemma unramified_singleton : Unramified {p} v ↔ (p.cusp.loc v).Spherical := by
  simp [Unramified]

@[simp] lemma unramified_cons :
    Unramified (p ::ₘ I) v ↔ (p.cusp.loc v).Spherical ∧ I.Unramified v := by
  simp [Unramified]

@[simp] lemma unramified_of : (of π).Unramified v ↔ (π.loc v).Spherical :=
  unramified_singleton _ _

@[simp] lemma satake_zero : satake 0 v = 0 := by simp [satake]

@[simp] lemma satake_add : satake (I + J) v = I.satake v + J.satake v := by simp [satake]

@[simp] lemma satake_singleton : satake {p} v = p.cusp.satake v := by simp [satake]

@[simp] lemma satake_cons : satake (p ::ₘ I) v = p.cusp.satake v + I.satake v := by simp [satake]

@[simp] lemma satake_of : (of π).satake v = π.satake v :=
  satake_singleton _ _

lemma mult_eq [DecidableEq (TotalCusp F)] : I.mult p = I.count p := by
  unfold mult
  congr

open Classical

@[simp] lemma mult_zero : mult 0 p = 0 := by simp [mult]

@[simp] lemma mult_add : mult (I + J) p = I.mult p + J.mult p := by simp [mult]

lemma mult_singleton [Decidable (p = q)] : mult {p} q = if p = q then 1 else 0 := by
  rw [mult, Multiset.count_singleton]; exact if_congr eq_comm rfl rfl

@[simp] lemma mult_singleton_self : mult {p} p = 1 := by rw [mult_singleton, ite_eq_left rfl]

lemma mult_pos : 0 < I.mult p ↔ p ∈ I := Multiset.count_pos

lemma mult_ext (h : ∀ p, I.mult p = J.mult p) : I = J := Multiset.ext.mpr h

lemma sum_map_eq_finsum {M : Type*} [AddCommMonoid M] (f : TotalCusp F → M) :
    (I.map f).sum = ∑ᶠ p, I.mult p • f p := by
  rw [finsum_eq_sum_of_support_subset _ (s := I.toFinset)]
  · simp_rw [mult]
    rw [Finset.sum_multiset_map_count]
  · rintro p (h : _ ≠ 0)
    by_contra hp
    apply h
    simp_all [mult]

@[simp] lemma pairing_zero : pairing 0 J = 0 := by simp [pairing]

@[simp] lemma pairing_add : pairing (I + J) L = I.pairing L + J.pairing L := by simp [pairing]

@[simp] lemma pairing_singleton : pairing {p} J = J.mult p := by simp [pairing]

lemma pairing_finsum : I.pairing J = ∑ᶠ p, I.mult p * J.mult p := by
  simp only [pairing, sum_map_eq_finsum, smul_eq_mul]

lemma pairing_comm : I.pairing J = J.pairing I := by
  simp only [pairing_finsum]
  exact finsum_congr fun _ ↦ mul_comm _ _

@[simp] lemma pairing_zero_right : I.pairing 0 = 0 := by rw [pairing_comm, pairing_zero]

@[simp] lemma pairing_add_right : I.pairing (J + L) = I.pairing J + I.pairing L := by
  rw [pairing_comm, pairing_add, pairing_comm J, pairing_comm L]

@[simp] lemma pairing_singleton_right : I.pairing {p} = I.mult p := by
  rw [pairing_comm, pairing_singleton]

lemma card_le_pairing : I.card ≤ I.pairing I := by
  induction I using Multiset.induction with
  | empty => simp
  | cons p I ih =>
    rw [Multiset.card_cons, ← Multiset.singleton_add]
    simp only [pairing_add, pairing_add_right, pairing_singleton, mult_singleton_self]
    omega

lemma pairing_self_eq_one : I.pairing I = 1 ↔ I.Cuspidal := by
  constructor
  · intro h
    rcases (card_le_pairing I).trans h.le |>.eq_or_lt with h'|h'
    · exact (cuspidal_iff_card I).mpr h'
    obtain rfl : I = 0 := Multiset.card_eq_zero.mp (by omega)
    simp at h
  · rintro ⟨p, rfl⟩
    rw [pairing_singleton, mult_singleton_self]

end Isobar
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
