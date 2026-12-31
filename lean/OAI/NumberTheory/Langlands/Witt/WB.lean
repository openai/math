module

public import OAI.NumberTheory.Langlands.Witt.WBBasic
public import OAI.NumberTheory.Langlands.Witt.Bracket
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.ArithmeticGeometry.Langlands.DeepComplete

/-!
# Functoriality of bounded Witt vectors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Witt
open scoped Bounded.SupNorm

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]
variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [NormPowClass S] [CharP S p] [PerfectRing S p]
variable {T : Type*} [NormedCommRing T] [IsUltrametricDist T] [NormOneClass T]
  [NormPowClass T] [CharP T p] [PerfectRing T p]

local notation "A" => WittVector p (unitBall R)

namespace Transport

omit [IsUltrametricDist R] [IsUltrametricDist S] [NormOneClass R] [NormOneClass S]
  [NormPowClass R] [NormPowClass S] [CharP R p] [CharP S p] [PerfectRing R p] [PerfectRing S p] in
lemma one (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : ∀ x, ‖f x‖ ≤ ‖x‖^(1 : ℝ) := by
  simpa

variable (p R)
omit [IsUltrametricDist R] [NormOneClass R]

lemma pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)

lemma fwd (x : R) : ‖(frobeniusEquiv R p).toRingHom x‖ ≤ ‖x‖^(p : ℝ) := by
  change ‖x^p‖ ≤ _
  rw [norm_pow_eq, Real.rpow_natCast]

lemma bwd (x : R) : ‖(frobeniusEquiv R p).symm.toRingHom x‖ ≤ ‖x‖^(p : ℝ)⁻¹ := by
  obtain ⟨y,rfl⟩ := (frobeniusEquiv R p).surjective x
  change ‖(frobeniusEquiv R p).symm _‖ ≤ ‖y^p‖ ^ _
  rw [RingEquiv.symm_apply_apply, norm_pow_eq, ← Real.rpow_natCast_mul (norm_nonneg _)]
  rw [mul_inv_cancel₀ (pos p).ne', Real.rpow_one]

end Transport

namespace Bounded

section map
variable (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)

variable (p) in
/-- Functoriality in a contraction. -/
def map : Bounded p R →ₐ[ℚ_[p]] Bounded p S :=
  transport p zero_lt_one f (Transport.one f hf)

@[simp] lemma digit_map (x : Bounded p R) (i : ℤ) :
    (map p f hf x).digit i = f (x.digit i) :=
  digit_transport ..

lemma norm_map_le (x : Bounded p R) : ‖map p f hf x‖ ≤ ‖x‖ := by
  simpa only [map, Real.rpow_one] using norm_transport_le zero_lt_one f (Transport.one f hf) x

@[simp] lemma map_teich (x : R) : map p f hf (teich p x) = teich p (f x) :=
  ext_digit fun i => by simp only [digit_map, digit_teich]; split <;> simp

lemma map_id (x : Bounded p R) : map p (RingHom.id R) (fun _ => le_rfl) x = x :=
  ext_digit fun i => by simp

lemma map_comp (g : S →+* T) (hg : ∀ x, ‖g x‖ ≤ ‖x‖) (x : Bounded p R) :
    map p (g.comp f) (fun x => (hg _).trans (hf x)) x = map p g hg (map p f hf x) :=
  ext_digit fun i => by simp

end map

lemma map_of (f : R →+* S) (hf) (x : Laurent p (unitBall R)) :
    map p f hf (of x) = of (Laurent.map (unitBall.map f hf) x) :=
  ext_digit fun i => by simp

/-- Witt Frobenius. -/
def frob : Bounded p R ≃+* Bounded p R :=
  RingEquiv.ofRingHom
    (transport p (Transport.pos p) _ (Transport.fwd p R)).toRingHom
    (transport p (inv_pos.mpr (Transport.pos p)) _ (Transport.bwd p R)).toRingHom
    (RingHom.ext fun x => ext_digit fun i => by simp)
    (RingHom.ext fun x => ext_digit fun i => by simp)

@[simp] lemma digit_frob (x : Bounded p R) (i : ℤ) :
    (frob x).digit i = x.digit i ^ p :=
  digit_transport (Transport.pos p) _ (Transport.fwd p R) x i

@[simp] lemma frob_teich (x : R) : frob (teich p x) = teich p (x^p) :=
  ext_digit fun i => by
    simp only [digit_frob, digit_teich]; split
    · rfl
    · exact zero_pow (Fact.out : p.Prime).ne_zero

lemma map_frob (f : R →+* S) (hf) (x : Bounded p R) :
    map p f hf (frob x) = frob (map p f hf x) :=
  ext_digit fun i => by simp

lemma frob_of (x : Laurent p (unitBall R)) :
    frob (of x) = of (Laurent.frob x) :=
  ext_digit fun i => by simp

@[simp] lemma norm_frob (x : Bounded p R) : ‖frob x‖ = ‖x‖^p := by
  rw [← Real.rpow_natCast]
  apply le_antisymm
  · exact norm_transport_le (Transport.pos p) _ (Transport.fwd p R) x
  · apply norm_le_of_transport (Transport.pos p)
      (fun _ : Unit => (frobeniusEquiv R p).toRingHom)
      (fun _ => Transport.fwd p R) _ x _ (fun _ => le_rfl)
    intro y b h
    have : ‖y^p‖ ≤ b := h ()
    rwa [Real.rpow_natCast, ← norm_pow_eq]

lemma norm_le_of_map {ι : Type*} (f : ι → (R →+* S)) (hf : ∀ i x, ‖f i x‖ ≤ ‖x‖)
    (h : ∀ x b, (∀ i, ‖f i x‖ ≤ b) → ‖x‖ ≤ b)
    (x : Bounded p R) (b : ℝ) (hx : ∀ i, ‖map p (f i) (hf i) x‖ ≤ b) :
    ‖x‖ ≤ b :=
  norm_le.mpr fun j => h _ _ fun i => by simpa using norm_le.mp (hx i) j

end Bounded

namespace WB

open ArithmeticGeometry.Langlands

section transport
variable {c : ℝ} (hc : 0 < c) (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖^c)

variable (p) in
/-- Functoriality in a map scaling depths. -/
def transport : WB p R →+* WB p S :=
  lift ((Bounded.transport p hc f hf).toRingHom.comp toBounded)
    (fun x i hi => by simp [x.digit_toBounded_neg _ hi])

@[simp] lemma toBounded_transport (x : WB p R) :
    toBounded (transport p hc f hf x) = Bounded.transport p hc f hf x.toBounded := by
  rw [transport, toBounded_lift]; rfl

@[simp] lemma digit_transport (x : WB p R) (i : ℕ) :
    (transport p hc f hf x).digit i = f (x.digit i) := by
  rw [← digit_toBounded, toBounded_transport, Bounded.digit_transport, digit_toBounded]

lemma norm_transport_le (x : WB p R) : ‖transport p hc f hf x‖ ≤ ‖x‖^c := by
  rw [← norm_toBounded, ← norm_toBounded x, toBounded_transport]
  exact Bounded.norm_transport_le ..

end transport

section map
variable (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)

variable (p) in
/-- Functoriality in a contraction. -/
def map : WB p R →+* WB p S :=
  transport p zero_lt_one f (Transport.one f hf)

@[simp] lemma digit_map (x : WB p R) (i : ℕ) :
    (map p f hf x).digit i = f (x.digit i) :=
  digit_transport ..

lemma norm_map_le (x : WB p R) : ‖map p f hf x‖ ≤ ‖x‖ := by
  simpa only [map, Real.rpow_one] using norm_transport_le zero_lt_one f (Transport.one f hf) x

@[simp] lemma map_teich (x : R) : map p f hf (teich p x) = teich p (f x) :=
  ext_digit fun i => by simp only [digit_map, digit_teich]; split <;> simp

lemma map_id (x : WB p R) : map p (RingHom.id R) (fun _ => le_rfl) x = x :=
  ext_digit fun i => by simp

lemma map_comp (g : S →+* T) (hg : ∀ x, ‖g x‖ ≤ ‖x‖) (x : WB p R) :
    map p (g.comp f) (fun x => (hg _).trans (hf x)) x = map p g hg (map p f hf x) :=
  ext_digit fun i => by simp

end map

lemma norm_le_of_map {ι : Type*} (f : ι → (R →+* S)) (hf : ∀ i x, ‖f i x‖ ≤ ‖x‖)
    (h : ∀ x b, (∀ i, ‖f i x‖ ≤ b) → ‖x‖ ≤ b)
    (x : WB p R) (b : ℝ) (hx : ∀ i, ‖map p (f i) (hf i) x‖ ≤ b) :
    ‖x‖ ≤ b :=
  norm_le.mpr fun j => h _ _ fun i => by simpa using norm_le.mp (hx i) j

/-- Witt Frobenius. -/
def frob : WB p R ≃+* WB p R :=
  RingEquiv.ofRingHom
    (transport p (Transport.pos p) _ (Transport.fwd p R))
    (transport p (inv_pos.mpr (Transport.pos p)) _ (Transport.bwd p R))
    (RingHom.ext fun x => ext_digit fun i => by simp)
    (RingHom.ext fun x => ext_digit fun i => by simp)

@[simp] lemma digit_frob (x : WB p R) (i : ℕ) :
    (frob x).digit i = x.digit i ^ p :=
  digit_transport (Transport.pos p) _ (Transport.fwd p R) x i

@[simp] lemma frob_teich (x : R) : frob (teich p x) = teich p (x^p) :=
  ext_digit fun i => by
    simp only [digit_frob, digit_teich]; split
    · rfl
    · exact zero_pow (Fact.out : p.Prime).ne_zero

lemma map_frob (f : R →+* S) (hf) (x : WB p R) :
    map p f hf (frob x) = frob (map p f hf x) :=
  ext_digit fun i => by simp

@[simp] lemma toBounded_map (f : R →+* S) (hf) (x : WB p R) :
    toBounded (map p f hf x) = Bounded.map p f hf x.toBounded :=
  toBounded_transport ..

@[simp] lemma toBounded_frob (x : WB p R) :
    toBounded (frob x) = Bounded.frob x.toBounded :=
  toBounded_transport (Transport.pos p) _ (Transport.fwd p R) _

@[simp] lemma norm_frob (x : WB p R) : ‖frob x‖ = ‖x‖^p := by
  rw [← norm_toBounded, toBounded_frob, Bounded.norm_frob, norm_toBounded]

@[simp] lemma witt_map (f : R →+* S) (hf) (x : WB p R) :
    witt (map p f hf x) = WittVector.map f x.witt :=
  WittVector.ext_digit fun i => by rw [WittVector.map_digit, digit_witt, digit_witt, digit_map]

@[simp] lemma witt_frob (x : WB p R) :
    witt (frob x) = Witt.frob x.witt :=
  WittVector.ext_digit fun i => by rw [Witt.digit_frob, digit_witt, digit_witt, digit_frob]

lemma map_of (f : R →+* S) (hf) (x : A) :
    map p f hf (of x) = of (WittVector.map (unitBall.map f hf) x) :=
  ext_digit fun i => by simp

lemma frob_of (x : A) : frob (of x) = of (Witt.frob x) :=
  ext_digit fun i => by simp

@[simp] lemma deep_of {x : A} {s : ℝ} : Deep p (of x) s ↔ x ∈ bracket p R s := by
  rw [Deep, norm_le, mem_bracket]
  simp only [digit_of]; rfl

instance [CompleteSpace R] : CompleteSpace (WB p R) := by
  apply complete_of_deep p
  intro x hx
  have h (s : ℝ) : ∃ a, of a = x (max s 0) - x 0 :=
    (norm_le_one_iff _).mp (deep_zero_iff.mp (hx (le_max_right _ _)))
  choose a ha using h
  obtain ⟨b,hb⟩ := bracket_complete a (by
    intro s t hst
    rw [← deep_of, map_sub, ha, ha, sub_sub_sub_cancel_right]
    exact (hx (max_le_max_right _ hst)).mono (le_max_left _ _))
  refine ⟨of b + x 0, fun s => ?_⟩
  apply Deep.trans _ (hx (le_max_left s 0))
  have := deep_of.mpr (hb s)
  rwa [map_sub, ha, sub_sub_eq_add_sub] at this

end WB
end OAI.NumberTheory.Langlands.Witt
