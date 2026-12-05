module

public import OAI.Yamabe.Surgery.CoframeWedge

namespace OAI

/-! # Complex forms: real and imaginary parts; phase orbits -/

public section
noncomputable section
namespace Yamabe.Surgery

open Manifolds
open scoped ComplexConjugate

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m n : ℕ} (a b : Alternating E ℝ n) (e f : Alternating E ℂ n)

@[simp] theorem rePart_apply (v : Fin n → E) : rePart e v = (e v).re := rfl
@[simp] theorem imPart_apply (v : Fin n → E) : imPart e v = (e v).im := rfl
@[simp] theorem complex_apply (v : Fin n → E) : complex a v = ↑(a v) := rfl
@[simp] theorem conjPart_apply (v : Fin n → E) : conjPart e v = conj (e v) := rfl

theorem complex_ext {e f : Alternating E ℂ n} (hr : rePart e = rePart f) (hi : imPart e = imPart f) :
    e = f :=
  ContinuousAlternatingMap.ext fun _ =>
    Complex.ext (DFunLike.congr_fun hr _) (DFunLike.congr_fun hi _)

@[simp] theorem rePart_zero : rePart (0 : Alternating E ℂ n) = 0 := by
  ext v : 1; simp

theorem rePart_add : rePart (e + f) = rePart e + rePart f := by
  ext v : 1; simp

theorem rePart_sub : rePart (e - f) = rePart e - rePart f := by
  ext v : 1; simp

theorem rePart_neg : rePart (-e) = -rePart e := by
  ext v : 1; simp

theorem rePart_smul_real (r : ℝ) (e : Alternating E ℂ n) : rePart (r • e) = r • rePart e := by
  ext v : 1; simp

theorem pull_rePart (L : F →L[ℝ] E) (e : Alternating E ℂ n) :
    Alternating.pull L (rePart e) = rePart (e.pull L) := rfl

@[simp] theorem imPart_zero : imPart (0 : Alternating E ℂ n) = 0 := by
  ext v : 1; simp

theorem imPart_add : imPart (e + f) = imPart e + imPart f := by
  ext v : 1; simp

theorem imPart_sub : imPart (e - f) = imPart e - imPart f := by
  ext v : 1; simp

theorem imPart_neg : imPart (-e) = -imPart e := by
  ext v : 1; simp

theorem imPart_smul_real (r : ℝ) (e : Alternating E ℂ n) : imPart (r • e) = r • imPart e := by
  ext v : 1; simp

theorem pull_imPart (L : F →L[ℝ] E) (e : Alternating E ℂ n) :
    Alternating.pull L (imPart e) = imPart (e.pull L) := rfl

@[simp] theorem complex_zero : complex (0 : Alternating E ℝ n) = 0 := by
  ext v : 1; simp

theorem complex_add : complex (a + b) = complex a + complex b := by
  ext v : 1; simp

theorem complex_sub : complex (a - b) = complex a - complex b := by
  ext v : 1; simp

theorem complex_neg : complex (-a) = -complex a := by
  ext v : 1; simp

theorem complex_smul_real (r : ℝ) (a : Alternating E ℝ n) : complex (r • a) = r • complex a := by
  ext v : 1; simp

theorem pull_complex (L : F →L[ℝ] E) (a : Alternating E ℝ n) :
    Alternating.pull L (complex a) = complex (a.pull L) := rfl

@[simp] theorem conjPart_zero : conjPart (0 : Alternating E ℂ n) = 0 := by
  ext v : 1; simp

theorem conjPart_add : conjPart (e + f) = conjPart e + conjPart f := by
  ext v : 1; simp

theorem conjPart_sub : conjPart (e - f) = conjPart e - conjPart f := by
  ext v : 1; simp

theorem conjPart_neg : conjPart (-e) = -conjPart e := by
  ext v : 1; simp

theorem conjPart_smul_real (r : ℝ) (e : Alternating E ℂ n) : conjPart (r • e) = r • conjPart e := by
  ext v : 1; simp

theorem pull_conjPart (L : F →L[ℝ] E) (e : Alternating E ℂ n) :
    Alternating.pull L (conjPart e) = conjPart (e.pull L) := rfl

theorem rePart_smul (c : ℂ) (e : Alternating E ℂ n) :
    rePart (c • e) = c.re • rePart e - c.im • imPart e := by
  ext v : 1; simp

theorem imPart_smul (c : ℂ) (e : Alternating E ℂ n) :
    imPart (c • e) = c.re • imPart e + c.im • rePart e := by
  ext v : 1; simp

theorem conjPart_smul (c : ℂ) (e : Alternating E ℂ n) :
    conjPart (c • e) = conj c • conjPart e := by
  ext v : 1; simp

@[simp] theorem rePart_complex : rePart (complex a) = a := rfl
@[simp] theorem imPart_complex : imPart (complex a) = 0 := rfl
@[simp] theorem rePart_conjPart : rePart (conjPart e) = rePart e := rfl
@[simp] theorem imPart_conjPart : imPart (conjPart e) = -imPart e := rfl

@[simp] theorem conjPart_conjPart : conjPart (conjPart e) = e :=
  complex_ext (by simp) (by simp)

@[simp] theorem conjPart_complex : conjPart (complex a) = complex a :=
  complex_ext (by simp) (by simp)

@[simp] theorem rePart_complexPair : rePart (complexPair a b) = a := by
  simp [complexPair, rePart_add, rePart_smul]

@[simp] theorem imPart_complexPair : imPart (complexPair a b) = b := by
  simp [complexPair, imPart_add, imPart_smul]

@[simp] theorem complexPair_parts : complexPair (rePart e) (imPart e) = e :=
  complex_ext (by simp) (by simp)

@[simp] theorem complexPair_apply (v : Fin n → E) :
    complexPair a b v = ⟨a v,b v⟩ := by
  apply Complex.ext <;> simp [← rePart_apply, ← imPart_apply]

theorem pull_complexPair (L : F →L[ℝ] E) (a b : Alternating E ℝ n) :
    Alternating.pull L (complexPair a b) = complexPair (a.pull L) (b.pull L) := rfl

theorem conjPart_complexPair : conjPart (complexPair a b) = complexPair a (-b) :=
  complex_ext (by simp) (by simp)

/-- Required in addition to the real scalar law for `Alternating.pull`. -/
theorem pull_smul_complex (L : F →L[ℝ] E) (c : ℂ) (e : Alternating E ℂ n) :
    Alternating.pull L (c • e) = c • Alternating.pull L e := rfl

/-! ## Phase orbits -/

section
variable {A B : Type*} [MulAction ℂ A] [MulAction ℂ B]

theorem phaseOrbit_self (a : A) (b : B) :
    (a,b) ∈ phaseOrbit a b :=
  ⟨1, norm_one, by rw [one_smul, one_smul]⟩

theorem phaseOrbit_smul_mem (a : A) (b : B) {c : ℂ} (hc : ‖c‖ = 1) :
    (c • a, c • b) ∈ phaseOrbit a b := ⟨c, hc, rfl⟩

private theorem phaseOrbit_smul_subset (a : A) (b : B) {c : ℂ} (hc : ‖c‖ = 1) :
    phaseOrbit (c • a) (c • b) ⊆ phaseOrbit a b := by
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨d * c, by simp [hc,hd], by rw [mul_smul, mul_smul]⟩

theorem phaseOrbit_smul (a : A) (b : B) {c : ℂ} (hc : ‖c‖ = 1) :
    phaseOrbit (c • a) (c • b) = phaseOrbit a b := by
  refine Set.Subset.antisymm (phaseOrbit_smul_subset a b hc) ?_
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  simpa [inv_smul_smul₀ hn] using
    phaseOrbit_smul_subset (c • a) (c • b) (c := c⁻¹) (by simp [hc])

theorem phaseOrbit_of_mem {a : A} {b : B} {p : A × B}
    (hp : p ∈ phaseOrbit a b) :
    phaseOrbit p.1 p.2 = phaseOrbit a b := by
  obtain ⟨_,hc,rfl⟩ := hp
  exact phaseOrbit_smul a b hc

theorem phaseOrbit_eq_iff {a a' : A} {b b' : B} :
    phaseOrbit a b = phaseOrbit a' b' ↔ (a,b) ∈ phaseOrbit a' b' :=
  ⟨fun h => h ▸ phaseOrbit_self a b, fun h => phaseOrbit_of_mem h⟩

end

theorem image_pull_phaseOrbit (L : F →L[ℝ] E) (e : Alternating E ℂ m) (f : Alternating E ℂ n) :
    (fun p => (Alternating.pull L p.1, Alternating.pull L p.2)) '' phaseOrbit e f =
      phaseOrbit (e.pull L) (f.pull L) := by
  ext p : 1
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩
    exact ⟨c,hc,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,phaseOrbit_smul_mem e f hc,rfl⟩

theorem image_conjPart_phaseOrbit (e : Alternating E ℂ m) (f : Alternating E ℂ n) :
    (fun p => (conjPart p.1, conjPart p.2)) '' phaseOrbit e f =
      phaseOrbit (conjPart e) (conjPart f) := by
  ext p : 1
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩
    exact ⟨conj c, by simpa, by simp [conjPart_smul]⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,phaseOrbit_smul_mem e f (c := conj c) (by simpa),by simp [conjPart_smul]⟩

end Yamabe.Surgery

end

end

end OAI
