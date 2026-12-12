module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NKit
public import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip
public import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-! # Terminology for SP cohomology -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {X Y Z : SP} {i j k l m : ℤ}
variable {R : Type} [Field R]

abbrev op (X : SP) (R : Type) [Field R] : CupOp R (X.H R) := cupOp R X.pt

def pb (f : X.alg ⟶ Y.alg) : Y.H R i →ₗ[R] X.H R i := pullH R (f.an qc) i

@[simp] lemma pb_id (x : X.H R i) : pb (𝟙 X.alg) x = x := by simp [pb]

lemma pb_comp (f : X.alg ⟶ Y.alg) (g : Y.alg ⟶ Z.alg) (z : Z.H R i) :
    pb (f ≫ g) z = pb f (pb g z) := by
  unfold pb
  rw [SFT.comp_an, pullH_comp_apply]

lemma pb_cup (f : X.alg ⟶ Y.alg) (h : i + j = k) (x : Y.H R i) (y : Y.H R j) :
    pb f (cupH h x y) = cupH h (pb f x) (pb f y) := pullH_cupH ..

def one (X : SP) : X.H R 0 := constClass X.pt 1

@[simp] lemma pb_one (f : X.alg ⟶ Y.alg) : pb f (one Y) = (one X : X.H R 0) :=
  pullH_constClass ..

@[simp] lemma one_cup (x : X.H R i) : cupH (zero_add i) (one X) x = x := one_cupH _

@[simp] lemma cup_one (x : X.H R i) : cupH (add_zero i) x (one X) = x := cupH_one _

lemma h0 [Kit] (x : X.H R 0) : ∃ a : R, a • one X = x := by
  have := Kit.path X
  obtain ⟨a,rfl⟩ := (constEquiv X.pt R R).surjective x
  exact ⟨a, by simp [one, ← constClass_smul]⟩

lemma one_ne [Kit] (X : SP) : (one X : X.H R 0) ≠ 0 := by
  have := Kit.path X
  exact (map_ne_zero_iff _ (constEquiv X.pt R R).injective).mpr one_ne_zero

lemma low (X : SP) (R : Type) [Field R] :
    ∀ i : ℤ, i < 0 → Subsingleton (X.H R i) := cupOp_negative _ _

/-- Cup by powers of a degree-two class. -/
abbrev pw (L : X.H R 2) (r : ℕ) (h : r * 2 + i = j) : X.H R i →ₗ[R] X.H R j :=
  (op X R).powMul L r h

lemma pw_succ (L : X.H R 2) (r : ℕ) (h : (r+1 : ℕ) * 2 + i = j) (d : r * 2 + i = k)
    (x : X.H R i) :
    pw L (r+1) h x = cupH (by omega) L (pw L r d x) :=
  CupOp.powMul_succ ..

lemma pw_zero (L : X.H R 2) (x : X.H R i) :
    pw L 0 (show _ = i by omega) x = x :=
  CupOp.powMul_zero ..

lemma even_comm (hi : Even i) (h : i + j = k) (x : X.H R i) (y : X.H R j) :
    cupH h x y = cupH (by omega) y x := by
  rw [cupH_comm, Cx.sign_eq_of_even (j := 0) (by simpa using hi.mul_right j)]
  simp

lemma even_assoc (hi : Even i) (a : i + j = l) (b : i + k = m)
    {s : ℤ} (c : l + k = s) (x : X.H R i) (y : X.H R j) (z : X.H R k) :
    cupH c (cupH a x y) z = cupH (by omega) y (cupH b x z) := by
  rw [even_comm hi a, cupH_assoc _ b]

lemma pw_cup (L : X.H R 2) (r : ℕ) (a : i + j = k)
    (b : r * 2 + i = m) (c : r * 2 + k = l)
    (x : X.H R i) (y : X.H R j) :
    pw L r c (cupH a x y) = cupH (by omega) (pw L r b x) y := by
  induction r generalizing m l with
  | zero =>
    obtain rfl : m = i := by omega
    obtain rfl : l = k := by omega
    rw [pw_zero, pw_zero]
  | succ r ih =>
    rw [pw_succ _ _ _ rfl, pw_succ L r b rfl, ih rfl,
      cupH_assoc _ (show _ = r * 2 + k by omega)]

lemma pw_eq (L : X.H R 2) (r : ℕ) (a : r * 2 + i = j) (x : X.H R i) :
    pw L r a x = cupH a (pw L r (add_zero _) (one X)) x := by
  simpa using pw_cup L r (zero_add i) (add_zero _) a (one X) x

lemma pw_assoc (L : X.H R 2) (r : ℕ)
    (a : r * 2 + i = k) (b : r * 2 + j = m) (c : k + j = l)
    (x : X.H R i) (y : X.H R j) :
    cupH c (pw L r a x) y = cupH (by omega) x (pw L r b y) := by
  rw [pw_eq L r a, pw_eq L r b, even_assoc (by simp) a b]

/-- Extension to complex coefficients. -/
def cx : X.H ℚ i →ₗ[ℚ] X.H ℂ i := extendH ℚ ℂ _ _

lemma cx_inj (X : SP) (i : ℤ) : Injective (cx (X := X) (i := i)) :=
  extendH_injective ..

@[simp] lemma cx_one (X : SP) : cx (one X) = one X := by
  simp [cx, one]

lemma cx_pb (f : X.alg ⟶ Y.alg) (x : Y.H ℚ i) : cx (pb f x) = pb f (cx x) :=
  extendH_pullH ..

lemma cx_cup (h : i + j = k) (x : X.H ℚ i) (y : X.H ℚ j) :
    cx (cupH h x y) = cupH h (cx x) (cx y) :=
  extendH_cupH ..

lemma cx_pw (L : X.H ℚ 2) (r : ℕ) (h : r * 2 + i = j) (x : X.H ℚ i) :
    cx (pw L r h x) = pw (cx L) r h (cx x) :=
  (cupOp_extend ℚ ℂ).powMul L r h x

abbrev HL (L : X.H R 2) : Prop := (op X R).HardLefschetz X.dim L

lemma HL.top_bijective {L : X.H R 2} (h : HL L) :
    Bijective (pw L X.dim (show _ + (0:ℤ) = 2 * (X.dim : ℤ) by omega)) :=
  h.bijective X.dim _ (by omega)

lemma HL.top_span [Kit] {L : X.H R 2} (h : HL L) (x : X.H R (2 * X.dim)) :
    ∃ a : R, a • pw L X.dim (by omega) (one X) = x := by
  obtain ⟨x,rfl⟩ := h.top_bijective.surjective x
  obtain ⟨a,rfl⟩ := h0 x
  exact ⟨a, (map_smul _ _ _).symm⟩

lemma HL.top_rank [Kit] {L : X.H R 2} (h : HL L) :
    Module.finrank R (X.H R (2 * X.dim)) = 1 := by
  have := Kit.path X
  let e := (constEquiv X.pt R R).trans (LinearEquiv.ofBijective _ h.top_bijective)
  rw [← e.finrank_eq, Module.finrank_self]

lemma HL.high {L : X.H R 2} (h : HL L) (hi : 2 * (X.dim : ℤ) < i) :
    Subsingleton (X.H R i) := by
  let n := (i - X.dim).toNat
  have := low X R ((X.dim : ℤ) - n) (by dsimp [n]; omega)
  exact (h.bijective n (k := i) (by dsimp [n]; omega) rfl).surjective.subsingleton

lemma HL.zero [Kit] (h : HL (0 : X.H R 2)) : Subsingleton (X.H R 2) := by
  cases e : X.dim with
  | zero => exact h.high (by simp [e])
  | succ n =>
    have hh := (h.bijective (n+1) (j := 0) rfl (by omega)).injective
    exact (one_ne X (R := R) (hh (by rw [map_zero, pw_succ _ _ _ rfl,
      map_zero, LinearMap.zero_apply]))).elim

lemma HL.ne [Kit] {L : X.H R 2} (h : HL L) (hnt : Nontrivial (X.H R 2)) : L ≠ 0 := by
  rintro rfl
  have := h.zero
  obtain ⟨x,y,hxy⟩ := hnt
  exact hxy (Subsingleton.elim ..)

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
