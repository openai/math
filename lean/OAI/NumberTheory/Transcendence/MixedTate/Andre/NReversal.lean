module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPD

/-! # Reversing Lefschetz strings -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {X : SP} {i j k l : ℤ}
variable {R : Type} [Field R] {L : X.H R 2}

abbrev Prim (L : X.H R 2) (n : ℕ) (u : X.H R ((X.dim : ℤ)-n)) : Prop := (op X R).Primitive X.dim L n u

lemma HL.ind (h : HL L) {P : X.H R i → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (str : ∀ n r : ℕ, r ≤ n → ∀ (e : r*2 + ((X.dim : ℤ)-n)=i) u,
      Prim L n u → P (pw L r e u))
    (x : X.H R i) : P x :=
  h.induction (low X R) zero add str x

lemma pw_pw (L : X.H R 2) (m n : ℕ) (a : m * 2 + j = k)
    (b : n * 2 + i = j) (x : X.H R i) :
    pw L m a (pw L n b x) = pw L (m+n) (by omega) x :=
  (CupOp.powMul_add ..).symm

lemma pw_vanish {n : ℕ} {u} (hu : Prim L n u) (m : ℕ) (hm : n < m)
    (a : m * 2 + ((X.dim : ℤ) - n) = i) :
    pw L m a u = 0 :=
  hu.powMul_eq_zero hm a

abbrev Rule (R : Type) := ℕ → ℕ → R

def Reverses (c : Rule R) (L : X.H R 2) (h : i+j = 2 * X.dim)
    (s : X.H R i →ₗ[R] X.H R j) : Prop :=
  ∀ n r : ℕ, (hr : r ≤ n) → ∀ (e : r*2 + ((X.dim : ℤ)-n)=i) u,
    Prim L n u → s (pw L r e u) = c n r • pw L (n-r) (by omega) u

def rev (c : Rule R) (L : X.H R 2) (h : i+j = 2 * X.dim) :
    X.H R i →ₗ[R] X.H R j :=
  Classical.epsilon (Reverses c L h)

lemma rev_str (hl : HL L) (c : Rule R) (h : i+j = 2 * X.dim) :
    Reverses c L h (rev c L h) := by
  exact Classical.epsilon_spec (p := Reverses c L h)
    (hl.exists_linear_string (low X R) (fun n r hr e => c n r • pw L (n-r) (by omega)))

lemma rev_uniq (hl : HL L) (c : Rule R) (h : i+j = 2 * X.dim) :
    ∃! s, Reverses c L h s := by
  refine ⟨_, rev_str hl c h, fun s hs => LinearMap.ext (fun x => ?_)⟩
  change Reverses c L h s at hs
  induction x using hl.ind with
  | zero => simp
  | add _ _ a b => rw [map_add, map_add, a, b]
  | str n r hr e u hu => rw [hs n r hr e u hu, rev_str hl c h n r hr e u hu]

section adjoint
variable [Kit] {H : X.H ℚ 2}

lemma pair_pw (L : X.H ℚ 2) (r : ℕ)
    (a : r * 2 + i = k) (b : r * 2 + j = l) (h : k+j = 2 * X.dim)
    (x : X.H ℚ i) (y : X.H ℚ j) :
    pair X h (pw L r a x) y = pair X (by omega) x (pw L r b y) :=
  congrArg _ (pw_assoc L r a b h x y)

lemma pair_off {n m : ℕ} {u v} (hu : Prim H n u) (hv : Prim H m v) (hne : n ≠ m)
    (r s : ℕ) (a : r*2 + ((X.dim : ℤ)-n) = i)
    (b : s*2 + ((X.dim : ℤ)-m) = j) (h : i+j = 2 * X.dim) :
    pair X h (pw H r a u) (pw H s b v) = 0 := by
  rcases lt_or_gt_of_ne hne with h' | h'
  · rw [← pair_pw H s rfl b (by omega), pw_pw, pw_vanish hu _ (by omega), map_zero]; rfl
  · rw [pair_pw H r a rfl, pw_pw, pw_vanish hv _ (by omega), map_zero]

lemma rev_pair (hl : HL H) (c : Rule ℚ) (h : i+j = 2 * X.dim)
    (x y : X.H ℚ i) :
    pair X (by omega) (rev c H h x) y = pair X h x (rev c H h y) := by
  induction x using hl.ind with
  | zero => simp
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  | str n r hr a u hu =>
    induction y using hl.ind with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | str m s hs b v hv =>
      rw [rev_str hl c h n r hr a u hu, rev_str hl c h m s hs b v hv,
        map_smul, LinearMap.smul_apply, map_smul]
      by_cases hnm : n = m
      · subst m
        obtain rfl : r = s := by omega
        rw [pair_pw H (n-r) _ rfl, pair_pw H r _ (show _ = (n-r : ℕ) * 2 + i by omega),
          pw_pw, pw_pw]
        simp only [Nat.sub_add_cancel hr, Nat.add_sub_of_le hr]
      · rw [pair_off hu hv hnm, pair_off hu hv hnm, smul_zero, smul_zero]

end adjoint

def wc : Rule ℚ := fun n r => (-1)^r * r.factorial / (n-r).factorial

abbrev W (L : X.H ℚ 2) (h : i+j = 2 * X.dim) : X.H ℚ i →ₗ[ℚ] X.H ℚ j :=
  rev wc L h

variable {H : X.H ℚ 2}

lemma W_spec (hl : HL H) (i : ℤ) : (op X ℚ).Weyl X.dim H i (W H (by omega)) :=
  rev_str hl wc _

lemma W_bijective (hl : HL H) (h : i+j = 2 * X.dim) : Bijective (W H h) := by
  obtain rfl : j = 2 * (X.dim : ℤ) - i := by omega
  exact (W_spec hl i).bijective hl (low X ℚ)

lemma W_scale (hl : HL H) {a : ℚ} (ha : a ≠ 0) (h : i+j = 2 * X.dim)
    (x : X.H ℚ i) :
    W (a • H) h x = a ^ ((X.dim : ℤ) - i) • W H h x := by
  obtain rfl : j = 2 * (X.dim : ℤ) - i := by omega
  have maps : (op X ℚ).Maps (op X ℚ) (fun k => AddMonoidHom.id _) := by
    intro _ _ _ _ _ _
    rfl
  have haL : HL (a • H) := hl.smul (isUnit_iff_ne_zero.mpr ha)
  exact maps.weyl ha rfl (RingHom.id _) (fun _ _ _ => rfl) haL (low X ℚ)
    (W_spec haL i) (W_spec hl i) x

lemma W_pair [Kit] (hl : HL H) (h : i+j = 2 * X.dim)
    (x y : X.H ℚ i) :
    pair X (by omega) (W H h x) y = pair X h x (W H h y) :=
  rev_pair hl wc h x y

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
