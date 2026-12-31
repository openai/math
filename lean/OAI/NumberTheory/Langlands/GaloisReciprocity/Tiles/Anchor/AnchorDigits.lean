module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor.AnchorBounds
public import Mathlib.Data.ZMod.Basic

/-!
# Coupling two different radices
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor

open Real

variable {N D : ℕ}

section

variable [NeZero N] [NeZero D]

def combine (N D : ℕ) [NeZero N] [NeZero D] :
    ZMod N × ZMod D ≃ Fin (N*D) :=
  (Equiv.prodCongr (ZMod.finEquiv N).symm.toEquiv
    (ZMod.finEquiv D).symm.toEquiv).trans finProdFinEquiv

lemma combine_val (x : ZMod N × ZMod D) :
    (combine N D x).val = x.2.val + D * x.1.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    cases D with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ d => rfl

/-- Reinterpret a two-digit number with the two radices interchanged. -/
def trade (N D : ℕ) [NeZero N] [NeZero D] :
    ZMod N × ZMod D ≃ ZMod D × ZMod N :=
  (combine N D).trans ((finCongr (mul_comm N D)).trans (combine D N).symm)

lemma trade_eq (x : ZMod N × ZMod D) :
    (trade N D x).2.val + N * (trade N D x).1.val =
      x.2.val + D * x.1.val := by
  rw [← combine_val, ← combine_val]
  simp [trade]

lemma trade_error (h : (D:ℝ) / N ≤ 1) (x : ZMod N × ZMod D) :
    |((trade N D x).1.val:ℝ) - D / (N:ℝ) * x.1.val| ≤ 1 := by
  have e := congrArg (fun n : ℕ => (n:ℝ)) (trade_eq x)
  push_cast at e
  have n := pos_cast N
  rw [div_le_one n] at h
  rw [abs_le]
  have w {d : ℕ} [NeZero d] (z : ZMod d) :
      0 ≤ (z.val:ℝ) ∧ (z.val:ℝ) < d :=
    ⟨by positivity, by exact_mod_cast ZMod.val_lt z⟩
  constructor <;> field_simp <;> linarith [w x.2, w (trade N D x).2]

end

/-- Unwrapped integer readings a,b on the same input. They correspond via
an affine map of slope D/N (ratio of radices), up to small error.
The offset depends only on a side reading o. -/
structure Slopes {X O : Type} {J : ℕ} (N D : ℕ) (a b : X → Fin J → ℤ)
    (o : X → O) (B : ℝ) : Prop where
  bound : ∃ f : O → Fin J → ℝ, ∀ x j,
    |b x j - (D / (N:ℝ) * (a x j:ℝ) + f (o x) j)| ≤ B

def wrap {X : Type} {J : ℕ} (N : ℕ) (a : X → Fin J → ℤ) (x : X) (j : Fin J) : ZMod N := a x j

namespace Slopes

variable {X O : Type} {J : ℕ} {a b : X → Fin J → ℤ} {o : X → O} {B B' : ℝ}

lemma mono (h : Slopes N D a b o B) (l : B ≤ B') : Slopes N D a b o B' :=
  let ⟨_,hf⟩ := h.bound
  ⟨_,fun x j => (hf x j).trans l⟩

lemma symm [NeZero N] [NeZero D] (h : Slopes N D a b o B) :
    Slopes D N b a o (N / (D:ℝ) * B) := by
  obtain ⟨f,hf⟩ := h.bound
  have n := pos_cast N
  have d := pos_cast D
  refine ⟨fun z j => -(N / (D:ℝ)) * f z j, fun x j => ?_⟩
  have e : (a x j:ℝ) - (N / (D:ℝ) * (b x j:ℝ) + -(N / (D:ℝ)) * f (o x) j)
      = -(N / (D:ℝ)) * (b x j - (D / (N:ℝ) * (a x j:ℝ) + f (o x) j)) := by
    field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (div_pos n d)]
  exact mul_le_mul_of_nonneg_left (hf x j) (by positivity)

private lemma floor_compat [NeZero N] (f : ℝ) (a a' : ℤ)
    (h : (a : ZMod N) = a') :
    (⌊D / (N:ℝ) * a + f⌋ : ZMod D) = ⌊D / (N:ℝ) * a' + f⌋ := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  obtain ⟨z,hz⟩ := h
  rw [sub_eq_iff_eq_add] at hz
  have n := pos_cast N
  have e : D / (N:ℝ) * a' + f = D / (N:ℝ) * a + f + ((D*z:ℤ):ℝ) := by
    rw [hz]; push_cast; field_simp; ring
  rw [e, Int.floor_add_intCast, add_sub_cancel_left]
  exact dvd_mul_right ..

abbrev Carry (B : ℝ) := Set.Icc (-(limit B : ℤ)) (limit B : ℤ)

lemma carry_card (B : ℝ) : Nat.card (Carry B) = 2 * limit B + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_Icc, Int.card_Icc]
  omega

lemma code [NeZero N] (h : Slopes N D a b o B) :
    ∃ c : X → O × (Fin J → Carry B),
      ∀ x y, wrap N a x = wrap N a y → c x = c y → wrap D b x = wrap D b y := by
  obtain ⟨f,hf⟩ := h.bound
  let d x j := D / (N:ℝ) * (a x j:ℝ) + f (o x) j
  let e x j : Carry B := ⟨b x j - ⌊d x j⌋, by
    have h₁ : |b x j - d x j| ≤ B := hf x j
    have h₂ := Int.floor_le (d x j)
    have h₃ := Int.lt_floor_add_one (d x j)
    have h₄ : B+1 ≤ limit B := Nat.le_ceil _
    have : -(limit B:ℝ) ≤ b x j - (⌊d x j⌋:ℝ) ∧
        b x j - (⌊d x j⌋:ℝ) ≤ limit B := by constructor <;> linarith [(abs_le.mp h₁)]
    rw [Set.mem_Icc]
    exact_mod_cast this⟩
  refine ⟨fun x => (o x,e x), ?_⟩
  intro x y h hc
  obtain ⟨ho,he⟩ := Prod.mk.inj hc
  funext j
  have p (z) : wrap D b z j = (e z j).val + ⌊d z j⌋ := by simp [wrap,e]
  rw [p x,p y,he]
  unfold d
  rw [ho, floor_compat _ _ _ (congrFun h j)]

end Slopes

/-- The affine error for the positive reading with radices coupled. -/
lemma trade_affine [NeZero N] [NeZero D] (le : (D:ℝ) / N ≤ 1)
    (x : ZMod N × ZMod D) {z z' E : ℝ} (diff : |D * (z'-z)| ≤ E) (f : ℝ) :
    let a : ℤ := x.1.val + ⌊N * z⌋
    let b : ℤ := (trade N D x).1.val + ⌊D * z' + f⌋
    |b - (D / (N:ℝ) * a + f)| ≤ E + 3 := by
  dsimp only
  push_cast
  have t := trade_error le x
  have n := pos_cast N
  have d := pos_cast D
  have u : 0 ≤ D * z - D / (N:ℝ) * ⌊N * z⌋ ∧ D * z - D / (N:ℝ) * ⌊N * z⌋ ≤ 1 := by
    have e : D / (N:ℝ) * (N * z) = D * z := by field_simp
    have p : 0 < D / (N:ℝ) := by positivity
    have w := mul_le_mul_of_nonneg_left (Int.floor_le (N*z)) p.le
    have v := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (N*z)) p
    constructor <;> linarith
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp diff, abs_le.mp t,
    Int.floor_le (D*z'+f), Int.lt_floor_add_one (D*z'+f)]

structure Trim (K : ℕ) (S T : ℝ) (N D P : ℕ) : Prop where
  digit (w : ℕ) : ((w % P : ℕ):ℝ) ≤ D * exp (-(K:ℝ)*T)
  gamma : D * (1/(N:ℝ)) ≤ exp (-(K:ℝ)*T)
  cost : log ((2*N / P + 1 : ℕ):ℝ) ≤ 3*S*T

lemma Enough.trim {K r : ℕ} {S T : ℝ} [NeZero N] (h : Enough K r S T)
    (c : Coarse K T N D) :
    ∃ P, Trim K S T N D P := by
  let x := D * exp (-(K:ℝ)*T)
  have n := pos_cast N
  have d := c.real_pos
  have t := h.tp
  have hp : 0 < x := by unfold x; positivity
  let P := ⌈x⌉₊
  have p : 0 < P := by unfold P; positivity
  refine ⟨P, ?_, ?_, ?_⟩
  · intro w
    exact (Nat.lt_ceil.mp (Nat.mod_lt w p)).le
  · rw [mul_one_div, div_le_iff₀ n, mul_comm _ (N:ℝ)]
    refine c.small.trans ?_
    gcongr
    linarith
  have b : ((2*N / P : ℕ):ℝ) ≤ 2*(N/x) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    calc
      _ ≤ ((2*N / P : ℕ):ℝ) * P := by gcongr; exact Nat.le_ceil _
      _ ≤ _ := by exact_mod_cast Nat.div_mul_le_self (2*N) P
  have e : N/x ≤ exp (2*S*T) := by
    rw [← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity)]
    unfold x
    rw [log_mul (by positivity) (by positivity), log_exp]
    linarith [c.ge,mul_le_mul_of_nonneg_right h.k t.le]
  rw [log_le_iff_le_exp (by positivity), show 3*S*T = 2*S*T+S*T by ring]
  push_cast
  refine le_trans ?_ (h.slack _ (by linarith [h.st]))
  linarith [exp_pos (2*S*T)]

def digit (N : ℕ) (u : ℝ) : ℕ := ⌊N+N*u⌋₊

lemma digit_le (N : ℕ) {u : ℝ} (hu : |u| ≤ 1) : digit N u ≤ 2*N := by
  apply Nat.floor_le_of_le
  push_cast
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (Nat.cast_nonneg (α:=ℝ) N)]

lemma digit_err {u v E : ℝ} (hu : |u| ≤ 1) (e : 0 ≤ E)
    (hv : (∃ k : ℤ, N*u = k) ∨ |v| ≤ E) :
    |v * (N + N*u - digit N u)| ≤ E := by
  have nn : 0 ≤ N + N*u := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (Nat.cast_nonneg (α:=ℝ) N)]
  unfold digit
  have p := Nat.floor_le nn
  have q := Nat.lt_floor_add_one (N + N*u)
  rcases hv with ⟨⟨k,eq⟩⟩ | h
  · let d := digit N u
    change (d:ℝ) ≤ _ at p
    change _ < (d:ℝ)+1 at q
    change |v * (_ - (d:ℝ))| ≤ _
    rw [eq] at p q ⊢
    have : (N:ℝ) + k = d := by
      have : (d:ℤ) ≤ N+k := by exact_mod_cast p
      have : (N:ℤ)+k < d+1 := by exact_mod_cast q
      exact_mod_cast (show (N:ℤ) + k = d by omega)
    rwa [this, sub_self,mul_zero,abs_zero]
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))).trans h

/-- The affine error when only a low-order part is used. -/
lemma low_affine [NeZero N] (y : ZMod N) (P : ℕ) {u v v' E : ℝ}
    (diff : |v - v'| ≤ 1/(N:ℝ)) (hu : |u| ≤ 1) (e : 0 ≤ E)
    (hv : (∃ k : ℤ, N*u = k) ∨ |v'| ≤ E) :
    let a : ℤ := y.val - ⌊N * (v * u)⌋
    let b : ℤ := y.val - ⌊N * (v' * (((digit N u % P : ℕ) : ℝ) / (N:ℝ)))⌋
    let f : ℝ := v' * (P * ((digit N u / P : ℕ) : ℝ) - N)
    |b - (N / (N:ℝ) * a + f)| ≤ 3 + E := by
  have n := pos_cast N
  dsimp only
  let l : ℝ := ((digit N u % P : ℕ) : ℝ)
  rw [div_self n.ne', one_mul, show N * (v' * (l/N)) = v' * l by field_simp]
  have uw : l + P * ((digit N u / P : ℕ) : ℝ) = digit N u := by
    unfold l; exact_mod_cast Nat.mod_add_div (digit N u) P
  have h : |N * ((v - v') * u)| ≤ 1 := by
    rw [abs_mul, abs_of_pos n, abs_mul]
    calc
      _ ≤ N * (1/(N:ℝ) * 1) := by gcongr
      _ = _ := by field_simp
  rw [eq_sub_iff_add_eq'.mpr uw]
  push_cast
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h, abs_le.mp (digit_err hu e hv),
    Int.floor_le (N*(v*u)), Int.floor_le (v'*l),
    Int.lt_floor_add_one (N*(v*u)), Int.lt_floor_add_one (v'*l)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
