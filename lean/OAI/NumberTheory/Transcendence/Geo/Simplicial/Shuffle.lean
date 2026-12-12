module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Shuffle signs

`sh h f` is a sum over signed paths in an `a` by `b` rectangle,
testing each path by applying `f` to its two coordinate maps in Δ.
It's defined by recursion (prepend a step) rather than choosing
a type for paths.

We prove the boundary formula in functional form. For positive
dimensions it is `sh_boundary`; at dimension zero the shuffle
simplifies to a single term (`sh_zero_left`, `sh_zero_right`).
We also prove symmetry and associativity.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SC

open CategoryTheory SimplexCategory Simplicial Cx

variable {n a b c : ℕ}

namespace Sh

/-- Function underlying a map in Δ. -/
@[expose] def val (α : ⦋n⦌ ⟶ ⦋a⦌) : Fin (n+1) → Fin (a+1) :=
  α.toOrderHom

lemma ext {α β : ⦋n⦌ ⟶ ⦋a⦌} (h : ∀ i, val α i = val β i) :
    α = β :=
  SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ h)

@[simp] lemma val_id (i : Fin (n+1)) : val (𝟙 _) i = i := rfl

@[simp] lemma val_comp (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (n+1)) :
    val (α ≫ β) i = val β (val α i) := rfl

@[simp] lemma val_δ (j : Fin (n+2)) (i : Fin (n+1)) :
    val (δ j) i = j.succAbove i := rfl

/-- Prepend the vertex zero. -/
def stay (α : ⦋n⦌ ⟶ ⦋a⦌) : ⦋n+1⦌ ⟶ ⦋a⦌ :=
  mkHom {
    toFun := Fin.cons 0 (val α)
    monotone' := by
      intro i j hij
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.cons_succ]
          exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij)
  }

@[simp] lemma stay_zero (α : ⦋n⦌ ⟶ ⦋a⦌) : val (stay α) 0 = 0 := by
  simp [stay,val]

@[simp] lemma stay_succ (α : ⦋n⦌ ⟶ ⦋a⦌) (i : Fin (n+1)) :
    val (stay α) i.succ = val α i := by
  simp [stay,val]

/-- Prepend 0 and shift old vertices. -/
def step (α : ⦋n⦌ ⟶ ⦋a⦌) : ⦋n+1⦌ ⟶ ⦋a+1⦌ := stay (α ≫ δ 0)

@[simp] lemma step_zero (α : ⦋n⦌ ⟶ ⦋a⦌) : val (step α) 0 = 0 := stay_zero _

@[simp] lemma step_succ (α : ⦋n⦌ ⟶ ⦋a⦌) (i : Fin (n+1)) :
    val (step α) i.succ = (val α i).succ := by
  simp [step]

@[simp] lemma step_id : step (𝟙 ⦋n⦌) = 𝟙 _ :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

@[simp] lemma step_step (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) :
    step α ≫ step β = step (α ≫ β) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

@[simp] lemma step_stay (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) :
    step α ≫ stay β = stay (α ≫ β) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

lemma stay_comp (α : ⦋n⦌ ⟶ ⦋a⦌) {β : ⦋a⦌ ⟶ ⦋b⦌} (h : val β 0 = 0) :
    stay α ≫ β = stay (α ≫ β) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp [h], by simp⟩)

lemma δ_succ (i : Fin (n+2)) : δ i.succ = step (δ i) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

lemma δ_zero_step (α : ⦋n⦌ ⟶ ⦋a⦌) : δ 0 ≫ step α = α ≫ δ 0 :=
  ext (by simp)

lemma δ_zero_stay (α : ⦋n⦌ ⟶ ⦋a⦌) : δ 0 ≫ stay α = α :=
  ext (by simp)

end Sh

open Sh

@[expose] def collapse (n : ℕ) : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0

@[simp]
lemma comp_collapse (α : ⦋n⦌ ⟶ ⦋a⦌) : α ≫ collapse a = collapse n :=
  Subsingleton.elim _ _

@[simp]
lemma Sh.stay_collapse : stay (collapse n) = collapse (n+1) :=
  Subsingleton.elim _ _

@[simp]
lemma Sh.val_collapse (i : Fin (n+1)) : val (collapse n) i = 0 :=
  by rfl

abbrev Sh.Form (n a b : ℕ) (G : Type*) := (⦋n⦌ ⟶ ⦋a⦌) → (⦋n⦌ ⟶ ⦋b⦌) → G

variable {G : Type*} [AddCommGroup G]

/-- Signed shuffle recursion. -/
def sh : ∀ {a b n : ℕ}, a + b = n → Form n a b G → G
  | 0, b, n, h, f => f (collapse _) (eqToHom (by congr; omega))
  | a+1, 0, n, h, f => f (eqToHom (by congr; omega)) (collapse _)
  | _+1, _+1, 0, h, _ => by omega
  | a+1, b+1, n+1, h, f =>
      sh (by omega) (fun (α : ⦋n⦌ ⟶ ⦋a⦌) β => f (step α) (stay β)) +
      sign ((a+1:ℕ):ℤ) •
        sh (by omega) (fun α (β : ⦋n⦌ ⟶ ⦋b⦌) => f (stay α) (step β))
termination_by structural _ _ n => n

lemma sh_zero_left (h : 0+b=b) (f : Form b 0 b G) :
    sh h f = f (collapse _) (𝟙 _) := by rw [sh]; rfl

lemma sh_zero_right (h : a+0=a) (f : Form a a 0 G) :
    sh h f = f (𝟙 _) (collapse _) := by
  cases a with
  | zero =>
    rw [sh_zero_left, show collapse 0 = 𝟙 _ from Subsingleton.elim _ _]
  | succ a => rw [sh]; rfl

lemma sh_succ (h : (a+1)+(b+1)=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h f =
      sh (by omega) (fun α β => f (step α) (stay β)) +
      sign ((a+1:ℕ):ℤ) • sh (by omega) (fun α β => f (stay α) (step β)) := by
  rw [sh]

/-- Induction on a split `a+b=n`. -/
@[elab_as_elim]
lemma Sh.induction {P : ∀ a b n : ℕ, a+b=n → Prop}
    (left : ∀ b, P 0 b b (Nat.zero_add b))
    (right : ∀ a, P a 0 a rfl)
    (step : ∀ (a b n : ℕ) (h : (a+1)+(b+1)=n+1),
      P a (b+1) n (by omega) → P (a+1) b n (by omega) → P (a+1) (b+1) (n+1) h)
    (a b n : ℕ) (h : a+b=n) :
    P a b n h := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    apply left
  | succ n ih =>
    cases a with
    | zero => obtain rfl : b = n+1 := by omega
              apply left
    | succ a =>
      cases b with
      | zero => obtain rfl : a = n := by omega
                apply right
      | succ b => exact step a b n h (ih _ _ (by omega)) (ih _ _ (by omega))

lemma map_sh {G' : Type*} [AddCommGroup G']
    {F : Type*} [FunLike F G G'] [AddMonoidHomClass F G G']
    (g : F) (h : a+b=n) (f : Form n a b G) :
    g (sh h f) = sh h (fun α β => g (f α β)) := by
  induction a,b,n,h using Sh.induction with
  | left => rw [sh_zero_left, sh_zero_left]
  | right => rw [sh_zero_right, sh_zero_right]
  | step a b n h ha hb =>
    rw [sh_succ h, sh_succ h, map_add, map_zsmul, ha, hb]

lemma sh_add (h : a+b=n) (f g : Form n a b G) :
    sh h (f + g) = sh h f + sh h g := by
  induction a,b,n,h using Sh.induction with
  | left => rw [sh_zero_left, sh_zero_left, sh_zero_left]; rfl
  | right => rw [sh_zero_right, sh_zero_right, sh_zero_right]; rfl
  | step a b n h ha hb =>
    rw [sh_succ h, sh_succ h, sh_succ h]
    rw [add_add_add_comm (sh _ (fun α β => f (step α) (stay β))), ← smul_add]
    rw [← ha, ← hb]
    rfl

@[simp]
lemma sh_zero (h : a+b=n) : sh h (0 : Form n a b G) = 0 :=
  (AddMonoidHom.mk' (sh h) (sh_add h)).map_zero

@[expose]
def shAdd (G : Type*) [AddCommGroup G] (h : a+b=n) : Form n a b G →+ G :=
  AddMonoidHom.mk' (sh h) (sh_add h)

lemma sh_sub (h : a+b=n) (f g : Form n a b G) :
    sh h (f - g) = sh h f - sh h g := map_sub (shAdd G h) _ _

lemma sh_add' (h : a+b=n) (f g : Form n a b G) :
    sh h (fun α β => f α β + g α β) = sh h f + sh h g := sh_add h f g

lemma sh_zsmul (h : a+b=n) (z : ℤ) (f : Form n a b G) :
    sh h (fun α β => z • f α β) = z • sh h f :=
  map_zsmul (shAdd G h) z f

lemma sh_sum {ι : Type*} (h : a+b=n) (s : Finset ι) (f : ι → Form n a b G) :
    sh h (fun α β => ∑ i ∈ s, f i α β) = ∑ i ∈ s, sh h (f i) := by
  change _ = ∑ i ∈ s, shAdd G h (f i)
  rw [← map_sum]
  change _ = sh h _
  congr 1
  funext α β; rw [Finset.sum_apply, Finset.sum_apply]

lemma sh_congr (h : a+b=n) {f g : Form n a b G}
    (hfg : ∀ α β, val α 0 = 0 → val β 0 = 0 → f α β = g α β) :
    sh h f = sh h g := by
  cases a with
  | zero =>
    obtain rfl : b = n := by omega
    rw [sh_zero_left, sh_zero_left]
    exact hfg _ _ (by simp) rfl
  | succ a =>
    cases b with
    | zero =>
      obtain rfl : a+1 = n := by omega
      rw [sh_zero_right, sh_zero_right]
      exact hfg _ _ rfl (by simp)
    | succ b =>
      cases n with
      | zero => omega
      | succ n =>
        rw [sh_succ h, sh_succ h]
        have A : (fun (α : ⦋n⦌ ⟶ ⦋a⦌) β => f (step α) (stay β)) =
            (fun α β => g (step α) (stay β)) := by
          funext α β; exact hfg _ _ (by simp) (by simp)
        have B : (fun α β => f (stay α) (step β)) =
            (fun α β => g (stay α) (step β)) := by
          funext α β; exact hfg _ _ (by simp) (by simp)
        rw [A, B]

lemma sh_flip (h : a+b=n) (f : Form n a b G) :
    sh (by omega) (fun β α => f α β) = sign ((a:ℤ)*b) • sh h f := by
  induction a,b,n,h using Sh.induction with
  | left => rw [sh_zero_left, sh_zero_right]; simp
  | right => rw [sh_zero_right, sh_zero_left]; simp
  | step a b n h ha hb =>
    rw [sh_succ h, sh_succ]
    rw [hb (fun α β => f (stay α) (step β)), ha (fun α β => f (step α) (stay β))]
    rw [add_comm, smul_add]
    congr 1
    · rw [smul_smul, ← sign_add]
      congr 2
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [add_comm]
    · push_cast
      rw [mul_add, mul_one, sign_add, mul_smul, sign_smul_sign_smul]

section Assoc

variable {p q : ℕ}

private abbrev Tri (n a b c : ℕ) (G : Type*) :=
  (⦋n⦌ ⟶ ⦋a⦌) → (⦋n⦌ ⟶ ⦋b⦌) → (⦋n⦌ ⟶ ⦋c⦌) → G

private def left (hp : a+b=p) (hn : p+c=n)
    (f : Tri n a b c G) :=
  sh hp fun α β => sh hn fun μ γ => f (μ ≫ α) (μ ≫ β) γ

private def right (hq : b+c=q) (hn : a+q=n)
    (f : Tri n a b c G) :=
  sh hq fun β γ => sh hn fun α ν => f α (ν ≫ β) (ν ≫ γ)

private lemma left_rec (hp : a+1+(b+1)=p+1) (hn : p+1+(c+1)=n+1)
    (f : Tri (n+1) (a+1) (b+1) (c+1) G) :
    left hp hn f =
      left (p:=p) (by omega) (by omega) (fun α β γ => f (step α) (stay β) (stay γ)) +
      sign ((a+1:ℕ):ℤ) •
        left (p:=p) (by omega) (by omega) (fun α β γ => f (stay α) (step β) (stay γ)) +
      sign ((p+1:ℕ):ℤ) • left hp (by omega) (fun α β γ => f (stay α) (stay β) (step γ)) := by
  unfold left
  simp only [sh_succ hn, sh_add', sh_zsmul]
  congr 1
  · rw [sh_succ hp]
    simp only [step_step, step_stay]
  · congr 1
    apply sh_congr
    intro α β ha hb
    simp only [stay_comp _ ha, stay_comp _ hb]

private lemma right_rec (hq : b+1+(c+1)=q+1) (hn : a+1+(q+1)=n+1)
    (f : Tri (n+1) (a+1) (b+1) (c+1) G) :
    right hq hn f =
      right hq (by omega) (fun α β γ => f (step α) (stay β) (stay γ)) +
      sign ((a+1:ℕ):ℤ) •
        (right (q:=q) (by omega) (by omega) (fun α β γ => f (stay α) (step β) (stay γ)) +
        sign ((b+1:ℕ):ℤ) •
          right (q:=q) (by omega) (by omega) (fun α β γ => f (stay α) (stay β) (step γ))) := by
  unfold right
  simp only [sh_succ hn, sh_add', sh_zsmul]
  congr 1
  · apply sh_congr
    intro β γ hb hc
    simp only [stay_comp _ hb, stay_comp _ hc]
  · rw [sh_succ hq]
    simp only [step_step, step_stay]

lemma sh_assoc (hp : a+b=p) (hl : p+c=n) (hq : b+c=q) (hr : a+q=n)
    (f : (⦋n⦌ ⟶ ⦋a⦌) → (⦋n⦌ ⟶ ⦋b⦌) → (⦋n⦌ ⟶ ⦋c⦌) → G) :
    sh hp (fun α β => sh hl (fun μ γ => f (μ ≫ α) (μ ≫ β) γ)) =
      sh hq (fun β γ => sh hr (fun α ν => f α (ν ≫ β) (ν ≫ γ))) := by
  change left hp hl f = right hq hr f
  induction n using Nat.strong_induction_on generalizing a b c p q with
  | h n ih =>
    cases a with
    | zero =>
      obtain rfl : b = p := by omega
      obtain rfl : q = n := by omega
      simp [left, right, sh_zero_left]
    | succ a =>
      cases b with
      | zero =>
        obtain rfl : a+1 = p := by omega
        obtain rfl : c = q := by omega
        simp [left, right, sh_zero_left, sh_zero_right]
      | succ b =>
        cases c with
        | zero =>
          obtain rfl : p = n := by omega
          obtain rfl : b+1 = q := by omega
          simp [left, right, sh_zero_right]
        | succ c =>
          obtain _|p := p
          · omega
          obtain _|q := q
          · omega
          obtain _|n := n
          · omega
          rw [left_rec, right_rec, smul_add, ← add_assoc (right ..), smul_smul,
            show sign ((a+1:ℕ):ℤ) * sign ((b+1:ℕ):ℤ) = sign ((p+1:ℕ):ℤ)
              by rw [← sign_add, ← Nat.cast_add, hp]]
          congr 3
          all_goals apply ih n (Nat.lt_succ_self n)

end Assoc

section Boundary

private def flip (f : Form n a b G) : Form n b a G :=
  fun β α => f α β

private def horiz (f : Form (n+1) (a+1) b G) : Form n a b G :=
  fun α β => f (step α) (stay β)

private def vert (f : Form (n+1) a (b+1) G) : Form n a b G :=
  fun α β => f (stay α) (step β)

private def diag (f : Form (n+1) (a+1) (b+1) G) : Form n a b G :=
  fun α β => f (step α) (step β)

private lemma sh_expand (h : a+1+(b+1)=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h f = sh (by omega) (horiz f) +
      sign ((a+1:ℕ):ℤ) • sh (by omega) (vert f) :=
  sh_succ h f

private lemma sh_v (h : 0+(b+1)=n+1) (f : Form (n+1) 0 (b+1) G) :
    sh h f = sh (by omega) (vert f) := by
  obtain rfl : n = b := by omega
  rw [sh_zero_left, sh_zero_left, vert, step_id, stay_collapse]

private def alternating (f : Fin n → G) : G :=
  ∑ i, sign i.val • f i

private lemma alternating_succ (f : Fin (n+1) → G) :
    alternating f = f 0 - alternating (fun i => f i.succ) := by
  rw [alternating, Fin.sum_univ_succ, alternating]
  simp [sub_eq_add_neg]

private def dD (f : Form n a b G) : Form (n+1) a b G :=
  fun α β => alternating fun i => f (δ i ≫ α) (δ i ≫ β)
private def dH (f : Form n (a+1) b G) : Form n a b G :=
  fun α β => alternating fun i => f (α ≫ δ i) β
private def dV (f : Form n a (b+1) G) : Form n a b G :=
  fun α β => alternating fun i => f α (β ≫ δ i)

private def tailH (f : Form n (a+1) b G) : Form n a b G :=
  fun α β => alternating fun i => f (α ≫ δ i.succ) β
private def tailV (f : Form n a (b+1) G) : Form n a b G :=
  fun α β => alternating fun i => f α (β ≫ δ i.succ)

private lemma horiz_dD (f : Form (n+1) (a+1) b G) :
    horiz (dD f) = dH f + (tailH f - dD (horiz f)) := by
  funext α β
  rw [horiz, dD, alternating_succ, δ_zero_step, δ_zero_stay]
  simp only [δ_succ, step_step, step_stay]
  change _ - dD (horiz f) α β = dH f α β + _
  rw [dH, alternating_succ]
  change _ = (f _ _ - tailH f α β) + (tailH f α β - dD (horiz f) α β)
  rw [sub_add_sub_cancel]

private lemma dH_horiz (f : Form (n+1) (a+1+1) b G) :
    dH (horiz f) = horiz (tailH f) := by
  funext α β
  simp [horiz, dH, tailH, δ_succ]

private lemma dV_horiz (f : Form (n+1) (a+1) (b+1) G) :
    dV (horiz f) = diag f - horiz (tailV f) := by
  funext α β
  rw [dV, alternating_succ]
  have e (i : Fin (b+1)) : stay β ≫ δ i.succ = stay (β ≫ δ i.succ) :=
    stay_comp β (by simp)
  change _ = diag f α β - _
  simp only [horiz, tailV, e]
  rfl

private def residual (f : Form (n+1) (a+1) (b+1) G) : Form n a b G :=
  vert (tailH f) - (diag f - horiz (tailV f))

private lemma residual_flip (f : Form (n+1) (a+1) (b+1) G) :
    residual (flip f) = flip (residual f) := by
  funext β α
  change horiz (tailV f) α β - (diag f α β - vert (tailH f) α β) =
    vert (tailH f) α β - (diag f α β - horiz (tailV f) α β)
  rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub, add_comm]

/-- Boundary formula when the input form is of degree n. -/
private def Formula (G : Type*) [AddCommGroup G] (n : ℕ) : Prop :=
  ∀ {a b : ℕ} (h : a+1+(b+1)=n+1) (f : Form n (a+1) (b+1) G),
    sh h (dD f) = sh (by omega) (dH f) + sign ((a+1:ℕ):ℤ) • sh (by omega) (dV f)

private lemma dD_left (h : 0+(b+1)=n+1) (f : Form n 0 (b+1) G) :
    sh h (dD f) = sh (by omega) (dV f) := by
  obtain rfl : n = b := by omega
  rw [sh_zero_left, sh_zero_left]
  simp [dD, dV]

/- Compare boundary in the horizontal-step term with the horizontal boundary.
The residual contribution from both steps is symmetric, so it cancels. -/
private lemma formula_horiz (ih : Formula G n)
    (h : a + (b+1)=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h (horiz (dD f)) = sh h (dH f) + sign a • sh (by omega) (residual f) := by
  rw [horiz_dD, sh_add, sh_sub, residual]
  congr 1
  cases a with
  | zero =>
    rw [dD_left, dV_horiz, sh_v _ (tailH f), ← sh_sub]
    simp
  | succ a =>
    rw [ih, dH_horiz, dV_horiz, sh_expand _ (tailH f)]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← sh_sub]

private lemma sh_flip' (h : a+b=n) (f : Form n a b G) :
    sh (by omega) (flip f) = sign ((a:ℤ)*b) • sh h f :=
  sh_flip h f

private lemma formula_vert (ih : Formula G n)
    (h : a+1 + b=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h (vert (dD f)) = sh h (dV f) + sh (by omega) (residual f) := by
  have e := formula_horiz ih (by omega) (flip f)
  rw [residual_flip] at e
  change sh _ (flip (vert (dD f))) = sh _ (flip (dV f)) + _ at e
  have h' : a+b=n := by omega
  rw [sh_flip' h, sh_flip' h, sh_flip' h', smul_smul, ← sign_add] at e
  have z : (b:ℤ) + a*b = ((a+1:ℕ):ℤ) * b := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  rw [z, ← smul_add] at e
  rw [← sub_eq_zero, ← sign_smul_eq_zero (((a+1:ℕ):ℤ)*b), smul_sub, e, sub_self]

private lemma formula : Formula G n := by
  induction n with
  | zero => intro a b h; omega
  | succ n ih =>
    intro a b h f
    rw [sh_expand, formula_horiz ih, formula_vert ih, smul_add, add_add_add_comm]
    have cancel : ∀ x : G, sign a • x + sign ((a+1:ℕ):ℤ) • x = 0 := by simp
    rw [cancel, add_zero]

/-- Boundary of the shuffle, both dimensions positive. -/
lemma sh_boundary (h : a+1+(b+1)=n+1) (f : Form n (a+1) (b+1) G) :
    sh h (fun α β => ∑ i : Fin (n+2), sign i.val • f (δ i ≫ α) (δ i ≫ β)) =
      sh (by omega) (fun α β => ∑ i : Fin (a+2), sign i.val • f (α ≫ δ i) β) +
      sign ((a+1:ℕ):ℤ) •
        sh (by omega) (fun α β => ∑ i : Fin (b+2), sign i.val • f α (β ≫ δ i)) :=
  formula h f

end Boundary

section Cut

/-- Front `a`-face for a cut at `a`. -/
@[expose] def front (h : a+b=n) : ⦋a⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩

/-- Back `b`-face for a cut at `a`. -/
@[expose] def back (h : a+b=n) : ⦋b⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨a + i.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩

@[simp] lemma front_end : front (a:=a) (b:=0) rfl = 𝟙 _ :=
  ext fun _ => rfl

@[simp] lemma back_begin : back (Nat.zero_add b) = 𝟙 _ :=
  ext fun _ => Fin.ext (Nat.zero_add _)

lemma val_front (h : a+b=n) (i : Fin (a+1)) :
    val (front h) i = ⟨i.val, by omega⟩ :=
  rfl

lemma val_back (h : a+b=n) (i : Fin (b+1)) :
    val (back h) i = ⟨a+i.val, by omega⟩ :=
  rfl

private lemma front_succ (h : a+1+b=n+1) :
    front h = step (front (a:=a) (b:=b) (n:=n) (by omega)) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp [val_front], by intro; simp [val_front]⟩)

private lemma back_succ (h : a+1+b=n+1) :
    back h = back (a:=a) (b:=b) (n:=n) (by omega) ≫ δ 0 :=
  ext fun i => by simp [val_back]; omega

private lemma step_ne {α : ⦋a⦌ ⟶ ⦋a⦌} (h : α ≠ 𝟙 _) : step α ≠ 𝟙 _ := by
  intro e
  apply h
  apply Sh.ext
  intro i
  have := congrArg (fun f => val f i.succ) e
  simpa using this

private lemma front_stay_ne (h : a+1+b=n+1) {α : ⦋n⦌ ⟶ ⦋a+1⦌} (hα : val α 0 = 0) :
    front h ≫ stay α ≠ 𝟙 _ := by
  intro e
  rw [front_succ] at e
  have := congrArg (fun f => val f (Fin.succ 0)) e
  simp only [step_stay, stay_succ, val_comp, val_id] at this
  rw [show val (front (a:=a) (b:=b) (n:=n) (by omega)) 0 = 0 from rfl, hα] at this
  exact Fin.succ_ne_zero _ this.symm

lemma sh_null (h : a+b=n) {f : Form n a b G}
    (hf : ∀ α β, val α 0 = 0 → val β 0 = 0 → f α β = 0) :
    sh h f = 0 :=
  (sh_congr (g:=0) h hf).trans (sh_zero h)

/-- Alexander–Whitney on a shuffle: for the matching cut,
a test normalized on just the first factor suffices. -/
lemma sh_cut (h : a+b=n)
    (g : (⦋a⦌ ⟶ ⦋a⦌) → (⦋b⦌ ⟶ ⦋b⦌) → G)
    (hg : ∀ α β, α ≠ 𝟙 _ → g α β = 0) :
    sh h (fun α β => g (front h ≫ α) (back h ≫ β)) = g (𝟙 _) (𝟙 _) := by
  induction a,b,n,h using Sh.induction with
  | left =>
    rw [sh_zero_left, back_begin, Category.id_comp]
    congr 1
    exact Subsingleton.elim _ _
  | right =>
    rw [sh_zero_right, front_end, Category.id_comp]
    congr 1
    exact Subsingleton.elim _ _
  | step a b n h ih _ =>
    rw [sh_succ h]
    have e : a+1+b=n := by omega
    rw [sh_null e (fun α β hα _ => hg _ _ (front_stay_ne h hα)), smul_zero, add_zero]

    simp only [front_succ h, back_succ h, step_step, Category.assoc, δ_zero_stay]
    rw [ih (fun α β => g (step α) β) (fun _ _ he => hg _ _ (step_ne he)), step_id]

/-- The unequal-cuts vanishing (use normalization on both factors). -/
lemma sh_cut_ne {i j : ℕ} (h : a+b=n) (e : i+j=n) (ha : a ≠ i)
    (g : (⦋i⦌ ⟶ ⦋a⦌) → (⦋j⦌ ⟶ ⦋b⦌) → G)
    (left : ∀ α β, ¬ Mono α → g α β = 0)
    (right : ∀ α β, ¬ Mono β → g α β = 0) :
    sh h (fun α β => g (front e ≫ α) (back e ≫ β)) = 0 := by
  apply sh_null
  intro α β _ _
  rcases lt_or_gt_of_ne ha with hlt|hgt
  · apply left
    intro hm
    exact hlt.not_ge (le_of_mono (front e ≫ α))
  · apply right
    intro hm
    have := le_of_mono (back e ≫ β)
    omega

end Cut

end OAI.NumberTheory.Transcendence.SC
