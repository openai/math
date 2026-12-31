module

public import OAI.NumberTheory.Langlands.GM.RootBracket
public import OAI.NumberTheory.Langlands.GM.AdExp

/-!
# Root reflection, by explicit rank-one exponentials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


def cor (α : Weight G) : Ht G :=
  (2 / (wdot α α : ℂ)) • htOf α

lemma cor_self (ha : α ≠ 0) : cor α α = 2 := by
  simp only [cor, AddMonoidHom.smul_apply, htOf_apply, smul_eq_mul]
  exact div_mul_cancel₀ _ (by exact_mod_cast (wdot_pos ha).ne')

structure Twin (α : Weight G) where
  X : A
  Y : A
  left : Ray α X
  right : Ray (-α) Y
  ne : α ≠ 0
  relation : X*Y-Y*X = dHt (cor α)

open scoped ComplexOrder in
def rayTwin (h : Diadem G) (ha : α ≠ 0) (hx : Ray α X) (hne : X ≠ 0) : Twin α where
  X := X
  Y := ((2 / (wdot α α : ℂ)) / (X*Xᴴ).trace) • Xᴴ
  left := hx
  right := (hx.adj h).smul _
  ne := ha
  relation := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx.bracket_opposite h (hx.adj h),
      smul_smul, div_mul_cancel₀ _ (trace_pos hne).ne', cor, map_smul]

lemma Root.twin (h : Diadem G) (ha : Root α) : Nonempty (Twin α) :=
  let ⟨_,hx,hne⟩ := ha.vector
  ⟨rayTwin h ha.ne hx hne⟩

def reflectHt (α : Weight G) (z : Ht G) := z - z α • cor α

lemma reflect_invol (ha : α ≠ 0) (z : Ht G) :
    reflectHt α (reflectHt α z) = z := by
  simp only [reflectHt, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul,
    cor_self ha]
  rw [show z α - z α * 2 = -(z α) by ring, neg_smul]
  abel

lemma Shift.ad_dHt (hx : Shift (eps G) α X) (z : Ht G) (s : ℂ) :
    adG (uexp (s•X)) (dHt z) = dHt z - (s * z α) • X := by
  have e : X*dHt z - dHt z*X = -(z α) • X := by
    rw [neg_smul, ← Shift.iff_dHt.mp hx z, neg_sub]
  rw [adExp1 e ((Commute.refl X).smul_right _), smul_smul, mul_neg, neg_smul, sub_eq_add_neg]

namespace Twin

variable (p : Twin α)

def x (s : ℂ) := uexp (s • p.X)
def y (s : ℂ) := uexp (s • p.Y)

def n := p.x (-1) * p.y 1 * p.x (-1)

lemma x_mem (s) : p.x s ∈ G := p.left.tan s
lemma y_mem (s) : p.y s ∈ G := p.right.tan s
lemma n_mem : p.n ∈ G := G.mul_mem (G.mul_mem (p.x_mem _) (p.y_mem _)) (p.x_mem _)

lemma x_add (s t : ℂ) : p.x (s+t) = p.x s * p.x t := by
  simp only [x, add_smul]
  exact uexp_add (((Commute.refl _).smul_right _).smul_left _)
lemma x_zero : p.x 0 = 1 := by simp [x]

lemma x_one_n : p.x 1 * p.n = p.y 1 * p.x (-1) := by
  rw [n, mul_assoc, ← mul_assoc, ← p.x_add, add_neg_cancel, p.x_zero, one_mul]

lemma yX : adG (p.y 1) p.X = p.X - dHt (cor α) - p.Y := by
  have h1 : p.Y*p.X - p.X*p.Y = -dHt (cor α) := by rw [← p.relation, neg_sub]
  have h2 : p.Y * -dHt (cor α) - -dHt (cor α) * p.Y = (2:ℂ) • -p.Y := by
    rw [mul_neg, neg_mul, neg_sub_neg, Shift.iff_dHt.mp p.right.shift, map_neg, cor_self p.ne,
      neg_smul, smul_neg]
  rw [y, adExp2 h1 h2 (Commute.refl _).neg_right, one_mul, one_smul, one_smul]
  abel

lemma n_dHt (z : Ht G) : adG p.n (dHt z) = dHt (reflectHt α z) := by
  rw [n, adG_mul, adG_mul, x, p.left.shift.ad_dHt, map_sub (adG (p.y 1)), map_smul, p.yX, y,
    p.right.shift.ad_dHt]
  rw [neg_mul, one_mul, one_mul, map_neg, neg_smul (z α), neg_smul (z α),
    sub_neg_eq_add, sub_neg_eq_add, smul_sub, smul_sub]
  have e : dHt z + z α • p.Y + (z α • p.X - z α • dHt (cor α) - z α • p.Y) =
      dHt (reflectHt α z) + z α • p.X := by
    rw [reflectHt, map_sub, map_smul]
    abel
  rw [e, map_add, map_smul, p.left.shift.ad_dHt, adExp0 (Commute.refl _)]
  have : -1 * (reflectHt α z) α = z α := by
    rw [reflectHt, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, cor_self p.ne, smul_eq_mul]
    ring
  rw [this, sub_add_cancel]

lemma n_tor (z : Ht G) :
    p.n * torPoint (expTor z) = torPoint (expTor (reflectHt α z)) * p.n := by
  rw [torPoint_exp, torPoint_exp, ← p.n_dHt, adG_apply, uexp_conj, inv_mul_cancel_right]

private lemma scale {β : Weight G} {Z} (hz : Ray β Z) (t : Tor G) (s : ℂ) :
    torPoint t * uexp (s•Z) = uexp ((t β * s) • Z) * torPoint t := by
  rw [mul_comm (t β), mul_smul, ← hz.shift.tor t, ← smul_mul_assoc, ← mul_smul_comm,
    uexp_conj, inv_mul_cancel_right]

lemma scale_x (t : Tor G) (s : ℂ) :
    torPoint t * p.x s = p.x (t α * s) * torPoint t := scale p.left t s
lemma scale_y (t : Tor G) (s : ℂ) :
    torPoint t * p.y s = p.y (t (-α) * s) * torPoint t := scale p.right t s

lemma comm_n {t : Tor G} (ht : t α = 1) : Commute (torPoint t) p.n := by
  have hx (s) : Commute (torPoint t) (p.x s) := by
    unfold Commute SemiconjBy; rw [p.scale_x, ht, one_mul]
  have hy (s) : Commute (torPoint t) (p.y s) := by
    unfold Commute SemiconjBy; rw [p.scale_y, t.map_neg_eq_inv, ht, inv_one, one_mul]
  exact ((hx _).mul_right (hy _)).mul_right (hx _)
