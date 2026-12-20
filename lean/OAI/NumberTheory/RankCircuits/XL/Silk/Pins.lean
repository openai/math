module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Powers

/-!
# Silk prover: field operations
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

abbrev cz (F : Type*) [Field F] : F := 0
abbrev co (F : Type*) [Field F] : F := 1
abbrev cn (F : Type*) [Field F] (n : ℕ) : F := n
abbrev ci (F : Type*) [Field F] (n : ℤ) : F := n
abbrev plus (x y : F) := x + y
abbrev minus (x y : F) := x - y
abbrev opp (x : F) := -x
abbrev times (x y : F) := x * y
abbrev inv (x : F) := x⁻¹
abbrev slash (x y : F) := x / y
abbrev pow (x : F) (n : ℕ) := x ^ n
abbrev van (x : F) := x = 0

lemma atomNat (F : Type*) [Field F] (n : ℕ) : ⌜(n:F)⌝ ≤ 1 := by
  rw [atom_le]
  rw [← nsmul_one]
  exact nsmul_mem (Span.one_le.mp le_rfl) n

lemma atomInt (F : Type*) [Field F] (n : ℤ) : ⌜(n:F)⌝ ≤ 1 := by
  rw [atom_le]
  rw [← zsmul_one]
  exact zsmul_mem (Span.one_le.mp le_rfl) n

variable (x y z : F)
lemma negEq : ⌜-x⌝ = ⌜x⌝ :=
  le_antisymm (atom_le.mpr (neg_mem (mem_atom _)))
    (atom_le.mpr (by simpa using neg_mem (mem_atom (-x))))

lemma van_iff : x ∈ (0 : Span F) ↔ van x := Span.mem_zero

lemma triangleZ (e : x + y = z) : ⌜z⌝ ≤ ⌜x⌝ + ⌜y⌝ :=
  atom_le.mpr (Span.mem_add.mpr ⟨x,mem_atom _,y,mem_atom _,e⟩)

lemma triangleX (e : x + y = z) : ⌜x⌝ ≤ ⌜z⌝ + ⌜y⌝ := by
  subst z
  exact negEq y ▸ triangleZ _ (-y) _ (by simp)

lemma triangleY (e : x + y = z) : ⌜y⌝ ≤ ⌜z⌝ + ⌜x⌝ :=
  triangleX _ _ _ ((add_comm y x).trans e)

lemma plus_eq : x + y = plus x y := rfl
lemma minus_eq : minus x y + y = x := sub_add_cancel x y

lemma slash_atom : ⌜x / y⌝ = ⌜x⌝ * ⌜y⁻¹⌝ := by rw [div_eq_mul_inv, atom_mul]

lemma inv_le : ⌜x⌝ * ⌜x⁻¹⌝ ≤ 1 := by
  by_cases h : x = 0
  · subst x; simp only [atom_zero, zero_mul]; exact bot_le
  rw [← atom_mul, mul_inv_cancel₀ h, atom_one]

lemma inv_ge (h : ¬ van x) : 1 ≤ ⌜x⌝ * ⌜x⁻¹⌝ := by
  rw [← atom_mul, mul_inv_cancel₀ h, atom_one]

lemma invVan (h : van x) : van x⁻¹ := by
  unfold van at *
  rw [h, inv_zero]

end

lemma nonzero (F : Type*) [Field F] : ¬(1 : Span F) ≤ 0 :=
  fun h => one_ne_zero (le_antisymm h bot_le)

lemma noDiv {F : Type*} [Field F] (A B : Span F) (h : M A B 0)
    (na : ¬ A ≤ 0) : B ≤ 0 :=
  (mul_eq_zero.mp (le_antisymm h bot_le) |>.resolve_left fun e => na e.le).le

meta section
open Lean

def el (v : Expr) (init : Node → Asm Unit := fun _ => pure ()) : Asm El := do
  return ⟨v,← node (← app ``atom #[v]) init⟩

def vanishes (x : El) : Asm Wire := do
  return (← mem x (← s0)).convert (← app ``van #[x.val]) (← app ``van_iff #[x.val])

def eZero : Asm El := do
  el (← app ``cz #[]) fun a => do equate a (← s0) (← app ``atom_zero #[])

def eOne : Asm El := do
  el (← app ``co #[]) fun a => do equate a (← s1) (← app ``atom_one #[])

def eNat (n : Expr) : Asm El := do
  el (← app ``cn #[n]) fun a => do edge a (← s1) (← app ``atomNat #[n])

def eInt (n : Expr) : Asm El := do
  el (← app ``ci #[n]) fun a => do edge a (← s1) (← app ``atomInt #[n])

def eNeg (x : El) : Asm El := do
  el (← app ``opp #[x.val]) fun a => do equate a x.atom (← app ``negEq #[x.val])

def triangle (x y z : El) (eq : Expr) : Asm Unit := do
  let p := #[x.val,y.val,z.val,eq]
  addRule x.atom z.atom y.atom (← app ``triangleX p)
  addRule y.atom z.atom x.atom (← app ``triangleY p)
  addRule z.atom x.atom y.atom (← app ``triangleZ p)

def record (x : El) (f : Form) : Asm Unit :=
  modifyQueue fun q => { q with forms := q.forms.push (x,f) }

def eAdd (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  let v ← app ``plus p
  el v fun a => do
    let z : El := ⟨v,a⟩
    record z (.add x y)
    triangle x y z (← app ``plus_eq p)

def eSub (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  let v ← app ``minus p
  el v fun a => do
    let z : El := ⟨v,a⟩
    record z (.sub x y)
    triangle z y x (← app ``minus_eq p)

def eMul (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  let v ← app ``times p
  el v fun a => do
    record ⟨v,a⟩ (.mul x y)
    asProd a x.atom y.atom (← app ``atom_mul p)

def ePow (x : El) (n : Expr) : Asm El := do
  let p := #[x.val,n]
  let v ← app ``pow p
  el v fun a => do
    record ⟨v,a⟩ (.pow x n)
    equate a (← sPow x.atom n) (← app ``atom_pow p)

def eInv (x : El) : Asm El := do
  let p := #[x.val]
  let v ← app ``inv p
  el v fun a => do
    let y : El := ⟨v,a⟩
    modifyQueue fun q => { q with inverses := q.inverses.push (x,y) }
    let u ← sMul x.atom a
    let o ← s1
    let t ← vanishes x
    edge u o (← app ``inv_le p)
    infer #[t] (← vanishes y) (← app ``invVan p)
    infer #[t.neg] (← le o u) (← app ``inv_ge p)

def eDiv (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  el (← app ``slash p) fun a => do
    asProd a x.atom (← eInv y).atom (← app ``slash_atom p)

def finishDomain : Asm Unit := do
  let z ← s0
  refute #[← le (← s1) z] (← app ``nonzero #[])
  for e in (← get).layout.rules.prod do
    let a ← getNode e.d
    let b ← getNode e.e
    infer #[← triple a b z, (← le a z).neg] (← le b z) (← app ``noDiv #[a.val,b.val])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
