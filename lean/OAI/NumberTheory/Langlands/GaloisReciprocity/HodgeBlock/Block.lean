module

public import OAI.NumberTheory.Langlands.ArchBlock
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Algebraic Hodge bookkeeping for archimedean factors

Conventions of P8, used also at the end of P8 and in the mixed functional
equations of P9. Pure geometric weight `w`, character `z^a bar(z)^b` with
`a+b=-w`, label `a`. For a real diagonal line the sign in `HodgeBlock` encodes the
contribution to **Galois** complex conjugation. The sign for the **Weil** generator
differs by `(-1)^a`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- One block of pure algebraic archimedean data. -/
inductive HodgeBlock where
| real (a : ℤ) (δ : Fin 2)
| plane (hi lo : ℤ) (h : lo < hi)
| complex (a b : ℤ)

namespace HodgeBlock

def weight : HodgeBlock → ℤ
  | real a _ => -2*a
  | plane a b _ | complex a b => -a-b

/-- Hodge–Tate labels for a chosen embedding into ℂ. -/
def labels : HodgeBlock → Multiset ℤ
  | real a _ | complex a _ => {a}
  | plane a b _ => {a,b}

/-- Contribution to the dimension of complex conjugation invariants. -/
def plus : HodgeBlock → ℕ
  | real _ δ => 1 - δ.val
  | _ => 1

def degree : HodgeBlock → ℕ
  | complex .. => 2
  | _ => 1

/-- Sign encoding switches by (-1)^a. -/
def switch (a : ℤ) (δ : Fin 2) : Fin 2 :=
  if a % 2 = 0 then δ else δ.rev

theorem switch_switch (a : ℤ) (δ : Fin 2) : switch a (switch a δ) = δ := by
  unfold switch; split <;> simp

def arch : HodgeBlock → ArchBlock
  | real a δ => .real (switch a δ) a
  | plane a b _ => .plane ⟨(a-b).toNat, by omega⟩ (((a:ℂ) + b) / 2)
  | complex a b => .complex (a-b) (((a:ℂ) + b) / 2)

theorem degree_arch (B : HodgeBlock) : B.arch.degree = B.degree := by cases B <;> rfl

/-- Tate dual. -/
def dagger : HodgeBlock → HodgeBlock
  | real a δ => real (1-a) δ.rev
  | plane a b _ => plane (1-b) (1-a) (by omega)
  | complex a b => complex (1-a) (1-b)

/-- Γℝ shifts. Complex factors split using duplication. -/
def shifts : HodgeBlock → Multiset ℤ
  | real a δ => {a + (switch a δ).val}
  | plane a _ _ => {a, a+1}
  | complex a b => {max a b, max a b + 1}

/-- Blocks pure of given weight, with Hodge labels and (+)-dimension. -/
structure Presents (l : Multiset HodgeBlock) (d : ℕ) (w : ℤ) (L : Multiset ℤ)
    (p : ℕ) : Prop where
  degree : ∀ B ∈ l, B.degree = d
  weight : ∀ B ∈ l, B.weight = w
  labels : l.bind labels = L
  plus : (l.map plus).sum = p

def planes (w : ℤ) (L : Multiset ℤ) : Multiset HodgeBlock :=
  L.bind fun a => if h : -w-a < a then {plane a (-w-a) h} else 0

/-- Decode archimedean parameters, with one induced plane per upper label, then
the residual real lines of each sign. Intended on valid inputs. -/
def decode (d : ℕ) (w : ℤ) (L : Multiset ℤ) (p : ℕ) : Multiset HodgeBlock :=
  if d = 2 then L.map (fun a => complex a (-w-a)) else
    let ps := planes w L
    ps +
      Multiset.replicate (p - ps.card) (real (-w / 2) 0) +
      Multiset.replicate (L.card - p - ps.card) (real (-w / 2) 1)

end HodgeBlock
end OAI.NumberTheory.Langlands.GaloisReciprocity
