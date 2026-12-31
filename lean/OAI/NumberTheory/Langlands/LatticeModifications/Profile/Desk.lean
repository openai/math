module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Reading stations and their polarization expressions

One station in one summand consists of a vertex choice for each
mutable lane. In the auxiliary summands the two choices are just active
or inactive. These choices are independent of time and intervals here.

Assign an abstract polarization to each panel of the string. We express
the station's polarization via these: along a lane the vertex prices
change by adding the panel class as we traverse a step, both in the
standard and in the dual lane. Normalize by the Frobenius relation
between start and end.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

variable {n : ℕ} {E : Type} (P : Profile n E)

/-- Address of one *desk* in a summand: for main, vertices in
the standard and dual lane respectively; for auxiliary, active?. -/
abbrev Desk : Option P.Aux → Type
  | none => P.Vertex × P.Vertex
  | some _ => Bool

instance : ∀ b, Fintype (P.Desk b)
  | none => inferInstanceAs (Fintype (P.Vertex × P.Vertex))
  | some _ => inferInstanceAs (Fintype Bool)

instance : ∀ b, DecidableEq (P.Desk b)
  | none => inferInstanceAs (DecidableEq (P.Vertex × P.Vertex))
  | some _ => inferInstanceAs (DecidableEq Bool)

instance : ∀ b, Inhabited (P.Desk b)
  | none => ⟨(0, 0)⟩
  | some _ => ⟨false⟩

variable (p : ℕ) {M : Type*} [AddCommGroup M] (H : P.Panel → M)

def stickerDiff : P.Vertex → M :=
  Fin.induction 0 (fun i m => m + H (.inl i))

@[simp] lemma stickerDiff_zero : P.stickerDiff H 0 = 0 := rfl

lemma stickerDiff_succ (i : P.Leg) :
    P.stickerDiff H i.succ = P.stickerDiff H i.castSucc + H (.inl i) := rfl

variable [Module ℚ M]

def vertexSticker (i : P.Vertex) : M :=
  ((p : ℚ)/(1-p)) • P.stickerDiff H (Fin.last _) + P.stickerDiff H i

lemma vertexSticker_succ (i : P.Leg) :
    P.vertexSticker p H i.succ - P.vertexSticker p H i.castSucc = H (.inl i) := by
  rw [vertexSticker, vertexSticker, stickerDiff_succ]
  abel

def sticker : {b : Option P.Aux} → P.Desk b → M
  | none, d => P.vertexSticker p H d.1 + P.vertexSticker p H d.2
  | some i, a => if a then H (.inr i) else 0

lemma vertexSticker_zero (hp : 1 < p) :
    P.vertexSticker p H 0 = p • P.vertexSticker p H (Fin.last _) := by
  rw [vertexSticker, vertexSticker, stickerDiff_zero, add_zero,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_add, smul_smul, ← add_smul]
  congr 1
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  field_simp [sub_ne_zero.mpr hp'.ne]
  ring

lemma eq_vertexSticker (hp : 1 < p) (v : P.Vertex → M)
    (h0 : v 0 = p • v (Fin.last _))
    (h : ∀ i : P.Leg, v i.succ - v i.castSucc = H (.inl i)) :
    v = P.vertexSticker p H := by
  have aux i : v i - P.vertexSticker p H i =
      v 0 - P.vertexSticker p H 0 := by
    induction i using Fin.induction
    · rfl
    · rw [sub_eq_iff_eq_add.mp (h _),
        sub_eq_iff_eq_add.mp (P.vertexSticker_succ p H _),
        add_sub_add_left_eq_sub]
      assumption
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have e := aux (Fin.last _)
  rw [h0, vertexSticker_zero _ _ _ hp, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ] at e
  have dz : (1-(p:ℚ)) • (v (Fin.last _) - P.vertexSticker p H (Fin.last _)) = 0 := by
    rw [sub_smul, one_smul, ← e, sub_self]
  have dz := congrArg ((1-(p:ℚ))⁻¹ • ·) dz
  rw [inv_smul_smul₀ (sub_ne_zero.mpr hp'.ne), smul_zero] at dz
  funext i
  rw [← sub_eq_zero, aux, ← aux (Fin.last _)]
  exact dz

variable {N : Type*} [AddCommGroup N] [Module ℚ N]

lemma map_vertexSticker {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (hp : 1 < p) (f : F) (i : P.Vertex) :
    f (P.vertexSticker p H i) = P.vertexSticker p (f ∘ H) i := by
  apply congrFun (P.eq_vertexSticker p _ hp (f ∘ _) _ _) i
  · rw [Function.comp_apply, vertexSticker_zero _ _ _ hp, map_nsmul]; rfl
  · intro j
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, vertexSticker_succ]; rfl

lemma map_sticker {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (hp : 1 < p) (f : F) {b} (d : P.Desk b) :
    f (P.sticker p H d) = P.sticker p (f ∘ H) d := by
  cases b with
  | none => rw [sticker, map_add, map_vertexSticker _ _ _ hp, map_vertexSticker _ _ _ hp]; rfl
  | some i => rw [sticker, sticker, apply_ite f, map_zero]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
