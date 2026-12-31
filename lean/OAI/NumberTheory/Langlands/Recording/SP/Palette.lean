module

public import OAI.NumberTheory.Langlands.Separation.PermSeed
public import OAI.NumberTheory.Langlands.Recording.Permutations
public import OAI.NumberTheory.Langlands.SignFlip
import OAI.NumberTheory.Langlands.SignSplit
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.BiproRat
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import Mathlib.Data.ZMod.Basic

/-!
# PermSeed at a mask palette
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP
open scoped BigOperators
universe u

open Finset Score Separation

section

variable {S : Type} [Fintype S] {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C] [QLinear C] {E : C}

private def twist {J : Type} (g : S → Perm J) : Perm (J × S) where
  toFun x := (g x.2 x.1,x.2)
  invFun x := ((g x.2).symm x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem twist_cost {J : Type} [Finite J] (F : Score (Sb (copies S E)))
    (g : S → Perm J) :
    wireCost F g = (F.replicate J).nd2
      ((MatIso.ofEquiv (twist g)).act (F.replicate J)) := by
  let u := copies.packProd E (Equiv.refl (J × S))
  let v := wire (fun _ => E) g
  let z := copies.reindex E (twist g)
  have eq : u.trans z = v.trans u := by
    refine IsoA.ext (Mor.ext fun x => ?_)
    let f j s := proj (fun _ => E) s (proj (fun _ => copies S E) j x)
    have ex : tuple (fun j => tuple (f j)) = x := by simp [f]
    rw [← ex]
    simp [u,v,z, wire_hom_tuple]
    rfl

  rw [MatIso.act,MatIso.iso_ofEquiv]
  change (F.diag J).nd2 (v.score _) =
    (u.score (F.diag J)).nd2 (z.score (u.score (F.diag J)))
  rw [← IsoA.trans_score, eq,IsoA.trans_score,IsoA.nd2_score]

variable [DecidableEq S]

private def sign (g : S → Bool) : MatIso S S :=
  let d s : ℚ := if g s then -1 else 1
  have e : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun s => d s * d s) = 1 := by funext s; cases h:g s <;> simp [d,h]
    rw [this]; exact Matrix.diagonal_one
  MatIso.ofInverse _ _ e e

private theorem sign_act (F : Score (Sb (copies S E))) (g : S → Bool) :
    (sign g).act F = (signFlip _ g).score F := by
  have e : (sign g).iso E = signFlip (fun _ => E) g := by
    apply IsoA.ext
    rw [MatIso.iso_hom,signFlip_hom]
    change scalar E (Matrix.diagonal (fun s => if g s then -1 else 1)) = _
    rw [scalar_diagonal]
    congr 1
    funext s
    cases g s <;> simp
  rw [MatIso.act,e]
  rfl
end

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S] (p : S → Perm I)

/-- Sign on a single edge. -/
def hit (i j : I) (s : S) : Bool := decide (p s i = j)

private theorem xor_lamp (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  revert a b
  decide

private theorem lamp_inj : Function.Injective (fun a : ZMod 2 => decide (a = 1)) := by
  unfold Function.Injective
  decide

variable {k b : ℕ} (code : I ≃ (Fin (8*b) → ZMod 2))

private def mask (v : Fin k → I) (w : Fin k → Fin (8*b) → ZMod 2) (s : S) : Bool :=
  decide ((∑ i, ∑ j, w i j * code (p s (v i)) j) = 1)

variable {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C] {X : S → C}

def Near (p : S → Perm I) (U : Finset I) (F : Score (Sb (bipro X))) (δ : ℝ) : Prop :=
  ∃ G, G.L2 ∧ F.nd2 G ≤ δ ∧
    ∀ i ∈ U, ∀ j, (signFlip X (hit p i j)).score G = G

variable [QLinear C]

omit [Fintype I] in
private theorem mask_near {F : Score (Sb (bipro X))} (hf : F.L2)
    {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ v : Fin k → I, ∀ w,
      F.nd2 ((signFlip X (mask p code v w)).score F) ≤ δ)
    (U : Finset I) (hu : U.card = k) :
    Near p U F δ := by
  let e : U ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hu)
  let v l : I := e.symm l
  let H := Set.range (mask p code v)
  have hx : ∀ g ∈ H, ∀ g' ∈ H, (fun s => xor (g s) (g' s)) ∈ H := by
    rintro _ ⟨w,rfl⟩ _ ⟨w',rfl⟩
    refine ⟨w+w', ?_⟩
    funext s; simp only [mask,Pi.add_apply,add_mul,sum_add_distrib,xor_lamp]
  obtain ⟨G,hg,nd,hG⟩ := exists_split F H hd hf hx (by rintro _ ⟨w,rfl⟩; exact h _ _)
  refine ⟨G,hg,nd,fun i hi j => hG _ (fun s t hst => ?_)⟩
  suffices eq : p s i = p t i by simp [hit,eq]
  apply code.injective; funext l
  let u := e ⟨i,hi⟩
  let w (a : Fin k) (c : Fin (8*b)) : ZMod 2 := if a=u then (if c=l then 1 else 0) else 0
  have r : v u = i := by simp [u,v]
  have m := hst _ (Set.mem_range_self w)
  unfold mask at m
  have z := lamp_inj m
  simpa [w,ite_mul,r] using z

variable (hi : Fintype.card I = half b)
    (hs : Fintype.card S = 2^(b * half b))
include hi hs

/-- `k` is the layer size. -/
theorem palette {A : ℕ} {κ δ B : ℝ}
    (seed : PermSeedAt C κ δ A B (b * half b)) (hd : 0 ≤ δ)
    (hb : 0 < b) (ha : A ≤ b) (hk : 16 * A * k ≤ half b) :
    ∃ (E : C), 0 < len C E ∧ ∃ F : Score (Sb (copies S E)),
      F.InRange (-1) 1 ∧ bitCost F p ≤ √B / √b ∧
      (∃ x : S → ℝ, (∀ s, |x s| ≤ 1) ∧ κ ≤ F.width x) ∧
      (∀ U : Finset I, U.card = k → Near p U F δ) := by
  classical
  let c : I ≃ (Fin (8*b) → ZMod 2) := Fintype.equivOfCardEq (by simp [hi,half])
  let M (vw : (Fin k → I) × (Fin k → Fin (8*b) → ZMod 2)) :=
    sign (mask p c vw.1 vw.2)
  have size : (univ.image M).card ^ A ≤ 2 ^ (b * half b) := by
    apply (Nat.pow_le_pow_left card_image_le _).trans
    simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,hi]
    unfold half
    rw [← pow_mul, ← pow_add, ← pow_mul]
    apply pow_le_pow_right₀ (by decide)
    unfold half at hk
    linarith only [Nat.mul_le_mul_left b hk]
  have hp : 0 < half b := by unfold half; positivity
  obtain ⟨E,he,F,hf,hx,hb',hg⟩ := seed _ hp (Nat.mul_le_mul_right _ ha) S (I → Bool)
    (by simpa [Nat.card_eq_fintype_card]) (by simp [Nat.card_eq_fintype_card,hi])
    (MatIso.ofEquiv (twist (fun s => bit (p s)))) _ size
  refine ⟨E,he,F,hf,?_,hx,mask_near p c hf.l2 hd ?_⟩
  · rw [← twist_cost F, Nat.cast_mul, ← mul_assoc] at hb'
    rw [le_div_iff₀ (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact le_of_mul_le_mul_right hb' (by positivity)
  · intro v w
    rw [← sign_act]
    exact hg _ (mem_image.mpr ⟨(v,w),mem_univ _,rfl⟩)

end OAI.NumberTheory.Langlands.Recording.SP
