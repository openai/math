module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Path
import Mathlib.Tactic.Abel

/-!
# Relative version of an internal pairing

Given pairings and compatibility along maps in all three variables
(`m : p.Maps q a b c`), form `m.relLeft` and `m.relRight`, pairings
on fibers in selected variables. In particular use with
`PairingF.naturality`.

This is generic, not using Betti cochains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx.Pairing

universe u v w u' v' w'

open fiber

variable {A : Cx.{u}} {B : Cx.{v}} {C : Cx.{w}}
  {A' : Cx.{u'}} {B' : Cx.{v'}} {C' : Cx.{w'}}
  {p : Pairing A B C} {q : Pairing A' B' C'}
  {a : A ⟶ₖ A'} {b : B ⟶ₖ B'} {c : C ⟶ₖ C'}
  {i j k : ℤ}

namespace Maps

variable (m : p.Maps q a b c)

/-- Pairing, relative in the first input. -/
def relLeft : Pairing (fiber a) B (fiber c) :=
  pairingLeft p (q.pre (Hom.id A') b) (fun _ _ _ h x y => m h x y)

/-- Pairing, relative in the second input. -/
def relRight : Pairing A (fiber b) (fiber c) :=
  m.flip.relLeft.flip

@[simp] lemma fst_relLeft (h : i+j=k) (x : (fiber a).E i) (y : B.E j) :
    fst (m.relLeft.f h x y) = p.f h (fst x) y := rfl

@[simp] lemma snd_relLeft (h : i+j=k) (x : (fiber a).E i) (y : B.E j) :
    snd (m.relLeft.f h x y) = q.f (by omega) (snd x) (b.f j y) := rfl

lemma relRight_eq : m.relRight =
    pairingRight p (q.pre a (Hom.id B')) (fun _ _ _ h x y => m h x y) := rfl

@[simp] lemma fst_relRight (h : i+j=k) (x : A.E i) (y : (fiber b).E j) :
    fst (m.relRight.f h x y) = p.f h x (fst y) := by
  erw [relRight_eq, fst_pairingRight]

@[simp] lemma snd_relRight (h : i+j=k) (x : A.E i) (y : (fiber b).E j) :
    snd (m.relRight.f h x y) = sign i • q.f (by omega) (a.f i x) (snd y) := by
  erw [relRight_eq, snd_pairingRight]
  rfl

lemma relLeft_δ {i' k' : ℤ} (hi : i+1=i') (hk : k+1=k') (h : i+j=k)
    (x : A'.H i) (y : B.H j) :
    m.relLeft.H (by omega) (δ a hi x) y =
      δ c hk (q.H h x (b.H j y)) := by
  erw [relLeft, pairingLeft_δ _ _ _ hi hk h]
  simp

lemma relRight_δ {j' k' : ℤ} (hj : j+1=j') (hk : k+1=k') (h : i+j=k)
    (x : A.H i) (y : B'.H j) :
    m.relRight.H (by omega) x (δ b hj y) =
      sign i • δ c hk (q.H h (a.H i x) y) := by
  erw [relRight_eq, pairingRight_δ _ _ _ hj hk h]
  simp

lemma relLeft_π : m.relLeft.Maps p (π a) (Hom.id B) (π c) := by
  intro i j k h x y; rfl

lemma relRight_π : m.relRight.Maps p (Hom.id A) (π b) (π c) := by
  intro i j k h x y; exact m.fst_relRight h x y

lemma flip_relLeft : m.flip.relLeft = m.relRight.flip :=
  m.flip.relLeft.flip_flip.symm

lemma flip_relRight : m.flip.relRight = m.relLeft.flip := by
  ext
  · simp
  · simp [mul_sub, sign_sub, mul_smul, ← mul_comm]

section

variable {R : Type*} [Ring R]
  [A.Scalar R] [B.Scalar R] [C.Scalar R] [A'.Scalar R] [B'.Scalar R] [C'.Scalar R]
  [ha : Fact (a.Linear R)] [hb : Fact (b.Linear R)] [Fact (c.Linear R)]

lemma bilinear_relLeft (hp : p.Bilinear R) (hq : q.Bilinear R) :
    m.relLeft.Bilinear R :=
  bilinear_pairingLeft _ _ _ hp (hq.pre (by simp) hb.out)

lemma bilinear_relRight (hp : p.Bilinear R) (hq : q.Bilinear R) :
    m.relRight.Bilinear R :=
  (m.flip.bilinear_relLeft hp.flip hq.flip).flip

end

/-! ## Naturality -/

universe u₂ v₂ w₂ u₂' v₂' w₂'

section

variable {A₂ : Cx.{u₂}} {B₂ : Cx.{v₂}} {C₂ : Cx.{w₂}}
  {A₂' : Cx.{u₂'}} {B₂' : Cx.{v₂'}} {C₂' : Cx.{w₂'}}
  {p₂ : Pairing A₂ B₂ C₂} {q₂ : Pairing A₂' B₂' C₂'}
  {a₂ : A₂ ⟶ₖ A₂'} {b₂ : B₂ ⟶ₖ B₂'} {c₂ : C₂ ⟶ₖ C₂'}
  (n : p₂.Maps q₂ a₂ b₂ c₂)
  {u : A ⟶ₖ A₂} {v : B ⟶ₖ B₂} {w : C ⟶ₖ C₂}
  {u' : A' ⟶ₖ A₂'} {v' : B' ⟶ₖ B₂'} {w' : C' ⟶ₖ C₂'}
  (mp : p.Maps p₂ u v w) (mq : q.Maps q₂ u' v' w')
  (hu : a₂.comp u = u'.comp a) (hv : b₂.comp v = v'.comp b) (hw : c₂.comp w = w'.comp c)
include mp mq hu hv hw

lemma maps_relLeft :
    m.relLeft.Maps n.relLeft (fiber.map u u' hu) v (fiber.map w w' hw) := by
  intro i j k h x y
  have e : b₂.f j (v.f j y) = v'.f j (b.f j y) := congrArg (fun f => f.f j y) hv
  ext
  · simp; exact mp _ _ _
  · simp [e]; exact mq _ _ _

lemma maps_relRight :
    m.relRight.Maps n.relRight u (fiber.map v v' hv) (fiber.map w w' hw) :=
  (m.flip.maps_relLeft n.flip mp.flip mq.flip hv hu hw).flip

end

/-! ## Switching which relative condition is used -/

def switch :
    Homotopy (m.relLeft.pre (Hom.id _) (π b)) (m.relRight.pre (π a) (Hom.id _)) where
  s {i j k} h :=
    biAdd (fun x y => fiber.mk 0 (sign i • q.f (by omega) (snd x) (snd y)))
      (by intros; ext <;> simp [smul_add]) (by intros; ext <;> simp [smul_add])
  d_s {i j k i' j' k'} h hi hj hk x y := by
    subst i' j'
    ext
    · simp
    · simp
      rw [q.leibniz _ (show (i-1)+1=(i+1)-1 by omega) (show (j-1)+1=(j+1)-1 by omega)]
      simp [smul_add, smul_sub]
      abel

lemma switch_H (h : i+j=k) (x : (fiber a).H i) (y : (fiber b).H j) :
    m.relLeft.H h x ((π b).H j y) = m.relRight.H h ((π a).H i x) y := by
  have := DFunLike.congr_fun (DFunLike.congr_fun (m.switch.H_eq h) x) y
  simpa using this

/-! ## Changing the pairings by homotopies -/

variable {p' : Pairing A B C} {q' : Pairing A' B' C'} (n : p'.Maps q' a b c)

def homotopy_relLeft (H : Homotopy p p') (J : Homotopy q q') (h : H.Maps J a b c) :
    Homotopy m.relLeft n.relLeft where
  s {i j k} e :=
    biAdd (fun x y => fiber.mk (H.s e (fst x) y) (-J.s (by omega) (snd x) (b.f j y)))
      (by intros; ext <;> simp; exact add_comm ..) (by intros; ext <;> simp; exact add_comm ..)
  d_s {i j k i' j' k'} e hi hj hk x y := by
    ext
    · simpa using H.d_s e hi hj hk (fst x) y
    · simp
      rw [J.d_s _ (show (i-1)+1=i'-1 by omega) hj, h]
      simp
      abel

def homotopy_relRight (H : Homotopy p p') (J : Homotopy q q') (h : H.Maps J a b c) :
    Homotopy m.relRight n.relRight :=
  (m.flip.homotopy_relLeft n.flip H.flip J.flip h.flip).flip

end Maps

/-! ## Associativity -/

namespace Maps

universe r s t r' s' t'

variable {D : Cx.{r}} {E : Cx.{s}} {F : Cx.{t}}
  {D' : Cx.{r'}} {E' : Cx.{s'}} {F' : Cx.{t'}}
  {d : D ⟶ₖ D'} {e : E ⟶ₖ E'} {f : F ⟶ₖ F'}
  {p₂ : Pairing C D E} {p₃ : Pairing B D F} {p₄ : Pairing A F E}
  {q₂ : Pairing C' D' E'} {q₃ : Pairing B' D' F'} {q₄ : Pairing A' F' E'}
  (m : p.Maps q a b c)
  (m₂ : p₂.Maps q₂ c d e) (m₃ : p₃.Maps q₃ b d f) (m₄ : p₄.Maps q₄ a f e)
  (hp : p.Assoc p₂ p₃ p₄) (hq : q.Assoc q₂ q₃ q₄)
include hp hq m m₂ m₃ m₄

lemma assoc_left :
    m.relLeft.Assoc m₂.relLeft p₃ m₄.relLeft := by
  intro i j k ij jk n h g r x y z
  ext
  · simp; exact hp h g r _ _ _
  · simp
    rw [m₃, hq _ g]

lemma assoc_mid :
    m.relRight.Assoc m₂.relLeft m₃.relLeft m₄.relRight := by
  intro i j k ij jk n h g r x y z
  ext
  · simp; exact hp h g r _ _ _
  · simp
    rw [hq _ (show (j-1)+k=jk-1 by omega)]

lemma assoc_right :
    p.Assoc m₂.relRight m₃.relRight m₄.relRight := by
  intro i j k ij jk n h g r x y z
  ext
  · simp; exact hp h g r _ _ _
  · simp
    rw [m, hq h (show j+(k-1)=jk-1 by omega), ← mul_smul, ← sign_add, h]

end Maps

/-! ## Units -/

namespace Maps

variable {p : Pairing A A A} {q : Pairing A' A' A'}
    {x : A.E 0}
    (m : p.Maps q a a a) (hp : p.DGA x) (hq : q.DGA (a.f 0 x))
include hp hq

lemma relLeft_mul_one (y : (fiber a).E i) :
    m.relLeft.f (add_zero i) y x = y := by
  ext
  · exact hp.mul_one _
  · exact hq.mul_one _

lemma relRight_one_mul (y : (fiber a).E i) :
    m.relRight.f (zero_add i) x y = y := by
  ext <;> simp [hp.one_mul, hq.one_mul]

lemma relLeft_H_mul_one (y : (fiber a).H i) :
    m.relLeft.H (add_zero i) y (A.cl x) = y := by
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [Pairing.H_cl _ _ hy hp.cycle_one, m.relLeft_mul_one hp hq]

lemma relRight_H_one_mul (y : (fiber a).H i) :
    m.relRight.H (zero_add i) (A.cl x) y = y := by
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [Pairing.H_cl _ _ hp.cycle_one hy, m.relRight_one_mul hp hq]

end Maps
end OAI.NumberTheory.Transcendence.Cx.Pairing
