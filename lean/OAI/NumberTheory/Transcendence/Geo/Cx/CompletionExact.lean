module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Completion
public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions
import Mathlib.Tactic.Abel

/-!
# Comparing completion calculations through exact operations

* `ExactModel.criterion`: to complete `F X`, one may do the individual reductions
  on `X` instead (`F` additive and preserving short exact sequences and quasi-isomorphisms).
* `Criterion.Square.naturality` and `ExactModel.square`: naturality of the
  completion comparison, e.g. w.r.t. transformations between two such `F`'s.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

namespace DerivedCompletion

variable (p : ℕ) {X : Cx} {Y : Cx}

lemma step_square (f : X ⟶ₖ Y) (n) :
    (step p Y n).comp (f.modMap _) = (f.modMap _).comp (step p X n) := by
  ext <;> simp [step, Hom.modMap, modCone.reduce]

def map (f : X ⟶ₖ Y) : DerivedCompletion p X ⟶ₖ DerivedCompletion p Y :=
  holim.map _ _ (fun _ => f.modMap _) (step_square p f)

lemma map_id : map p (Hom.id X) = Hom.id _ := rfl

lemma map_comp {Z : Cx} (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    map p (g.comp f) = (map p g).comp (map p f) := rfl

lemma qiso_map {f : X ⟶ₖ Y} (hf : f.Qiso) : (map p f).Qiso :=
  holim.qiso_map _ _ _ _ (fun _ => hf.modMap _)

lemma map_ofCx (f : X ⟶ₖ Y) :
    (map p f).comp (ofCx p X) = (ofCx p Y).comp f := by
  unfold map ofCx holim.map holim.lift
  ext i x
  apply fiber.ext
  · apply pi.ext
    intro n
    change ((f.modMap _).comp (cone.ι _)).f i x = (cone.ι _).f i (f.f i x)
    rw [Hom.modMap, cone.map_ι]
    rfl
  · change (pi.map (fun n => f.modMap (p^n))).f (i-1) 0 = 0
    exact map_zero _

variable (X)

def rise (n : ℕ) : stage p X 0 ⟶ₖ stage p X n :=
  cone.map (Hom.id _) (p^n • Hom.id _) (by simp)

lemma rise_square {X} (f : X ⟶ₖ Y) (n) :
    (rise p Y n).comp (f.modMap _) = (f.modMap _).comp (rise p X n) := by
  ext i x
  · change p ^ n • f.f i (cone.fst x) = f.f i (p ^ n • cone.fst x)
    exact (map_nsmul (f.f i) _ _).symm
  · rfl

abbrev quotient (n : ℕ) : stage p X n ⟶ₖ X.shift 1 := cone.π _

section
variable {X : Cx} {Y : ℕ → Cx}
    (t : ∀ n, Y (n+1) ⟶ₖ Y n) (r : ∀ n, X ⟶ₖ Y n) (u : ∀ n, Y 0 ⟶ₖ Y n)

/-- Certificate by short exact sequences. -/
structure Rows {Q : Cx} (g : ∀ n, Y n ⟶ₖ Q) : Prop where
  acyclic : (Y 0).Acyclic
  shortExact (n) : ShortExact (r n) (g n)
  lower (n) : (t n).comp (r (n+1)) = r n
  upper (n) : (u n).comp (r 0) = p^n • r n
  cok (n) : (g n).comp (u n) = g 0
  square (n) : (t n).comp (u (n+1)) = p • u n

variable {p t r u} {Q : Cx} {g : ∀ n, Y n ⟶ₖ Q}

lemma Rows.criterion (h : Rows p t r u g) : Criterion p t r u where
  acyclic := h.acyclic
  proj := h.lower
  inc n := by rw [Hom.comp_nsmul, Hom.comp_id, h.square]
  cart n := by
    apply IsCart.flip
    exact (ShortExact.isCart_left_iff _ _ (Hom.id _)
      (by rw [h.upper, Hom.comp_nsmul, Hom.comp_id])
      (by rw [Hom.id_comp, h.cok])
      (h.shortExact 0) (h.shortExact n)).mpr Hom.qiso_id

end

lemma canonical_rows :
    Rows p (step p X) (includeStage p X) (rise p X) (quotient p X) where
  acyclic := cone.acyclic_iff.mpr (by simp)
  shortExact _ := cone.shortExact _
  lower n := by
    unfold step includeStage modCone.reduce
    rw [cone.map_ι, Hom.comp_id]
  upper n := by
    unfold rise includeStage
    rw [cone.map_ι, Hom.comp_nsmul, Hom.comp_id]
  cok _ := rfl
  square n := by
    ext i x
    · change p ^ (n + 1) • cone.fst x = p • (p ^ n • cone.fst x)
      rw [pow_succ', mul_smul]
    · rfl

namespace Criterion

variable {X : Cx} {Y : ℕ → Cx}
    {t : ∀ n, Y (n+1) ⟶ₖ Y n} {r : ∀ n, X ⟶ₖ Y n} {u : ∀ n, Y 0 ⟶ₖ Y n}
    {X' : Cx} {Y' : ℕ → Cx}
    {t' : ∀ n, Y' (n+1) ⟶ₖ Y' n} {r' : ∀ n, X' ⟶ₖ Y' n} {u' : ∀ n, Y' 0 ⟶ₖ Y' n}

variable {p}

lemma comparison_stages (h : Criterion p t r u) (n) :
    (h.map n).Qiso ∧ (cone.ι (u n)).Qiso := by
  refine ⟨?_, (cone.les (u n)).bijective_g_iff.mpr h.acyclic⟩
  apply (iso_qiso (cone.iso (u n))).cancel_left
  unfold map
  rw [cone.iso_naturality]
  apply Hom.Qiso.comp _ (iso_qiso _)
  rw [Hom.qiso_shift]
  exact (h.cart n).qiso

structure Square (_h : Criterion p t r u) (_h' : Criterion p t' r' u')
    (f : X ⟶ₖ X') (v : ∀ n, Y n ⟶ₖ Y' n) : Prop where
  step (n) : (t' n).comp (v (n+1)) = (v n).comp (t n)
  incl (n) : (r' n).comp f = (v n).comp (r n)
  rise (n) : (u' n).comp (v 0) = (v n).comp (u n)

variable {h : Criterion p t r u} {h' : Criterion p t' r' u'}
    {f : X ⟶ₖ X'} {v : ∀ n, Y n ⟶ₖ Y' n}

def Square.middle (s : h.Square h' f v) : holim h.trans ⟶ₖ holim h'.trans :=
  holim.map _ _ (fun n => cone.map _ _ (s.rise n)) (fun n => by
    ext i x <;> simp [trans]
    exact congrArg (fun g => g.f i (cone.fst x)) (s.step n))

lemma Square.naturality (s : h.Square h' f v) :
    h'.left.comp (DerivedCompletion.map p f) = s.middle.comp h.left ∧
    h'.right.comp (holim.map _ _ v s.step) = s.middle.comp h.right := by
  unfold middle left DerivedCompletion.map right
  simp only [← holim.map_comp]
  constructor
  · congr 1
    funext n
    ext i x <;> simp [map, Hom.modMap]
    · exact congrArg (fun g => g.f _ (cone.fst x)) (s.incl n)
    · exact congrArg (fun g => g.f _ (cone.snd x)) (s.incl 0)
  · congr 1
    funext n
    rw [cone.map_ι]

end Criterion
end DerivedCompletion

lemma acyclic_iff_zero_qiso (X : Cx) : X.Acyclic ↔ (0 : X ⟶ₖ X).Qiso := by
  constructor
  · intro h i
    have := h i
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  · exact fun h i => ⟨fun _ _ => (h i).injective (by rw [Hom.zero_H]; rfl)⟩

namespace ExactModel

open DerivedCompletion

universe u v w
variable {F : Cx.{u} ⥤ Cx.{v}} (h : ExactModel F)

lemma maps_comp (F : Cx ⥤ Cx) {X Y Z} (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    F.map (g.comp f) = (F.map g).comp (F.map f) :=
  F.map_comp f g

include h

lemma zero {X Y} : F.map (0 : X ⟶ₖ Y) = 0 := by
  simpa using h.add (0 : X ⟶ₖ Y) 0

lemma nsmul {X Y} (n : ℕ) (f : X ⟶ₖ Y) : F.map (n • f) = n • F.map f := by
  induction n with
  | zero => rw [zero_smul, zero_smul, h.zero]
  | succ n ih => rw [add_smul, add_smul, one_smul, one_smul, h.add, ih]

lemma acyclic {X} (hX : X.Acyclic) : (F.obj X).Acyclic := by
  rw [acyclic_iff_zero_qiso] at *
  rw [← h.zero]
  exact h.qiso hX

lemma rows {p : ℕ} {X : Cx} {Y : ℕ → Cx} {Q : Cx}
    {t : ∀ n, Y (n+1) ⟶ₖ Y n} {r : ∀ n, X ⟶ₖ Y n} {u : ∀ n, Y 0 ⟶ₖ Y n}
    {g : ∀ n, Y n ⟶ₖ Q} (data : Rows p t r u g) :
    Rows p (fun n => F.map (t n)) (fun n => F.map (r n))
      (fun n => F.map (u n)) (fun n => F.map (g n)) where
  acyclic := h.acyclic data.acyclic
  shortExact n := h.shortExact (data.shortExact n)
  lower _ := by rw [← maps_comp, data.lower]
  upper _ := by rw [← maps_comp, data.upper, h.nsmul]
  cok _ := by rw [← maps_comp, data.cok]
  square _ := by rw [← maps_comp, data.square, h.nsmul]

lemma criterion (p : ℕ) (X : Cx) :
    Criterion p (fun n => F.map (step p X n))
      (fun n => F.map (includeStage p X n)) (fun n => F.map (rise p X n)) :=
  (h.rows (canonical_rows p X)).criterion

lemma square {G : Cx.{u} ⥤ Cx.{w}} (h' : ExactModel G)
    (p : ℕ) (X : Cx) (f : NatX F G) :
    (h.criterion p X).Square (h'.criterion p X) (f.app X) (fun n => f.app (stage p X n)) where
  step _ := f.naturality _
  incl _ := f.naturality _
  rise _ := f.naturality _

end ExactModel

namespace DerivedCompletion

/-! Check on signs: for standard cone reductions, identity is the comparison in the
localized category (strict common left inverse to `left` and `right`). -/

variable (p : ℕ) (X : Cx)

lemma standard : Criterion p (step p X) (includeStage p X) (rise p X) :=
  (canonical_rows p X).criterion

open cone

def split (n : ℕ) :
    Criterion.roof (rise p X) n ⟶ₖ stage p X n where
  f _ := {
    toFun z := cone.mk (fst (fst z)) (snd (fst z) + fst (snd z))
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  comm := by
    rintro i _ rfl z
    ext <;> simp [Criterion.roof, stage, modCone, rise, -pow_zero, -Nat.pow_zero] <;>
      simp <;> abel

def retract :
    holim (standard p X).trans ⟶ₖ DerivedCompletion p X :=
  holim.map _ _ (split p X) (fun n => by
    ext <;> simp [Criterion.roof, step, modCone.reduce, split, Criterion.trans, smul_add,
      -pow_zero, -Nat.pow_zero])

lemma split_standard :
    (retract p X).comp (standard p X).left = Hom.id _ ∧
    (retract p X).comp (standard p X).right = Hom.id _ := by
  unfold retract Criterion.left Criterion.right
  unfold DerivedCompletion
  constructor <;>
    rw [← holim.map_comp, ← holim.map_id (step p X)] <;>
    congr 1 <;>
    funext n <;>
    ext <;>
    simp [Criterion.roof, split, Criterion.map, includeStage, -pow_zero, -Nat.pow_zero]

end DerivedCompletion
end OAI.NumberTheory.Transcendence.Cx
