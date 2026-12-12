import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
Disjoint unions of wire masks represent tensor products in a symmetric monoidal category. Commuting
independent events preserves the morphism represented by a walk.
-/

namespace OAI.Tactic.MonoidalDiagram

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe v u

def DisjointMasks (x y : Nat) := x &&& y = 0

structure DisjointUnion (x y z : Nat) : Prop where
  disjoint : DisjointMasks x y
  union_eq : x ||| y = z

macro &"ms_tag_eq" "[" hs:term,* "]" : tactic => do
  let mut tail ← `(tactic|
    (clear * - idx
     simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, Nat.testBit_xor]
     <;> intros <;> grind only))
  for h in hs.getElems do
    tail ← `(tactic|
      (have pm := congrArg (fun x : Nat => x.testBit idx) $h
       revert pm
       $tail))
  `(tactic|
    (apply Nat.eq_of_testBit_eq
     intro idx
     $tail))

namespace DisjointUnion

variable {a b c d x y : Nat}

theorem swap (p : DisjointUnion a b x) : DisjointUnion b a x :=
  ⟨by ms_tag_eq [p.disjoint], by ms_tag_eq [p.union_eq]⟩

theorem emptyRight (a : Nat) : DisjointUnion a 0 a := ⟨by ms_tag_eq [], by ms_tag_eq []⟩
theorem emptyLeft (a : Nat) : DisjointUnion 0 a a := (emptyRight a).swap

end DisjointUnion

structure WireModel (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] where
  obj : Nat → C
  unitIso : 𝟙_ C ≅ obj 0
  tensorIso {x y z} : DisjointUnion x y z → (obj x ⊗ obj y ≅ obj z)
  unit (x) : obj x ◁ unitIso.hom ≫ (tensorIso (.emptyRight x)).hom = (ρ_ _).hom
  braid {x y z} (p : DisjointUnion x y z) : (β_ _ _).hom ≫ (tensorIso p.swap).hom = (tensorIso p).hom
  associative {x y z a b c}
      (p : DisjointUnion x y a) (q : DisjointUnion a z c) (r : DisjointUnion y z b) (s : DisjointUnion x b c) :
      (tensorIso p).hom ▷ obj z ≫ (tensorIso q).hom =
      (α_ _ _ _).hom ≫ obj x ◁ (tensorIso r).hom ≫ (tensorIso s).hom

attribute [reassoc] WireModel.unit WireModel.braid WireModel.associative

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace WireModel

open BraidedCategory

@[reassoc] theorem unitLeft (F : WireModel C) (x) :
    F.unitIso.hom ▷ F.obj x ≫ (F.tensorIso (.emptyLeft x)).hom = (λ_ _).hom := by
  rw [← F.braid, braiding_naturality_left_assoc]
  rw [F.unit]
  simp

section Dot

variable (X : C)

def ifPresent : Bool → C
  | false => 𝟙_ C
  | true => X

inductive BitUnion : Bool → Bool → Bool → Prop
  | empty : BitUnion false false false
  | first : BitUnion true false true
  | second : BitUnion false true true

def bitTensorIso : {x y z : Bool} → BitUnion x y z →
    (ifPresent X x ⊗ ifPresent X y ≅ ifPresent X z)
  | false, false, false, _ => ρ_ (𝟙_ C)
  | true, false, true, _ => ρ_ X
  | false, true, true, _ => λ_ X
  | true, true, _, e => nomatch e
  | true, false, false, e => nomatch e
  | false, false, true, e => nomatch e
  | false, true, false, e => nomatch e

omit [SymmetricCategory C] in
theorem bitTensor_assoc {x y z a b c} (p : BitUnion x y a) (q : BitUnion a z c)
    (r : BitUnion y z b) (s : BitUnion x b c) :
    (bitTensorIso X p).hom ▷ ifPresent X z ≫ (bitTensorIso X q).hom =
    (α_ _ _ _).hom ≫ ifPresent X x ◁ (bitTensorIso X r).hom ≫ (bitTensorIso X s).hom := by
  cases p <;> cases q <;> cases r <;> cases s <;>
    dsimp only [bitTensorIso, ifPresent] <;> monoidal

theorem bitTensor_braid {x y z} (p : BitUnion x y z) (q : BitUnion y x z) :
    (β_ _ _).hom ≫ (bitTensorIso X q).hom = (bitTensorIso X p).hom := by
  cases p <;> simp [bitTensorIso, ifPresent]
  monoidal

omit [SymmetricCategory C] in
theorem bitTensor_unitRight {x} (p : BitUnion x false x) :
    (bitTensorIso X p).hom = (ρ_ _).hom := by cases x <;> rfl

def bit (i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => (n+1).testBit i

theorem bit_eq_testBit (i n) : bit i n = n.testBit i := by cases n <;> simp [bit]

theorem bitUnion (i) {x y z} (p : DisjointUnion x y z) :
    BitUnion (bit i x) (bit i y) (bit i z) := by
  rw [← p.union_eq, bit_eq_testBit, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or]
  have d := congrArg (fun n => n.testBit i) p.disjoint
  simp only [Nat.testBit_and, Nat.zero_testBit] at d
  revert d; cases x.testBit i <;> cases y.testBit i <;> intro <;> first | constructor | contradiction

def single (i : Nat) : WireModel C where
  obj n := ifPresent X (bit i n)
  unitIso := Iso.refl (𝟙_ C)
  tensorIso p := bitTensorIso X (bitUnion i p)
  unit x := by
    change _ ◁ 𝟙 (𝟙_ C) ≫ _ = _
    erw [whiskerLeft_id, id_comp]
    exact bitTensor_unitRight X _
  braid p := bitTensor_braid X _ _
  associative _ _ _ _ := bitTensor_assoc X _ _ _ _

end Dot

@[reassoc] theorem tensorInterchange_braid (a b c d : C) :
    (β_ (a ⊗ b) (c ⊗ d)).hom ≫ tensorμ c d a b =
    tensorμ a b c d ≫ ((β_ _ _).hom ⊗ₘ (β_ _ _).hom) := by
  simp [tensorμ,
        SymmetricCategory.braiding_swap_eq_inv_braiding a d, tensorHom_def]

def interchangeIso (a b c d : C) : (a ⊗ b) ⊗ c ⊗ d ≅ (a ⊗ c) ⊗ b ⊗ d where
  hom := tensorμ ..
  inv := tensorδ ..
  hom_inv_id := tensorμ_tensorδ ..
  inv_hom_id := tensorδ_tensorμ ..

def tensor (F G : WireModel C) : WireModel C where
  obj x := F.obj x ⊗ G.obj x
  unitIso := (λ_ _).symm ≪≫ (F.unitIso ⊗ᵢ G.unitIso)
  tensorIso p := interchangeIso .. ≪≫ (F.tensorIso p ⊗ᵢ G.tensorIso p)
  unit x := by
    simp only [Iso.trans_hom, interchangeIso, tensorIso_hom, Iso.symm_hom]
    rw [whiskerLeft_comp_assoc, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom,
        unit, unit]
    exact (tensor_right_unitality ..).symm
  braid p := by
    simp only [Iso.trans_hom, interchangeIso, tensorIso_hom]
    rw [tensorInterchange_braid_assoc, tensorHom_comp_tensorHom, braid, braid]
  associative p q r s := by
    simp only [Iso.trans_hom, interchangeIso, tensorIso_hom]
    rw [comp_whiskerRight_assoc, tensorμ_natural_left_assoc,
        tensorHom_comp_tensorHom, F.associative p q r s, G.associative p q r s,
        ← tensorHom_comp_tensorHom, tensor_associativity_assoc,
        whiskerLeft_comp_assoc, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom]

variable (P : Nat → C)

theorem exists_of_labels (n : Nat) : ∃ F : WireModel C,
    (∀ i, i < n → Nonempty (P i ≅ F.obj (2 ^ i))) ∧
    (∀ i, n ≤ i → Nonempty (𝟙_ C ≅ F.obj (2 ^ i))) := by
  induction n with
  | zero =>
    refine ⟨single (𝟙_ C) 0, by simp, ?_⟩
    intro i _
    change Nonempty (𝟙_ C ≅ ifPresent _ _)
    cases bit 0 (2 ^ i) <;> exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨F, h, k⟩ := ih
    refine ⟨F.tensor (single (P n) n), ?_, ?_⟩
    · intro i hi
      change Nonempty (_ ≅ _ ⊗ ifPresent _ _)
      rw [bit_eq_testBit, Nat.testBit_two_pow]
      by_cases e : i = n
      · subst i
        obtain ⟨u⟩ := k n le_rfl
        rw [decide_eq_true rfl]
        exact ⟨(λ_ _).symm ≪≫ (u ⊗ᵢ Iso.refl _)⟩
      · obtain ⟨u⟩ := h i (by omega)
        rw [decide_eq_false e]
        exact ⟨u ≪≫ (ρ_ _).symm⟩
    · intro i hi
      obtain ⟨u⟩ := k i (by omega)
      change Nonempty (_ ≅ _ ⊗ ifPresent _ _)
      rw [bit_eq_testBit, Nat.testBit_two_pow, decide_eq_false (show i ≠ n by omega)]
      exact ⟨u ≪≫ (ρ_ _).symm⟩

def ofLabels (n : Nat) : WireModel C := (exists_of_labels P n).choose

def singletonIso (n i : Nat) (h : i < n) :
    P i ≅ (ofLabels P n).obj (2 ^ i) :=
  ((exists_of_labels P n).choose_spec.1 i h).some

variable (F : WireModel C)

def tensorHom {a b c x y z} (p : DisjointUnion a b c) (q : DisjointUnion x y z)
    (f : F.obj a ⟶ F.obj x) (g : F.obj b ⟶ F.obj y) :
    F.obj c ⟶ F.obj z :=
  (F.tensorIso p).inv ≫ (f ⊗ₘ g) ≫ (F.tensorIso q).hom

theorem tensorHom_comp {a b c x y z i j k} (p : DisjointUnion a b c) (q : DisjointUnion x y z) (r : DisjointUnion i j k)
    (f : F.obj a ⟶ F.obj x) (g : F.obj b ⟶ F.obj y)
    (h : F.obj x ⟶ F.obj i) (l : F.obj y ⟶ F.obj j) :
    F.tensorHom p q f g ≫ F.tensorHom q r h l = F.tensorHom p r (f ≫ h) (g ≫ l) := by
  simp [tensorHom, tensorHom_comp_tensorHom_assoc]

theorem tensorHom_id {a b c} (p : DisjointUnion a b c) : F.tensorHom p p (𝟙 _) (𝟙 _) = 𝟙 _ := by
  simp [tensorHom]

@[reassoc] theorem tensorIso_tensorHom {a b c x y z} (p : DisjointUnion a b c) (q : DisjointUnion x y z)
    (f : F.obj a ⟶ F.obj x) (g : F.obj b ⟶ F.obj y) :
    (F.tensorIso p).hom ≫ F.tensorHom p q f g = (f ⊗ₘ g) ≫ (F.tensorIso q).hom := by
  simp [tensorHom]

theorem tensorHom_empty {a x} (f : F.obj a ⟶ F.obj x) :
    F.tensorHom (.emptyRight a) (.emptyRight x) f (𝟙 _) = f := by
  apply (cancel_epi (ρ_ _).hom).mp
  rw [← F.unit, assoc, F.tensorIso_tensorHom, _root_.CategoryTheory.MonoidalCategory.tensorHom_id, whisker_exchange_assoc,
      F.unit, F.unit]
  exact rightUnitor_naturality f

theorem tensorHom_swap {a b c x y z} (p : DisjointUnion a b c) (q : DisjointUnion x y z)
    (f : F.obj a ⟶ F.obj x) (g : F.obj b ⟶ F.obj y) :
    F.tensorHom p q f g = F.tensorHom p.swap q.swap g f := by
  apply (cancel_epi (F.tensorIso p).hom).mp
  rw [tensorIso_tensorHom, ← F.braid p, assoc, tensorIso_tensorHom, ← braiding_naturality_assoc, F.braid]

theorem tensorHom_assoc {x y z a b c x' y' z' a' b' c'}
    (p : DisjointUnion x y a) (q : DisjointUnion a z c) (r : DisjointUnion y z b) (s : DisjointUnion x b c)
    (p' : DisjointUnion x' y' a') (q' : DisjointUnion a' z' c') (r' : DisjointUnion y' z' b') (s' : DisjointUnion x' b' c')
    (f : F.obj x ⟶ F.obj x') (g : F.obj y ⟶ F.obj y') (h : F.obj z ⟶ F.obj z') :
    F.tensorHom q q' (F.tensorHom p p' f g) h = F.tensorHom s s' f (F.tensorHom r r' g h) := by
  apply (cancel_epi (F.tensorIso q).hom).mp
  apply (cancel_epi ((F.tensorIso p).hom ▷ F.obj z)).mp
  rw [F.tensorIso_tensorHom, F.associative_assoc p q r s, F.tensorIso_tensorHom]
  rw [← _root_.CategoryTheory.MonoidalCategory.tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, id_comp, id_comp, tensorIso_tensorHom, tensorIso_tensorHom]
  conv_lhs => rw [← comp_id h, ← tensorHom_comp_tensorHom, _root_.CategoryTheory.MonoidalCategory.tensorHom_id, assoc,
                   F.associative p' q' r' s', associator_naturality_assoc]
  conv_rhs => rw [← comp_id f, ← tensorHom_comp_tensorHom, id_tensorHom, assoc]

end WireModel

end

end OAI.Tactic.MonoidalDiagram

namespace OAI.Tactic.MonoidalDiagram

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe v u

structure Usage where
  events : Nat
  inputs : Nat
  outputs : Nat

namespace Usage

def nil : Usage := ⟨0, 0, 0⟩

def add (p q : Usage) : Usage :=
  ⟨p.events ||| q.events, p.inputs ||| q.inputs, p.outputs ||| q.outputs⟩

structure Compatible (p q : Usage) : Prop where
  events : DisjointMasks p.events q.events
  inputs : DisjointMasks p.inputs q.inputs
  outputs : DisjointMasks p.outputs q.outputs

theorem compatible_nil (p) : Compatible p nil :=
  ⟨(DisjointUnion.emptyRight _).disjoint, (DisjointUnion.emptyRight _).disjoint, (DisjointUnion.emptyRight _).disjoint⟩

theorem add_nil (p) : add p nil = p := by simp [nil, add]

def wires (p : Usage) : Nat := p.inputs ||| p.outputs

theorem add_assoc (p q r) : add (add p q) r = add p (add q r) := by
  simp [add, Nat.or_assoc]

theorem nil_add (p) : add nil p = p := by simp [nil, add]

variable {p q r : Usage}

theorem Compatible.symm (h : p.Compatible q) : q.Compatible p where
  events := by ms_tag_eq [h.events]
  inputs := by ms_tag_eq [h.inputs]
  outputs := by ms_tag_eq [h.outputs]

theorem compatible_add_right : p.Compatible (add q r) ↔ p.Compatible q ∧ p.Compatible r := by
  constructor
  · intro h
    have a := h.events
    have b := h.inputs
    have c := h.outputs
    dsimp only [add] at a b c
    constructor <;>
      exact ⟨by ms_tag_eq [a], by ms_tag_eq [b], by ms_tag_eq [c]⟩
  · rintro ⟨h,k⟩
    constructor <;> dsimp only [add]
    · ms_tag_eq [h.events, k.events]
    · ms_tag_eq [h.inputs, k.inputs]
    · ms_tag_eq [h.outputs, k.outputs]

theorem compatible_add_left : (add q r).Compatible p ↔ q.Compatible p ∧ r.Compatible p :=
  ⟨fun h => (compatible_add_right.mp h.symm).imp Compatible.symm Compatible.symm,
   fun h => (compatible_add_right.mpr (h.imp Compatible.symm Compatible.symm)).symm⟩

theorem add_left_comm (p q r) : add p (add q r) = add q (add p r) := by
  dsimp only [add]
  congr 1 <;> ms_tag_eq []

end Usage

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

structure WireIso (F : WireModel C) (x : Nat) where
  obj : C
  iso : obj ≅ F.obj x

variable {F : WireModel C}

def transportHom {x y} (s : WireIso F x) (t : WireIso F y) (f : s.obj ⟶ t.obj) :
    F.obj x ⟶ F.obj y :=
  s.iso.inv ≫ f ≫ t.iso.hom

structure Event (F : WireModel C) where
  inputMask : Nat
  outputMask : Nat
  src : WireIso F inputMask
  dst : WireIso F outputMask
  arrow : src.obj ⟶ dst.obj

structure EventFamily (F : WireModel C) where
  event : Nat → Event F

variable (S : EventFamily F)

def EventFamily.usage (i : Nat) : Usage := ⟨1 <<< i, (S.event i).inputMask, (S.event i).outputMask⟩

def Event.hom (e : Event F) : F.obj e.inputMask ⟶ F.obj e.outputMask :=
  transportHom e.src e.dst e.arrow

structure Step (i x y : Nat) where
  rest : Nat
  before : DisjointUnion (S.event i).inputMask rest x
  after : DisjointUnion (S.event i).outputMask rest y

namespace Step

variable {S} {i x y : Nat}

def hom (u : Step S i x y) : F.obj x ⟶ F.obj y :=
  F.tensorHom u.before u.after (S.event i).hom (𝟙 _)

theorem rest_eq (u : Step S i x y) {z} (v : Step S i x z) : u.rest = v.rest := by
  ms_tag_eq [u.before.disjoint, u.before.union_eq, v.before.disjoint, v.before.union_eq]

theorem target_eq (u : Step S i x y) {z} (v : Step S i x z) : y = z := by
  rw [← u.after.union_eq, ← v.after.union_eq, u.rest_eq v]

theorem unique (u v : Step S i x y) : u = v := by
  have h := u.rest_eq v
  cases u; cases v; cases h; rfl

def ofEvent (S : EventFamily F) (i) : Step S i (S.event i).inputMask (S.event i).outputMask :=
  ⟨0, .emptyRight _, .emptyRight _⟩

theorem ofEvent_hom (S : EventFamily F) (i) : (ofEvent S i).hom = (S.event i).hom :=
  F.tensorHom_empty _

theorem tensor_id (u : Step S i x y)
    {k a b} (p : DisjointUnion x k a) (q : DisjointUnion y k b) :
    ∃ v : Step S i a b, F.tensorHom p q u.hom (𝟙 _) = v.hom := by
  have r : DisjointUnion u.rest k (u.rest ||| k) :=
    ⟨by ms_tag_eq [u.before.union_eq, p.disjoint], rfl⟩
  let v : Step S i a b := {
    rest := u.rest ||| k
    before := ⟨by ms_tag_eq [p.disjoint, u.before.disjoint, u.before.union_eq],
               by ms_tag_eq [p.union_eq, u.before.union_eq]⟩
    after := ⟨by ms_tag_eq [q.disjoint, u.after.disjoint, u.after.union_eq],
              by ms_tag_eq [q.union_eq, u.after.union_eq]⟩
  }
  refine ⟨v, ?_⟩
  unfold hom
  rw [F.tensorHom_assoc u.before p r v.before u.after q r v.after, F.tensorHom_id]

theorem diamond (u : Step S i x y) {j z} (v : Step S j x z)
    (fit : (S.usage i).Compatible (S.usage j)) :
    ∃ w, ∃ u' : Step S i z w, ∃ v' : Step S j y w,
        u.hom ≫ v'.hom = v.hom ≫ u'.hom := by
  let t := u.rest &&& v.rest
  let s := (S.event j).outputMask ||| t
  have ij : DisjointMasks (S.event i).inputMask (S.event j).inputMask := fit.inputs
  have ij' : DisjointMasks (S.event i).outputMask (S.event j).outputMask := fit.outputs
  have h : DisjointUnion (S.event i).inputMask t v.rest :=
    ⟨by unfold t; ms_tag_eq [u.before.disjoint],
     by unfold t; ms_tag_eq [ij, u.before.union_eq, v.before.union_eq]⟩
  let small : Step S j u.rest s := {
    rest := t
    before := ⟨by unfold t; ms_tag_eq [v.before.disjoint],
               by unfold t; ms_tag_eq [ij, u.before.union_eq, v.before.union_eq]⟩
    after := ⟨by ms_tag_eq [h.union_eq, v.after.disjoint], rfl⟩
  }
  have p : DisjointUnion (S.event i).inputMask s z :=
    ⟨by unfold s; ms_tag_eq [h.disjoint, h.union_eq, v.after.disjoint],
     by unfold s; ms_tag_eq [h.union_eq, v.after.union_eq]⟩
  have q : DisjointUnion (S.event i).outputMask s ((S.event i).outputMask ||| s) :=
    ⟨by unfold s t; ms_tag_eq [ij', u.after.disjoint], rfl⟩

  obtain ⟨v₀,h₀⟩ := small.tensor_id u.before.swap p.swap
  obtain ⟨v',h'⟩ := small.tensor_id u.after.swap q.swap
  rw [v₀.unique v, F.tensorHom_swap] at h₀
  rw [F.tensorHom_swap] at h'
  refine ⟨_, ⟨s, p, q⟩, v', ?_⟩
  rw [← h', ← h₀]
  unfold hom
  rw [F.tensorHom_comp, F.tensorHom_comp, id_comp, id_comp, comp_id, comp_id]

end Step

inductive Walk : {x y : Nat} → Usage → (F.obj x ⟶ F.obj y) → Prop
  | nil (x) : Walk .nil (𝟙 (F.obj x))
  | cons {x y z i p} {g : F.obj y ⟶ F.obj z} (u : Step S i x y)
      (fit : (S.usage i).Compatible p) (tail : Walk p g) :
      Walk ((S.usage i).add p) (u.hom ≫ g)

namespace Walk

variable {S}

theorem atom (S : EventFamily F) (i) : Walk S (S.usage i) (S.event i).hom := by
  have h := cons (Step.ofEvent S i) (Usage.compatible_nil _) (.nil _)
  rwa [Usage.add_nil, Step.ofEvent_hom, comp_id] at h

variable {x y z : Nat} {p q : Usage} {f : F.obj x ⟶ F.obj y}

theorem comp (m : Walk S p f) {g : F.obj y ⟶ F.obj z}
    (n : Walk S q g) (h : p.Compatible q) :
    Walk S (p.add q) (f ≫ g) := by
  induction m with
  | nil =>
    rw [Usage.nil_add, id_comp]
    exact n
  | cons u fit _ ih =>
    obtain ⟨a,b⟩ := Usage.compatible_add_left.mp h
    rw [Usage.add_assoc, assoc]
    exact cons u (Usage.compatible_add_right.mpr ⟨fit,a⟩) (ih n b)

theorem tensor_id (m : Walk S p f) {k a b}
    (i : DisjointUnion x k a) (j : DisjointUnion y k b) (d : DisjointMasks p.wires k) :
    Walk S p (F.tensorHom i j f (𝟙 _)) := by
  induction m generalizing a b with
  | nil =>
    cases i.union_eq.symm.trans j.union_eq
    rw [F.tensorHom_id]
    exact nil _
  | @cons x y z t p g u fit _ ih =>
    change DisjointMasks (((S.event t).inputMask ||| p.inputs) ||| ((S.event t).outputMask ||| p.outputs)) k at d
    have e : DisjointUnion y k (y ||| k) :=
      ⟨by ms_tag_eq [d, i.disjoint, u.before.union_eq, u.after.union_eq], rfl⟩
    obtain ⟨v,h⟩ := u.tensor_id i e
    rw [← comp_id (𝟙 (F.obj k)), ← F.tensorHom_comp i e j, h]
    exact cons v fit (ih e j (by unfold Usage.wires; ms_tag_eq [d]))

theorem tensor (m : Walk S p f) {w} {g : F.obj z ⟶ F.obj w}
    (n : Walk S q g)
    {a b} (i : DisjointUnion x z a) (j : DisjointUnion y w b) (fit : p.Compatible q)
    (d : DisjointMasks (y ||| p.wires) (z ||| q.wires)) :
    Walk S (p.add q) (F.tensorHom i j f g) := by
  have k : DisjointUnion y z (y ||| z) := ⟨by ms_tag_eq [d], rfl⟩
  have n' := n.tensor_id k.swap j.swap (by ms_tag_eq [d])
  rw [F.tensorHom_swap] at n'
  rw [← comp_id f, ← id_comp g, ← F.tensorHom_comp i k j]
  exact (m.tensor_id i k (by ms_tag_eq [d])).comp n' fit

def UsesEvent (p : Usage) (i : Nat) : Prop := p.events.testBit i = true

theorem usesEvent_head (S : EventFamily F) (p : Usage) (i : Nat) : UsesEvent ((S.usage i).add p) i := by
  simp [UsesEvent, Usage.add, EventFamily.usage, Nat.shiftLeft_eq]

theorem usesEvent_tail {i j : Nat} (h : UsesEvent ((S.usage j).add p) i) (e : j ≠ i) : UsesEvent p i := by
  simpa [UsesEvent, Usage.add, EventFamily.usage, Nat.shiftLeft_eq, Nat.testBit_two_pow, e] using h

theorem compatible_event (m : Walk S p f) {i} (h : UsesEvent p i) (fit : q.Compatible p) :
    q.Compatible (S.usage i) := by
  induction m with
  | nil => simp [UsesEvent, Usage.nil] at h
  | @cons _ _ _ j _ _ _ _ _ ih =>
    obtain ⟨a,b⟩ := Usage.compatible_add_right.mp fit
    by_cases e : j = i
    · exact e ▸ a
    · exact ih (usesEvent_tail h e) b

theorem factor_event (m : Walk S p f) {i} (u : Step S i x z) (h : UsesEvent p i) :
    ∃ q, p = (S.usage i).add q ∧ (S.usage i).Compatible q ∧
    ∃ g, Walk S q g ∧ f = u.hom ≫ g := by
  induction m generalizing z with
  | nil => simp [UsesEvent, Usage.nil] at h
  | @cons x y t j p f v fit tail ih =>
    by_cases e : j = i
    · subst j
      cases u.target_eq v
      exact ⟨p, rfl, fit, f, tail, by rw [u.unique v]⟩
    · have m := usesEvent_tail h e
      have d := (tail.compatible_event m fit).symm
      obtain ⟨w,u',v',comm⟩ := u.diamond v d
      obtain ⟨q,he,df,g,rest,eq⟩ := ih u' m
      subst p
      exact ⟨_, Usage.add_left_comm .., Usage.compatible_add_right.mpr ⟨d,df⟩, _,
        cons v' (Usage.compatible_add_right.mp fit).2 rest, by rw [eq, ← assoc, ← comm, assoc]⟩

theorem empty_eq (m : Walk S p f) (e : p.events = 0) :
    ∃ h : x = y, f = eqToHom (congrArg F.obj h) := by
  cases m with
  | nil => exact ⟨rfl,rfl⟩
  | @cons _ _ _ i p =>
    have a := usesEvent_head S p i
    simp [UsesEvent,e] at a

theorem unique (m : Walk S p f) {g : F.obj x ⟶ F.obj y}
    (n : Walk S q g) (e : p.events = q.events) :
    f = g := by
  induction m generalizing q with
  | nil =>
    obtain ⟨_,rfl⟩ := n.empty_eq e.symm
    rfl
  | @cons x y z i p f u fit _ ih =>
    have h : UsesEvent q i := by unfold UsesEvent; rw [← e]; exact usesEvent_head ..
    obtain ⟨r,eq,d,k,l,gk⟩ := n.factor_event u h
    subst q
    dsimp only [Usage.add] at e
    rw [gk, ih l (by ms_tag_eq [fit.events, d.events, e])]

end Walk

end

end OAI.Tactic.MonoidalDiagram
