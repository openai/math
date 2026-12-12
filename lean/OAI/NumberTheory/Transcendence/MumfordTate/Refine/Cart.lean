module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cube
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.AllPull

/-! # Cartesian cubes

An objectwise universal property and existence in categories with pullbacks.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Opposite
open OAI.NumberTheory.Transcendence.Refine

namespace OAI.NumberTheory.Transcendence.Cube

variable {ι : Type} {C : Type*} [Category* C]

/-! ## Universal property for arbitrary cartesian cubes -/

namespace IsCartesian
variable {X : Cube ι ⥤ C}

theorem up (h : IsCartesian X)
    (a : Cube ι) {T : C} (b : T ⟶ X.obj empty)
    (c : ∀ i ∈ a.unop, T ⟶ X.obj (one i))
    (hc : ∀ i hi, c i hi ≫ X.map (stop _) = b) :
    ∃! g : T ⟶ X.obj a, g ≫ X.map (stop _) = b ∧
      ∀ i hi, g ≫ X.map (tooth hi) = c i hi := by
  obtain ⟨a⟩ := a
  induction a using Finset.cons_induction with
  | empty =>
    change ∃! g : T ⟶ X.obj empty, _
    change ∃! g, g ≫ X.map (𝟙 empty) = b ∧ ∀ i (h : i ∈ (∅ : Finset ι)), _
    simp
  | cons i a hi ih =>
    let z : Cube ι := op (Finset.cons i a hi)
    have he : i ∈ z.unop := by simp [z]
    let q : z ⟶ op a := face (fun j hj ↦ (Finset.mem_cons (h := hi)).mpr (.inr hj))
    obtain ⟨d, ⟨db, dc⟩, du⟩ :=
      ih (fun j hj ↦ c j (subset q hj)) (fun _ _ ↦ hc _ _)
    have sq := h (tooth he) q (stop _) (stop _)
      (by simp [z])
      (by simp [hi])
    refine ⟨sq.lift (c i he) d ((hc i he).trans db.symm), ⟨?_, ?_⟩, ?_⟩
    · have rel : stop z = q ≫ stop _ := Subsingleton.elim _ _
      rw [rel, X.map_comp, ← Category.assoc, sq.lift_snd, db]
    · intro j hj
      rcases (Finset.mem_cons (h := hi)).mp hj with rfl|hj'
      · apply sq.lift_fst
      · have rel : tooth hj = q ≫ tooth hj' := Subsingleton.elim _ _
        rw [rel, X.map_comp, ← Category.assoc, sq.lift_snd, dc]
    · rintro g ⟨gb, gc⟩
      refine sq.hom_ext (by rw [sq.lift_fst, gc]) ?_
      rw [sq.lift_snd]
      refine du _ ⟨?_, ?_⟩
      · rw [Category.assoc, ← X.map_comp]
        exact gb
      · intro j hj
        rw [Category.assoc, ← X.map_comp]
        exact gc j (subset q hj)

section
variable (h : IsCartesian X)
    (a : Cube ι) {T : C} (b : T ⟶ X.obj empty)
    (c : ∀ i ∈ a.unop, T ⟶ X.obj (one i))
    (hc : ∀ i hi, c i hi ≫ X.map (stop _) = b)
include h hc

def lift : T ⟶ X.obj a := (h.up a b c hc).exists.choose

@[reassoc (attr := simp)] theorem lift_stop :
    h.lift a b c hc ≫ X.map (stop _) = b :=
  (h.up a b c hc).exists.choose_spec.1

@[reassoc (attr := simp)] theorem lift_tooth (i : ι) (hi : i ∈ a.unop) :
    h.lift a b c hc ≫ X.map (tooth hi) = c i hi :=
  (h.up a b c hc).exists.choose_spec.2 _ _
end

theorem hom_ext (h : IsCartesian X) {a : Cube ι} {T : C} {g g' : T ⟶ X.obj a}
    (b : g ≫ X.map (stop _) = g' ≫ X.map (stop _))
    (c : ∀ i (hi : i ∈ a.unop), g ≫ X.map (tooth hi) = g' ≫ X.map (tooth hi)) : g = g' :=
  (h.up a (g' ≫ X.map (stop _)) (fun _ hi ↦ g' ≫ X.map (tooth hi)) (by
      intro i hi
      rw [Category.assoc, ← X.map_comp]
      rfl)).unique ⟨b,c⟩ ⟨rfl, fun _ _ ↦ rfl⟩

section
variable (h : IsCartesian X) {Y : Cube ι ⥤ C}
  (b : Y.obj empty ⟶ X.obj empty)

variable (c : ∀ i, Y.obj (one i) ⟶ X.obj (one i))
  (hc : ∀ i, c i ≫ X.map (stop _) = Y.map (stop _) ≫ b)
include h hc

/-- Extending a transformation into a cartesian cube from its origin and axes. -/
def extend : Y ⟶ X where
  app a := h.lift _ (Y.map (stop _) ≫ b) (fun i hi ↦ Y.map (tooth hi) ≫ c i) (by
    intro i hi
    rw [Category.assoc, hc, ← Category.assoc, ← Y.map_comp]
    rfl)
  naturality a a' f := by
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, ← X.map_comp]
      rw [show f ≫ stop _ = stop a from rfl, lift_stop, lift_stop, ← Category.assoc, ← Y.map_comp]
      rfl
    · intro i hi
      rw [Category.assoc, Category.assoc, ← X.map_comp]
      rw [show f ≫ tooth hi = tooth (subset f hi) from rfl,
          lift_tooth, lift_tooth, ← Category.assoc, ← Y.map_comp]
      rfl

@[simp] theorem extend_empty : (h.extend b c hc).app empty = b := by
  rw [← Category.comp_id ((h.extend ..).app _), ← X.map_id]
  dsimp only [extend]
  rw [show 𝟙 (empty : Cube ι) = stop empty from rfl, lift_stop,
    show stop (empty : Cube ι) = 𝟙 _ from rfl, Y.map_id, Category.id_comp]

@[simp] theorem extend_one (i : ι) : (h.extend b c hc).app (one i) = c i := by
  rw [← Category.comp_id ((h.extend ..).app _), ← X.map_id]
  have hi : i ∈ (one i).unop := by simp
  dsimp only [extend]
  rw [show 𝟙 (one i) = tooth hi from rfl, lift_tooth, show tooth hi = 𝟙 _ from rfl,
      Y.map_id, Category.id_comp]

end

theorem nat_ext (h : IsCartesian X) {Y : Cube ι ⥤ C} {t t' : Y ⟶ X}
    (b : t.app empty = t'.app empty) (c : ∀ i, t.app (one i) = t'.app (one i)) :
    t = t' := by
  apply NatTrans.ext
  funext a
  apply h.hom_ext
  · rw [← t.naturality, ← t'.naturality, b]
  · intro i hi
    rw [← t.naturality, ← t'.naturality, c]
end IsCartesian

/-! ## Existence -/

section Create
variable [HasPullbacks C]
variable {X : C} {Y : ι → C} (f : ∀ i, Y i ⟶ X)

namespace Construction

def u (a : Cube ι) :
    AllPull (fun _ : a.unop ↦ 𝟙 X) (fun i ↦ f i.1) :=
  if h : a.unop.card = 0 then
    letI : IsEmpty (a.unop : Type) := by
      rw [Finset.card_eq_zero.mp h]
      infer_instance
    AllPull.empty _ _
  else Classical.ofNonempty

abbrev v (a : Cube ι) := (u f a).W
def p (a : Cube ι) : v f a ⟶ X := (u f a).p
def q {a : Cube ι} {i : ι} (hi : i ∈ a.unop) : v f a ⟶ Y i := (u f a).q ⟨i,hi⟩
theorem q_comm {a : Cube ι} {i : ι} (hi : i ∈ a.unop) : q f hi ≫ f i = p f a :=
  ((u f a).comm ⟨i,hi⟩).trans (Category.comp_id _)

theorem ext {a : Cube ι} {T : C} {g g' : T ⟶ v f a}
    (hp : g ≫ p f a = g' ≫ p f a)
    (hq : ∀ i (hi : i ∈ a.unop), g ≫ q f hi = g' ≫ q f hi) : g = g' :=
  (u f a).hom_ext hp (fun i ↦ hq i i.2)

def e {a b : Cube ι} (h : a ⟶ b) : v f a ⟶ v f b :=
  (u f b).lift (p f a) (fun i ↦ q f (subset h i.2))
    (fun _ ↦ (u f a).comm _)

@[reassoc (attr := simp)]
theorem e_p {a b : Cube ι} (h : a ⟶ b) : e f h ≫ p f b = p f a := by
  unfold e p
  erw [AllPull.lift_p]

@[reassoc (attr := simp)]
theorem e_q {a b : Cube ι} (h : a ⟶ b) {i : ι} (hi : i ∈ b.unop) :
    e f h ≫ q f hi = q f (subset h hi) := by
  unfold e q
  erw [AllPull.lift_q]

theorem e_comp {a b c : Cube ι} (h : a ⟶ b) (k : b ⟶ c) :
    e f h ≫ e f k = e f (h ≫ k) :=
  ext f (by simp) (by simp)

theorem pb {a b c d : Cube ι} (ab : a ⟶ b) (ac : a ⟶ c) (bd : b ⟶ d) (cd : c ⟶ d)
    (ha : ∀ i ∈ a.unop, i ∈ b.unop ∨ i ∈ c.unop)
    (hd : ∀ i ∈ b.unop, i ∈ c.unop → i ∈ d.unop) :
    IsPullback (e f ab) (e f ac) (e f bd) (e f cd) := by
  classical
  refine IsPullback.mk' (by rw [e_comp, e_comp]; rfl) ?_ ?_
  · intro T g g' hb hc
    refine ext f ?_ ?_
    · rw [← e_p f ab, ← Category.assoc, hb, Category.assoc]
    · intro i hi
      rcases ha _ hi with h|h
      · rw [← e_q f ab h, ← Category.assoc, hb, Category.assoc]
      · rw [← e_q f ac h, ← Category.assoc, hc, Category.assoc]
  · intro T l r he
    have h0 : l ≫ p f b = r ≫ p f c := by
      rw [← e_p f bd, ← Category.assoc, he, Category.assoc, e_p]
    let legs (i : ι) (hi : i ∈ a.unop) : T ⟶ Y i :=
      if h : i ∈ b.unop then l ≫ q f h else r ≫ q f ((ha i hi).resolve_left h)
    have hb (i) (hi : i ∈ b.unop) :
        legs i (subset ab hi) = l ≫ q f hi := dite_eq_left hi
    have hc (i) (hi : i ∈ c.unop) :
        legs i (subset ac hi) = r ≫ q f hi := by
      by_cases h : i ∈ b.unop
      · rw [hb i h, ← e_q f bd (hd i h hi), ← Category.assoc, he, Category.assoc, e_q]
      · exact dite_eq_right h

    have hw : ∀ i : a.unop, legs i i.2 ≫ f i.val = (l ≫ p f b) ≫ 𝟙 X := by
      rintro ⟨i,hi⟩
      change legs i hi ≫ f i = _
      rcases ha i hi with h|h
      · rw [hb i h, Category.assoc, q_comm, Category.comp_id]
      · rw [hc i h, Category.assoc, q_comm, Category.comp_id, h0]
    obtain ⟨g, ⟨gp,gq⟩, _⟩ := (u f a).up (l ≫ p f b) (fun i ↦ legs i i.2) hw
    refine ⟨g, ext f ?_ ?_, ext f ?_ ?_⟩
    · rw [Category.assoc, e_p]; exact gp
    · intro i hi
      rw [Category.assoc, e_q]
      exact (gq ⟨i,_⟩).trans (hb i hi)
    · rw [Category.assoc, e_p]; exact gp.trans h0
    · intro i hi
      rw [Category.assoc, e_q]
      exact (gq ⟨i,_⟩).trans (hc i hi)

end Construction
open Construction

def cart : Cube ι ⥤ C where
  obj := v f
  map := e f
  map_id _ := Construction.ext f (by simp) (by simp)
  map_comp h k := (e_comp f h k).symm

theorem cart_isCartesian : IsCartesian (cart f) := fun i j k l ↦ pb f i j k l

@[simp] theorem cart_empty : (cart f).obj empty = X := rfl

/-- The base identification (identity; packaged for rewriting). -/
def cartEmpty : (cart f).obj empty ≅ X := Iso.refl X

def cartOne (i : ι) : (cart f).obj (one i) ≅ Y i := by
  let j : (one i).unop := ⟨i,by simp⟩
  have : IsIso ((u f (one i)).q j) := by
    refine (u f (one i)).property_q (MorphismProperty.isomorphisms C) j ?_ ?_
    · intro k ne
      exact (ne (Subtype.ext (Finset.mem_singleton.mp k.2))).elim
    · exact inferInstanceAs (IsIso (𝟙 X))
  exact @asIso _ _ _ _ ((u f (one i)).q j) this

theorem cart_one_w (i : ι) :
    (cart f).map (stop _) ≫ (cartEmpty f).hom = (cartOne f i).hom ≫ f i :=
  (e_p f (stop _)).trans (q_comm f (i := i) (a := one i) (by simp)).symm
end Create

end OAI.NumberTheory.Transcendence.Cube
