module

public import OAI.NumberTheory.Langlands.Ripcord
public import OAI.SetTheory.Langlands.Few

/-!
# Zippers for static gates

A zipper is a nonlinear projection splitting a group of letters,
with the complementary projection given by subtraction.
Such a projection induces a piece, both signs of which we can read.
Small additive defect is sufficient for recognition as horizontal operators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open SetTheory.Langlands

open Function

structure Zipper (A : Type) [AddCommGroup A] where
  f : A → A
  zero : f 0 = 0
  splice (x y) : f (f x + (y - f y)) = f x

namespace Zipper

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (F : Zipper A)

def all (A : Type) [AddCommGroup A] : Zipper A where
  f := id
  zero := rfl
  splice := by simp

lemma fewAdd_all : FewAdd 1 (all A).f :=
  .one fun _ _ => rfl

lemma twice (x) : F.f (F.f x) = F.f x := by
  simpa only [F.zero, sub_self, add_zero] using F.splice x 0

def compl : Zipper A where
  f x := x - F.f x
  zero := by rw [F.zero, sub_self]
  splice x y := by rw [sub_sub_cancel, add_comm, F.splice, add_sub_cancel_left]

lemma compl_f (x) : F.compl.f x = x - F.f x := rfl

lemma fewAdd_compl {n} (h : FewAdd n F.f) : FewAdd n F.compl.f := by
  simpa only [one_mul] using! fewAdd_all.sub h

def Part : Type := Set.range F.f

def part (x : A) : F.Part := ⟨F.f x, x, rfl⟩

instance : Nonempty F.Part := ⟨F.part 0⟩

instance [Finite A] : Finite F.Part := inferInstanceAs (Finite (Set.range F.f))

def equiv : A ≃ F.Part × F.compl.Part where
  toFun x := (F.part x, F.compl.part x)
  invFun z := z.1.val + z.2.val
  left_inv x := add_sub_cancel ..
  right_inv := by
    rintro ⟨⟨_, x, rfl⟩, _, y, rfl⟩
    apply Prod.ext
    · exact Subtype.ext (F.splice x y)
    · apply Subtype.ext
      exact (congrArg (fun q => (F.f x + (y - F.f y)) - q) (F.splice x y)).trans
        (add_sub_cancel_left ..)

def cord : Ripcord A F.Part :=
  ⟨_, F.equiv⟩

abbrev pos : Reading A := F.cord.pos
abbrev neg : Reading A := F.cord.neg

lemma pos_same (x y) : F.pos.part.same x y ↔ F.f x = F.f y := Subtype.ext_iff
lemma neg_same (x y) : F.neg.part.same x y ↔ x - F.f x = y - F.f y := Subtype.ext_iff

lemma card_part_of {C : Type} (r : A → C) (hr : Surjective r)
    (h : ∀ x y, F.f x = F.f y ↔ r x = r y) :
    Nat.card F.Part = Nat.card C := by
  let e : F.Part ≃ C :=
    { toFun := fun t => r t.val
      invFun := fun c => F.part (surjInv hr c)
      left_inv := by
        rintro ⟨_, x, rfl⟩
        apply Subtype.ext
        refine (h _ x).mpr ?_
        exact (surjInv_eq hr _).trans ((h _ _).mp (F.twice x))
      right_inv := by
        intro c
        exact ((h _ _).mp (F.twice _)).trans (surjInv_eq hr c) }
  exact Nat.card_congr e

section embed
variable (p : B →+ A) (i : A →+ B) (h : ∀ x, p (i x) = x)

def embed (h : ∀ x, p (i x) = x) : Zipper B where
  f x := i (F.f (p x))
  zero := by rw [map_zero, F.zero, map_zero]
  splice x y := by rw [map_add, h, map_sub, h, F.splice]

lemma embed_f (x) : (F.embed p i h).f x = i (F.f (p x)) := rfl

lemma fewAdd_embed {n} (hf : FewAdd n F.f) : FewAdd n (F.embed p i h).f :=
  (hf.precomp p).postcomp i

lemma embed_pos (x y) :
    (F.embed p i h).pos.part.same x y ↔ F.f (p x) = F.f (p y) := by
  rw [pos_same, embed_f, embed_f, (LeftInverse.injective h).eq_iff]

lemma embed_card : Nat.card (F.embed p i h).Part = Nat.card F.Part := by
  apply card_part_of _ (F.part ∘ p)
  · rintro ⟨_, x, rfl⟩
    exact ⟨i x, by rw [comp_apply, h]; rfl⟩
  · intro x y
    rw [← pos_same, embed_pos]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h

end embed

/-- Head reading via additive projection with a potentially nonlinear section. -/
def head (p : A →+ B) (i : B → A) (h0 : i 0 = 0) (h : ∀ x, p (i x) = x) : Zipper A where
  f x := i (p x)
  zero := by rw [map_zero, h0]
  splice x y := by rw [map_add, map_sub, h, h, sub_self, add_zero]

lemma head_pos (p : A →+ B) (i : B → A) (h0 h) (x y) :
    (head p i h0 h).pos.part.same x y ↔ p x = p y := by
  rw [pos_same]
  exact (LeftInverse.injective h).eq_iff

lemma head_card (p : A →+ B) (i : B → A) (h0 h) :
    Nat.card (head p i h0 h).Part = Nat.card B := by
  apply card_part_of _ p (RightInverse.surjective h)
  intro x y
  rw [← pos_same, head_pos]

section exc

variable (r : A → B) (i : B →+ A) (h0 : r 0 = 0)
variable (h : ∀ x b, r (x + i b) = r x + b)

/-- Excursion reading. -/
def excursion (h0 : r 0 = 0) (h : ∀ x b, r (x + i b) = r x + b) : Zipper A where
  f x := i (r x)
  zero := by rw [h0, map_zero]
  splice x y := by
    rw [add_comm, h]
    have t := h (y - i (r y)) (r y)
    rw [sub_add_cancel] at t
    rw [add_right_cancel (t.symm.trans (zero_add _).symm), zero_add]

lemma excursion_pos (x y) :
    (excursion r i h0 h).pos.part.same x y ↔ r x = r y := by
  rw [pos_same]
  have e : LeftInverse r i := fun b => by
    simpa only [zero_add, h0] using h 0 b
  exact e.injective.eq_iff

end exc

section array
variable {I J : Type}

def array (G : I → Zipper A) : Zipper (I → A) where
  f x i := (G i).f (x i)
  zero := funext fun i => (G i).zero
  splice _ _ := funext fun i => (G i).splice ..

lemma array_f (G : I → Zipper A) (x i) : (array G).f x i = (G i).f (x i) := rfl

lemma fewAdd_array [Fintype I] (G : I → Zipper A) {n} (h : ∀ i, FewAdd n (G i).f) :
    FewAdd (n ^ Fintype.card I) (array G).f := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact FewAdd.pi fun i => (h i).precomp (Pi.evalAddMonoidHom _ i)

end array
end Zipper

section
variable {A : Type} [AddCommGroup A] {I J : Type} (e : J ↪ I)

/-- Address-group selectors. -/
def fetchPort : (I → A) →+ (J → A) where
  toFun x j := x (e j)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma fetchPort_apply (x : I → A) (j) : fetchPort e x j = x (e j) := rfl

def sendPort : (J → A) →+ (I → A) :=
  AddMonoidHom.mk' (fun x => extend e x 0) fun x y => by
    funext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      simp only [Pi.add_apply, e.injective.extend_apply]
    · simp only [Pi.add_apply, extend_apply' _ _ i h, Pi.zero_apply, add_zero]

lemma sendPort_apply (x : J → A) (j) : sendPort e x (e j) = x j :=
  e.injective.extend_apply x 0 j

lemma sendPort_miss (x : J → A) {i} (h : i ∉ Set.range e) : sendPort e x i = 0 :=
  extend_apply' _ _ _ h

lemma fetch_send (x : J → A) : fetchPort e (sendPort e x) = x :=
  funext (sendPort_apply e x)

namespace Zipper

variable (G : Zipper (J → A))

def place : Zipper (I → A) :=
  G.embed (fetchPort e) (sendPort e) (fetch_send e)

lemma place_f (x) : (G.place e).f x = sendPort e (G.f (fetchPort e x)) := rfl

lemma fewAdd_place {n} (h : FewAdd n G.f) : FewAdd n (G.place e).f := G.fewAdd_embed _ _ _ h

lemma place_pos (x y) :
    (G.place e).pos.part.same x y ↔ G.f (fetchPort e x) = G.f (fetchPort e y) :=
  embed_pos ..

lemma place_card : Nat.card (G.place e).Part = Nat.card G.Part := embed_card ..

variable [DecidableEq I] (i : I) (F : Zipper A)

def atCoord : Zipper (I → A) :=
  F.embed (Pi.evalAddMonoidHom _ i) (AddMonoidHom.single (fun _ => A) i)
    (Pi.single_eq_same (M := fun _ => A) i)

lemma atCoord_f (x) : (F.atCoord i).f x = Pi.single i (F.f (x i)) := rfl

lemma fewAdd_atCoord {n} (h : FewAdd n F.f) : FewAdd n (F.atCoord i).f :=
  F.fewAdd_embed _ _ _ h

lemma atCoord_card : Nat.card (F.atCoord i).Part = Nat.card F.Part := embed_card ..

end Zipper
end

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
