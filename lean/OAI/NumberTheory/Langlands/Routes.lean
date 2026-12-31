module

public import OAI.NumberTheory.Langlands.Slots
public import Mathlib.Data.Nat.Pairing

/-!
# Routing through lanes

A coherent supply of banks indexed by sets of natural numbers, equivariant
for injections of the natural numbers. Intended e.g. choosing seed lanes as
an infinite coinfinite set. Images of arbitrary sets, not necessarily unions
of singleton images (think ultraproduct).

* `Store.Routes`, `Slots.routes`, `Routes.pi`, `UFrame.routes`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Set

namespace Store

/-- System of lanes in a store. -/
structure Routes (S : Store) where
  place : Set ℕ → S.Region
  route : (ℕ ↪ ℕ) → S.Move
  empty : place ∅ = ⊥
  compl (r) : place rᶜ = (place r)ᶜ
  union (r t) : place (r ∪ t) = place r ⊔ place t
  bank {r : Set ℕ} : r.Nonempty → S.Bank (place r)
  refl : route (.refl ℕ) = 1
  trans (f g : ℕ ↪ ℕ) : route (f.trans g) = route g * route f
  act (f r) : S.act (route f) (place r) = place (f '' r)
  agree {r} {f g : ℕ ↪ ℕ} : EqOn f g r → S.Agree (place r) (route f) (route g)

namespace Routes

variable {S : Store} (R : S.Routes)

attribute [simp] empty compl union refl trans act

@[simp] theorem univ : R.place Set.univ = ⊤ := by
  simpa using R.compl ∅

@[simp] theorem inter (r t) : R.place (r ∩ t) = R.place r ⊓ R.place t := by
  apply compl_injective
  rw [← R.compl, Set.compl_inter, R.union, R.compl, R.compl, compl_inf]

@[simp] theorem diff (r t) : R.place (r \ t) = R.place r \ R.place t := by
  rw [Set.sdiff_eq, R.inter, R.compl, _root_.sdiff_eq]

theorem mono : Monotone R.place :=
  fun _ _ h => inf_eq_left.mp ((R.inter _ _).symm.trans (congrArg _ (inter_eq_left.mpr h)))

theorem disjoint {r t} (h : Disjoint r t) : Disjoint (R.place r) (R.place t) := by
  rw [disjoint_iff, ← R.inter, Set.disjoint_iff_inter_eq_empty.mp h, R.empty]

theorem act_top (f) : S.act (R.route f) ⊤ = R.place (Set.range f) := by
  rw [← R.univ, R.act, image_univ]

theorem fix {r} {f : ℕ ↪ ℕ} (h : EqOn f id r) : S.Agree (R.place r) (R.route f) 1 := by
  rw [← R.refl]
  exact R.agree h

/-- Lanes in a product store. -/
def pi {ι : Type*} {T : ι → Store} (p : ∀ i, (T i).Routes) : (Store.pi T).Routes where
  place r i := (p i).place r
  route f i := (p i).route f
  empty := funext fun i => (p i).empty
  compl _ := funext fun i => (p i).compl _
  union _ _ := funext fun i => (p i).union ..
  bank h := pi_bank.mpr fun i => (p i).bank h
  refl := funext fun i => (p i).refl
  trans _ _ := funext fun i => (p i).trans ..
  act _ _ := funext fun i => (p i).act ..
  agree h := pi_agree.mpr fun i => (p i).agree h

end Routes
end Store

/-- Lanes in an ultraproduct store. -/
def UFrame.routes {I : Type*} (U : UFrame I) {S : I → Store}
    (p : ∀ i, (S i).Routes) : (U.store S).Routes where
  place r := U.cls fun i => (p i).place r
  route f := U.cls fun i => (p i).route f
  empty := by ultra with i; exact (p i).empty
  compl r := by ultra with i; exact (p i).compl r
  union r t := by ultra with i; exact (p i).union ..
  bank h := by ultra with i; exact (p i).bank h
  refl := by ultra with i; exact (p i).refl
  trans _ _ := by ultra with i; exact (p i).trans ..
  act _ _ := by ultra with i; exact (p i).act ..
  agree h := by ultra with i; exact (p i).agree h

namespace Slots

/-- Action on serial numbers by routing the lane and leaving the number
within-lane unchanged. -/
def laneMap (f : ℕ ↪ ℕ) : ℕ ↪ ℕ where
  toFun n := Nat.pair (f n.unpair.1) n.unpair.2
  inj' := by
    intro m n h
    have he := congrArg Nat.unpair h
    dsimp only at he
    simp only [Nat.unpair_pair, Prod.mk.injEq] at he
    exact (Nat.pair_unpair m).symm.trans
      ((congrArg₂ Nat.pair (f.injective he.1) he.2).trans (Nat.pair_unpair n))

@[simp] theorem laneMap_pair (f) (a b) :
    laneMap f (Nat.pair a b) = Nat.pair (f a) b := by
  simp [laneMap]

variable (κ : Type*)

def lane (x : Slot κ) := x.2.unpair.1

theorem place_bank {r : Set ℕ} (h : r.Nonempty) :
    (store κ).Bank (lane κ ⁻¹' r) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨Move.serial ⟨Nat.pair n, ?_⟩, ?_⟩
  · intro x y e
    have he := congrArg Nat.unpair e
    rw [Nat.unpair_pair, Nat.unpair_pair] at he
    exact (Prod.mk.inj he).2
  · rintro _ ⟨x, -, rfl⟩
    change (Nat.pair n x.2).unpair.1 ∈ r
    simpa using hn

theorem act_place (f : ℕ ↪ ℕ) (r : Set ℕ) :
    Move.serial (laneMap f) '' (lane κ ⁻¹' r) = lane κ ⁻¹' (f '' r) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨lane κ y, hy, by simp [lane, Move.serial, laneMap]⟩
  · rintro ⟨a, ha, ea⟩
    refine ⟨(x.1, Nat.pair a x.2.unpair.2), ?_, ?_⟩
    · change (Nat.pair _ _).unpair.1 ∈ r
      rw [Nat.unpair_pair]
      exact ha
    · simp [Move.serial, ea, lane]

/-- Lanes in the slots. -/
def routes : (store κ).Routes where
  place r := lane κ ⁻¹' r
  route f := Move.serial (laneMap f)
  empty := rfl
  compl _ := rfl
  union _ _ := rfl
  bank h := place_bank κ h
  refl := Move.ext fun x => by simp [Move.serial, laneMap]
  trans f g := Move.ext fun x => by simp [Move.serial, laneMap]
  act := act_place κ
  agree {r f g} h := by
    rw [agree_iff]
    intro x hx
    have : f x.2.unpair.1 = g x.2.unpair.1 := h hx
    simp [Move.serial, laneMap, this]

end Slots
end OAI.NumberTheory.Langlands
