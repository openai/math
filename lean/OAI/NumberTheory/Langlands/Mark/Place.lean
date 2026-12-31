module

public import OAI.NumberTheory.Langlands.Mark.Circuit

/-!
# Placing a finite alphabet on marker wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet

/-- A coordinate system on a finite set of marker wires with given alphabet.
Agreement of the readings identifies agreement of configurations there.
This presentation avoids dependent types for the finite configurations. -/
@[ext]
structure Place (A : Type) where
  wires : Set Wire
  finite : wires.Finite
  marker : ∀ w ∈ wires, IsMarker w.tag
  read : Config → A
  eq_iff : ∀ {x y}, read x = read y ↔ Agree wires x y
  surj : Function.Surjective read

namespace Place

variable {A B : Type}

instance : CoeFun (Place A) (fun _ => Config → A) := ⟨read⟩
attribute [coe] read

/-- Change coordinates on the same wires. -/
def trans (p : Place A) (e : A ≃ B) : Place B where
  wires := p.wires
  finite := p.finite
  marker := p.marker
  read x := e (p x)
  eq_iff := e.injective.eq_iff.trans p.eq_iff
  surj := e.surjective.comp p.surj

@[simp] theorem wires_trans (p : Place A) (e : A ≃ B) : (p.trans e).wires = p.wires := rfl
@[simp] theorem trans_apply (p : Place A) (e : A ≃ B) (x) : p.trans e x = e (p x) := rfl

def unit : Place Unit where
  wires := ∅
  finite := Set.finite_empty
  marker _ h := h.elim
  read _ := ()
  eq_iff := ⟨fun _ _ h => h.elim, fun _ => rfl⟩
  surj _ := ⟨default, rfl⟩

def prod (p : Place A) (q : Place B) (h : Disjoint p.wires q.wires) : Place (A × B) where
  wires := p.wires ∪ q.wires
  finite := p.finite.union q.finite
  marker w hw := hw.elim (p.marker w) (q.marker w)
  read x := (p x, q x)
  eq_iff := by
    intro x y
    rw [Prod.mk.injEq, p.eq_iff, q.eq_iff]
    exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w),
      fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩⟩
  surj := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := p.surj a
    obtain ⟨y, rfl⟩ := q.surj b
    obtain ⟨z, hz, hz'⟩ := exists_agree p.wires x y
    refine ⟨z, Prod.ext (p.eq_iff.mpr hz) (q.eq_iff.mpr (hz'.mono ?_))⟩
    exact fun _ hw hs => Set.disjoint_left.mp h hs hw

@[simp] theorem wires_prod (p : Place A) (q : Place B) (h) :
    (p.prod q h).wires = p.wires ∪ q.wires := rfl

@[simp] theorem prod_apply (p : Place A) (q : Place B) (h x) :
    p.prod q h x = (p x, q x) := rfl

/-- Update the reading in a configuration. -/
def update (p : Place A) (x : Config) (a : A) : Config :=
  (exists_agree p.wires (p.surj a).choose x).choose

theorem update_off (p : Place A) (x a) : Agree p.wiresᶜ (p.update x a) x :=
  (exists_agree _ _ _).choose_spec.2

@[simp] theorem read_update (p : Place A) (x a) : p (p.update x a) = a :=
  (p.eq_iff.mpr (exists_agree _ _ _).choose_spec.1).trans (p.surj a).choose_spec

@[simp] theorem update_update (p : Place A) (x a b) :
    p.update (p.update x a) b = p.update x b :=
  Agree.eq (p.eq_iff.mp (by simp only [read_update]))
    ((p.update_off _ _).trans ((p.update_off _ _).trans (p.update_off _ _).symm))

@[simp] theorem update_read (p : Place A) (x) : p.update x (p x) = x :=
  Agree.eq (p.eq_iff.mp (p.read_update ..)) (p.update_off _ _)

/-- Gate applied on the placement. -/
def gate (p : Place A) : Equiv.Perm A →* Circuit where
  toFun e :=
    Circuit.mk {
      toFun := fun x => p.update x (e (p x))
      invFun := fun x => p.update x (e.symm (p x))
      left_inv := by
        intro x
        simp only [read_update, update_update, Equiv.symm_apply_apply, update_read]
      right_inv := by
        intro x
        simp only [read_update, update_update, Equiv.apply_symm_apply, update_read] }
      p.finite
      ⟨fun x => p.update_off _ _, by
        intro x y h
        apply p.eq_iff.mp
        simp only [Equiv.coe_fn_mk, read_update, p.eq_iff.mpr h]⟩
  map_one' := Circuit.ext fun x => p.update_read x
  map_mul' e e' := Circuit.ext fun x => by
    change p.update x (e (e' (p x))) =
      p.update (p.update x (e' (p x))) (e (p (p.update x (e' (p x)))))
    rw [update_update, read_update]

theorem gate_apply (p : Place A) (e x) :
    p.gate e x = p.update x (e (p x)) := rfl

@[simp] theorem read_gate (p : Place A) (e x) : p (p.gate e x) = e (p x) := p.read_update ..

theorem moves_gate (p : Place A) (e) : Moves p.wires (p.gate e) :=
  ⟨fun x => p.update_off x _, by
    intro x y h
    apply p.eq_iff.mp
    rw [read_gate, read_gate, p.eq_iff.mpr h]⟩

/-- A circuit sends one placement to another, acting separately
on complementary coordinates. -/
structure Sends (p q : Place A) (c : Circuit) : Prop where
  read (x : Config) : q (c x) = p x
  compl {x y : Config} : Agree q.wiresᶜ (c x) (c y) ↔ Agree p.wiresᶜ x y

end Place
end OAI.NumberTheory.Langlands.Mark
