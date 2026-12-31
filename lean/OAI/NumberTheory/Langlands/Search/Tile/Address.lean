module

public import OAI.NumberTheory.Langlands.Search.Tile.MeshIndex

/-!
# Prefix dependence and cell addresses

We encode histories with full cell indices whose suffix has been masked out.
Only central prefixes require marker readings. At entrance to axis zero,
the bin is also unknown.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile

variable {g n : ℕ} {X : Ax g → Type*}

/-- Agreement on the first i axes. -/
def Agree (i : ℕ) (f f' : ∀ a, X a) : Prop :=
  ∀ a : Ax g, a.val < i → f a = f' a

namespace Agree
variable {f f' f'' : ∀ a, X a} {i j : ℕ}

lemma refl : Agree i f f := fun _ _ => rfl

lemma symm (h : Agree i f f') : Agree i f' f := fun a ha => (h a ha).symm

lemma trans (h : Agree i f f') (h' : Agree i f' f'') : Agree i f f'' :=
  fun a ha => (h a ha).trans (h' a ha)

lemma mono (h : Agree i f f') (hle : j ≤ i) : Agree j f f' :=
  fun a ha => h a (ha.trans_le hle)

lemma zero : Agree 0 f f' := fun _ h => (Nat.not_lt_zero _ h).elim

lemma eq (h : Agree (g + 1) f f') : f = f' := funext fun a => h a a.isLt

lemma update (a : Ax g) (u : X a) :
    Agree a (Function.update f a u) f :=
  fun _ h => Function.update_of_ne (Fin.lt_def.mpr h).ne ..

end Agree

variable {i j : ℕ} {a : Ax g}
variable {b b' : Bin n} {x x' : Cell g n}

/-- Agreement including bin, when past axis zero. -/
structure Here (i : ℕ) (b b' : Bin n) (x x' : Cell g n) : Prop where
  bin : i ≠ 0 → b = b'
  agree : Agree i x x'

lemma Here.zero : Here 0 b b' x x' :=
  ⟨fun h => (h rfl).elim, .zero⟩

lemma Here.refl : Here i b b x x :=
  ⟨fun _ => rfl, .refl⟩

lemma Here.mono (h : Here i b b' x x') (hle : j ≤ i) : Here j b b' x x' :=
  ⟨fun hj => h.bin (Nat.ne_zero_of_lt ((Nat.pos_of_ne_zero hj).trans_le hle)), h.agree.mono hle⟩

lemma Here.same (h : a ≠ 0 → b = b') : Here a.val b b' x x :=
  ⟨fun ha => h (fun e => ha (by rw [e]; rfl)), .refl⟩

lemma Here.symm (h : Here i b b' x x') : Here i b' b x' x :=
  ⟨fun hi => (h.bin hi).symm, h.agree.symm⟩

abbrev Address (g n : ℕ) := Option (Bin n) × Cell g n

def address (i : ℕ) (b : Bin n) (x : Cell g n) : Address g n :=
  (if i = 0 then none else some b, fun a => if a.val < i then x a else (0, 0))

lemma Here.address_eq (h : Here i b b' x x') : address i b x = address i b' x' := by
  unfold address
  congr 1
  · by_cases hi : i = 0
    · simp [hi]
    rw [h.bin hi]
  · funext a
    split
    next ha => exact h.agree a ha
    next => rfl

lemma here_of_address_eq (h : address i b x = address i b' x') : Here i b b' x x' := by
  constructor
  · intro hi
    simpa [address, hi] using congrArg Prod.fst h
  · intro a ha
    simpa [address, ha] using congrFun (congrArg Prod.snd h) a

/-- All squares processed so far are central. -/
def Live (i : ℕ) (b : Bin n) (x : Cell g n) : Prop :=
  ∀ a : Ax g, a.val < i → Central b (x a)

lemma Here.live (h : Here i b b' x x') : Live i b x ↔ Live i b' x' := by
  unfold Live
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [h.bin (Nat.ne_zero_of_lt ha), h.agree a ha]

lemma Live.zero : Live 0 b x := fun _ h => (Nat.not_lt_zero _ h).elim

lemma Live.mono (h : Live i b x) (hle : j ≤ i) : Live j b x :=
  fun a ha => h a (ha.trans_le hle)

lemma Center.live (h : Center b x) : Live i b x := fun a _ => h a

end OAI.NumberTheory.Langlands.Search.Tile
