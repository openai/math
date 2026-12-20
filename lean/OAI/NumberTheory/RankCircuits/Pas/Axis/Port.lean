module
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas

/-- A port exhibiting `A` as a coordinate in `S`. -/
structure Port (S A : Type*) where
  get : S → A
  put : S → A → S
  get_put : ∀ s a, get (put s a) = a
  put_get : ∀ s, put s (get s) = s
  put_put : ∀ s a b, put (put s a) b = put s b

namespace Port

attribute [simp] get_put put_get put_put

variable {S A B C D : Type*} (x : Port S A)

/-- `f` independent of port value. -/
def Free (f : S → B) : Prop := ∀ s a, f (x.put s a) = f s

/-- Ports are orthogonal. -/
structure Orth (y : Port S B) : Prop where
  free : x.Free y.get
  other : y.Free x.get
  put : ∀ s a b, y.put (x.put s a) b = x.put (y.put s b) a

/-- Same complement coordinates. -/
def Fiber (s t : S) : Prop := x.put s (x.get t) = t

lemma fiber_refl (s : S) : x.Fiber s s := x.put_get s

lemma fiber_put (s : S) (a : A) : x.Fiber s (x.put s a) := by simp [Fiber]

lemma put_injective (s : S) : Function.Injective (x.put s) :=
  Function.LeftInverse.injective (x.get_put s)

lemma surject [Nonempty S] : Function.Surjective x.get :=
  fun a => ⟨_, x.get_put (Classical.ofNonempty) a⟩

variable {x} {y : Port S B} {s t u : S}

lemma Orth.symm (h : x.Orth y) : y.Orth x :=
  ⟨h.other, h.free, fun _ _ _ => (h.put ..).symm⟩

lemma Fiber.put (h : x.Fiber s t) (a : A) : x.put s a = x.put t a := by
  nth_rw 1 [← h]
  simp

lemma Fiber.symm (h : x.Fiber s t) : x.Fiber t s :=
  (h.put _).symm.trans (x.put_get _)

lemma Fiber.trans (h : x.Fiber s t) (g : x.Fiber t u) : x.Fiber s u :=
  (h.put _).trans g

lemma Fiber.eq (h : x.Fiber s t) (he : x.get s = x.get t) : s = t := by
  simpa [Fiber, ← he] using h

lemma Free.fiber {f : S → B} (hf : x.Free f) (h : x.Fiber s t) : f t = f s := by
  rw [← h]; exact hf _ _

lemma free_const (b : B) : x.Free (fun _ => b) := fun _ _ => rfl

lemma Free.map {f : S → B} (hf : x.Free f) (k : B → C) :
    x.Free (fun s => k (f s)) :=
  fun _ _ => congrArg k (hf ..)

lemma Free.map₂ {f : S → B} {g : S → C} (hf : x.Free f) (hg : x.Free g)
    (k : B → C → D) : x.Free (fun s => k (f s) (g s)) := by
  intro s a; dsimp only; rw [hf, hg]

lemma ext {x x' : Port S A} (h : ∀ s, x.get s = x'.get s)
    (k : ∀ s a, x.put s a = x'.put s a) : x = x' := by
  have hg := funext h
  have hp := funext (fun s => funext (k s))
  cases x; cases x'; cases hg; cases hp; rfl

variable (x y)

/-- Product decomposition (with a reference value to realize the complement). -/
def split (a₀ : A) : S ≃ A × {s : S // x.get s = a₀} where
  toFun s := (x.get s, ⟨x.put s a₀, x.get_put ..⟩)
  invFun p := x.put p.2.val p.1
  left_inv s := by simp
  right_inv := by rintro ⟨a, s, rfl⟩; simp

/-- Coordinate is all of `S`, after reindexing. -/
def full (e : S ≃ A) : Port S A where
  get := e
  put _ := e.symm
  get_put _ := e.right_inv
  put_get := e.left_inv
  put_put _ _ _ := rfl

def trivial : Port S Unit where
  get _ := ()
  put s _ := s
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

lemma orth_trivial : x.Orth trivial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

def fst : Port (A × B) A where
  get := Prod.fst
  put s a := (a,s.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def snd : Port (A × B) B where
  get := Prod.snd
  put s b := (s.1,b)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

lemma fst_orth_snd : (fst : Port (A × B) A).Orth snd :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Restrict to a sub-coordinate. -/
def sub (z : Port A C) : Port S C where
  get s := z.get (x.get s)
  put s c := x.put s (z.put (x.get s) c)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp

lemma sub_get (z : Port A C) (s : S) : (x.sub z).get s = z.get (x.get s) := rfl

lemma sub_put (z : Port A C) (s : S) (c : C) :
    (x.sub z).put s c = x.put s (z.put (x.get s) c) := rfl

lemma sub_fiber (z : Port A C) :
    (x.sub z).Fiber s t ↔ x.Fiber s t ∧ z.Fiber (x.get s) (x.get t) := by
  simp only [Fiber, sub_get, sub_put]
  constructor
  · intro h
    have hz := congrArg x.get h
    rw [get_put] at hz
    rw [hz] at h
    exact ⟨h, hz⟩
  · rintro ⟨h, k⟩; rw [k, h]

lemma sub_assoc (z : Port A C) (w : Port C D) : (x.sub z).sub w = x.sub (z.sub w) := rfl

variable {x y}

lemma Free.sub {f : S → B} (hf : x.Free f) (z : Port A C) :
    (x.sub z).Free f :=
  fun _ _ => hf ..

lemma Orth.sub_left (h : x.Orth y) (z : Port A C) : (x.sub z).Orth y where
  free := h.free.sub z
  other := h.other.map z.get
  put _ _ _ := by rw [sub_put, sub_put, h.other, h.put]

lemma Orth.sub_right (h : x.Orth y) (z : Port B C) : x.Orth (y.sub z) :=
  (h.symm.sub_left z).symm

lemma Free.inside {z : Port A C} {f : A → D} (hf : z.Free f) (x : Port S A) :
    (x.sub z).Free (fun s => f (x.get s)) := by
  intro s a; dsimp only; rw [sub_put, get_put]; exact hf ..

lemma Orth.inside {z : Port A C} {w : Port A D} (h : z.Orth w) (x : Port S A) :
    (x.sub z).Orth (x.sub w) where
  free := h.free.inside x
  other := h.other.inside x
  put _ _ _ := by simp only [sub_put, get_put, put_put, h.put]

variable (x y)

def pair (h : x.Orth y) : Port S (A × B) where
  get s := (x.get s, y.get s)
  put s a := x.put (y.put s a.2) a.1
  get_put _ _ := by rw [get_put, h.free, get_put]
  put_get _ := by simp
  put_put _ _ _ := by rw [h.put, put_put, put_put]

lemma pair_get (h : x.Orth y) (s : S) :
    (x.pair y h).get s = (x.get s, y.get s) := rfl

lemma pair_put (h : x.Orth y) (s : S) (a : A × B) :
    (x.pair y h).put s a = x.put (y.put s a.2) a.1 := rfl

lemma pair_sub_fst (h : x.Orth y) : (x.pair y h).sub fst = x := by
  refine ext (fun _ => rfl) (fun _ _ => ?_)
  simp [sub_put, pair_put, pair_get, fst]

lemma pair_sub_snd (h : x.Orth y) : (x.pair y h).sub snd = y := by
  refine ext (fun _ => rfl) (fun _ _ => ?_)
  simp [sub_put, pair_put, pair_get, snd, ← h.put]

variable {x y}

lemma Free.pair {f : S → C} (hx : x.Free f) (hy : y.Free f) (h : x.Orth y) :
    (x.pair y h).Free f := by
  intro s a; rw [pair_put, hx, hy]

lemma Orth.pair {z : Port S C} (hx : z.Orth x) (hy : z.Orth y) (h : x.Orth y) :
    z.Orth (x.pair y h) where
  free := hx.free.map₂ hy.free Prod.mk
  other := hx.other.pair hy.other h
  put _ _ _ := by rw [pair_put, pair_put, hy.put, hx.put]

def coord {ι : Type*} [DecidableEq ι] (T : ι → Type*) (i : ι) :
    Port ((k : ι) → T k) (T i) where
  get s := s i
  put s a := Function.update s i a
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := Function.update_idem ..

lemma coord_orth {ι : Type*} [DecidableEq ι] (T : ι → Type*) {i j : ι} (h : i ≠ j) :
    (coord T i).Orth (coord T j) where
  free := by simp [coord, Free, h.symm]
  other := by simp [coord, Free, h]
  put _ _ _ := Function.update_comm h ..

lemma card_dvd (x : Port S A) : Nat.card A ∣ Nat.card S := by
  cases isEmpty_or_nonempty S with
  | inl h => rw [Nat.card_eq_zero.mpr (.inl h)]; exact dvd_zero _
  | inr h =>
    rw [Nat.card_congr (x.split (x.get (Classical.choice h))), Nat.card_prod]
    exact dvd_mul_right ..

lemma exists_port [Finite S] [Finite A] (h : Nat.card A ∣ Nat.card S) :
    Nonempty (Port S A) := by
  obtain ⟨n, hn⟩ := h
  let := Fintype.ofFinite S
  let := Fintype.ofFinite A
  let e : S ≃ A × Fin n := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hn)
  exact ⟨(full e).sub fst⟩

end Port
end OAI.NumberTheory.RankCircuits.Pas
