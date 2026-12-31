module

public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Abel

/-!
# Enumerated transversals

Some group bookkeeping for successive grid residues in compression.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

variable {A A' : Type} [AddCommGroup A] [AddCommGroup A']
  {H K L : AddSubgroup A}

abbrev cl (H : AddSubgroup A) : A →+ A ⧸ H := QuotientAddGroup.mk' H

def Cong (H : AddSubgroup A) (a b : A) : Prop := cl H a = cl H b

namespace Cong

variable {a b c d : A}

lemma iff : Cong H a b ↔ a-b ∈ H := QuotientAddGroup.eq_iff_sub_mem

lemma of_mem (h : a-b ∈ H) : Cong H a b := iff.mpr h
lemma mem (h : Cong H a b) : a-b ∈ H := iff.mp h

@[refl,simp] lemma refl (a : A) : Cong H a a := rfl
@[symm] lemma symm (h : Cong H a b) : Cong H b a := Eq.symm h
lemma trans (h : Cong H a b) (h' : Cong H b c) : Cong H a c := Eq.trans h h'

instance : Trans (Cong H) (Cong H) (Cong H) := ⟨trans⟩

lemma eq (h : Cong H a b) : cl H a = cl H b := h

@[simp] lemma zero_iff : Cong H a 0 ↔ a ∈ H := by rw [iff, sub_zero]

lemma cl_zero (ha : a ∈ H) : cl H a = 0 := (zero_iff.mpr ha).eq.trans (map_zero _)

lemma mono (h : Cong H a b) (he : H ≤ K) : Cong K a b := of_mem (he h.mem)

lemma add (h : Cong H a b) (h' : Cong H c d) : Cong H (a+c) (b+d) := by
  rw [Cong, map_add, map_add, h.eq, h'.eq]

lemma neg (h : Cong H a b) : Cong H (-a) (-b) := by
  rw [Cong, map_neg, map_neg, h.eq]

lemma sub (h : Cong H a b) (h' : Cong H c d) : Cong H (a-c) (b-d) := by
  rw [Cong, map_sub, map_sub, h.eq, h'.eq]

lemma map (h : Cong H a b) {H' : AddSubgroup A'}
    (f : A →+ A') (hf : ∀ x ∈ H, f x ∈ H') :
    Cong H' (f a) (f b) := of_mem (map_sub f a b ▸ hf _ h.mem)

end Cong

variable {X Y : Type}

/-- A list of representatives for K/H. -/
structure Transversal (H K : AddSubgroup A) (r : X → A) : Prop where
  le : H ≤ K
  mem : ∀ x, r x ∈ K
  inj : ∀ {x y}, Cong H (r x) (r y) → x = y
  cover : ∀ a ∈ K, ∃ x, Cong H (r x) a

namespace Transversal

variable {r : X → A} {s : Y → A}

lemma prod (h : Transversal H K r) (h' : Transversal K L s) :
    Transversal H L (fun xy : X × Y => r xy.1 + s xy.2) where
  le := h.le.trans h'.le
  mem _ := L.add_mem (h'.le (h.mem _)) (h'.mem _)
  inj := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have he' := (he.mono h.le).eq
    rw [map_add, map_add, Cong.cl_zero (h.mem _), Cong.cl_zero (h.mem _), zero_add, zero_add] at he'

    obtain rfl := h'.inj he'
    rw [Cong, map_add, map_add, add_left_inj] at he
    obtain rfl := h.inj he
    rfl
  cover a ha := by
    obtain ⟨y,hy⟩ := h'.cover a ha
    obtain ⟨x,hx⟩ := h.cover (a-s y) hy.symm.mem
    exact ⟨(x,y), by simpa using hx.add (.refl (s y))⟩

lemma comp (h : Transversal H K r) (e : Y ≃ X) :
    Transversal H K (r ∘ e) where
  le := h.le
  mem _ := h.mem _
  inj he := e.injective (h.inj he)
  cover a ha := e.surjective.exists.mp (h.cover a ha)

lemma neg (h : Transversal H K r) :
    Transversal H K (fun x => -r x) where
  le := h.le
  mem x := K.neg_mem (h.mem x)
  inj he := h.inj (by simpa using he.neg)
  cover a ha := by
    obtain ⟨x,hx⟩ := h.cover _ (K.neg_mem ha)
    exact ⟨x, by simpa using hx.neg⟩

lemma add (h : Transversal H K r) {a} (ha : a ∈ K) :
    Transversal H K (fun x => r x + a) where
  le := h.le
  mem x := K.add_mem (h.mem x) ha
  inj he := h.inj (by simpa using he.sub (.refl a))
  cover b hb := by
    obtain ⟨x,hx⟩ := h.cover _ (K.sub_mem hb ha)
    exact ⟨x, by simpa using hx.add (.refl a)⟩

lemma congr (h : Transversal H K r) {r' : X → A} (hr : ∀ x, Cong H (r' x) (r x)) :
    Transversal H K r' where
  le := h.le
  mem x := by simpa using K.add_mem (h.le (hr x).mem) (h.mem x)
  inj he := h.inj (((hr _).symm.trans he).trans (hr _))
  cover a ha := (h.cover a ha).imp fun _ => (hr _).trans

lemma map (h : Transversal H K r) {H' K' : AddSubgroup A'}
    (f : A →+ A') (hle : H' ≤ K')
    (mem : ∀ a ∈ K, f a ∈ K') (pre : ∀ a ∈ K, f a ∈ H' ↔ a ∈ H)
    (cover : ∀ b ∈ K', ∃ a ∈ K, Cong H' (f a) b) :
    Transversal H' K' (fun x => f (r x)) where
  le := hle
  mem x := mem _ (h.mem x)
  inj he := h.inj (.of_mem ((pre _ (K.sub_mem (h.mem _) (h.mem _))).mp (by
    rw [map_sub]; exact he.mem)))
  cover b hb := by
    obtain ⟨a,ha,he⟩ := cover b hb
    obtain ⟨x,hx⟩ := h.cover a ha
    exact ⟨x, (hx.map f fun _ ha => (pre _ (h.le ha)).mpr ha).trans he⟩

/-- Locate an element (only intended on K). -/
def locate (h : Transversal H K r) (a : A) : X :=
  have := (h.cover _ K.zero_mem).nonempty
  Classical.epsilon (fun x => Cong H (r x) a)

lemma spec (h : Transversal H K r) {a} (ha : a ∈ K) :
    Cong H (r (h.locate a)) a :=
  Classical.epsilon_spec (h.cover a ha)

def equiv (h : Transversal H K r) (h' : Transversal H K s) : X ≃ Y where
  toFun x := h'.locate (r x)
  invFun y := h.locate (s y)
  left_inv x := h.inj ((h.spec (h'.mem _)).trans (h'.spec (h.mem x)))
  right_inv y := h'.inj ((h'.spec (h.mem _)).trans (h.spec (h'.mem y)))

lemma equiv_spec (h : Transversal H K r) (h' : Transversal H K s) (x) :
    Cong H (s (h.equiv h' x)) (r x) :=
  h'.spec (h.mem x)

end Transversal

/-- K/H. -/
abbrev Classes (H K : AddSubgroup A) := K ⧸ H.addSubgroupOf K

def Classes.rep (x : Classes H K) : A := x.out.val

namespace Classes

lemma coe_eq {a b : K} : ((a : Classes H K) = b) ↔ Cong H a.val b.val :=
  QuotientAddGroup.eq_iff_sub_mem.trans (Cong.iff (H := H) (a := a.val) (b := b.val)).symm

lemma transversal (hle : H ≤ K) :
    Transversal H K (rep : Classes H K → A) where
  le := hle
  mem x := x.out.property
  inj {x y} he := by
    simpa using coe_eq.mpr he
  cover a ha := ⟨(⟨a,ha⟩ : K), coe_eq.mp (QuotientAddGroup.out_eq' _)⟩

lemma rep_add (x y : Classes H K) : Cong H (rep (x+y)) (rep x + rep y) :=
  coe_eq.mp (show (((x+y).out : Classes H K) = ((x.out + y.out : K) : Classes H K)) by simp)

end Classes

lemma Transversal.card {r : X → A} (h : Transversal H K r) :
    Nat.card X = H.relIndex K :=
  Nat.card_congr (h.equiv (Classes.transversal h.le))

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
