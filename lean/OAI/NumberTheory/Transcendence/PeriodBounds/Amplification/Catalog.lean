module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Amplification
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.RestrictedStates

/-!
# Fresh auxiliaries from a catalog

* In a gallery, fix a generating set for an auxiliary mask.
  Allow multiple slots of each of those generating types (with
  prescribed padding). Using only such slots for amplification,
  one can work either with the raw stage wires or the admitted ones.
  With infinitely many slots/type, we identify **the same completion**,
  via the canonical inclusion.
* Fixed states in this completion (finite permutations of like
  auxiliaries) are **exactly the admitted ones**, transparently
  compatible with placement and tensoring.
* Includes the test of moving all slots into fresh copies
  (applies also to other stocks).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT

variable {R D : Type 1} [GateSystem R] {A B : R}
  {I J K : D → Type 1}

inductive Generates (r : D → R) : R → Prop
| one (d) : Generates r (r d)
| unit : Generates r unitR
| pair {X Y} : Generates r X → Generates r Y → Generates r (X ◇ Y)

def generated (r : D → R) : Mask R :=
  ⟨Generates r, .unit, .pair⟩

lemma generated_le {r : D → R} {S : Mask R} (h : ∀ d, S.ok (r d)) :
    generated r ≤ S := by
  intro A hA
  change Generates r A at hA
  induction hA with
  | one d => exact h d
  | unit => exact S.unit
  | pair _ _ a b => exact S.pair a b

/-- Slot types generating the specified mask by pairing and unit. -/
structure Catalog (S : Mask R) where
  D : Type 1
  reg : D → R
  ok (d) : S.ok (reg d)
  spans : S ≤ generated reg

namespace Catalog

def free (r : D → R) : Catalog (generated r) :=
  ⟨D, r, fun _ => Generates.one _, le_rfl⟩

def full (S : Mask R) : Catalog S :=
  ⟨{x // S.ok x}, Subtype.val, Subtype.property, fun _ h =>
    Generates.one (r := fun x : {x // S.ok x} => x.val) ⟨_,h⟩⟩

end Catalog

namespace Layout

variable {r : D → R}

lemma generates (t : Layout r I A) : Generates r A := by
  induction t with
  | nil => exact .unit
  | one => exact .one _
  | pair _ _ a b => exact .pair a b

/-- Layouts supported on a given subsupply. -/
def Inside (t : Layout r I A) (T : Set (Sigma I)) : Prop :=
  t.bag.Nodup ∧ ∀ i ∈ t.bag, i ∈ T

end Layout

def Many (T : Set (Sigma I)) : Prop :=
  ∀ d, (Sigma.mk d ⁻¹' T).Infinite

variable {T : Set (Sigma I)}

lemma Many.univ [∀ d, Infinite (I d)] : Many (Set.univ : Set (Sigma I)) :=
  fun _ => Set.infinite_univ

lemma Many.minus (h : Many T) (s : Multiset (Sigma I)) : Many (T \ {x | x ∈ s}) :=
  fun d => (h d).sdiff (s.finite_toSet.preimage sigma_mk_injective.injOn)

lemma Many.compl [∀ d, Uncountable (I d)] (h : T.Countable) : Many Tᶜ := fun d => by
  intro hf
  have hs : (Sigma.mk d ⁻¹' T).Countable := h.preimage sigma_mk_injective
  have both := hs.union hf.countable
  rw [Set.preimage_compl, Set.union_compl_self] at both
  exact Set.not_countable_univ both

namespace Layout

variable {r : D → R}

lemma Inside.nil : (nil (r := r)).Inside T := by simp [Inside]

lemma one_inside (h : Many T) (d : D) : ∃ i : I d, (one (r := r) i).Inside T := by
  obtain ⟨i,hi⟩ := (h d).nonempty
  exact ⟨i,by simpa [Inside] using hi⟩

lemma Inside.pair {a : Layout r I A} {b : Layout r I B} (ha : a.Inside T)
    (hb : b.Inside (T \ {x | x ∈ a.bag})) :
    (a.pair b).Inside T := by
  refine ⟨Multiset.nodup_add.mpr
    ⟨ha.1,hb.1,Multiset.disjoint_left.mpr (fun {i} ma mb => (hb.2 i mb).2 ma)⟩, ?_⟩
  simpa only [bag, Multiset.mem_add] using fun i h =>
    Or.elim h (ha.2 i) (fun m => (hb.2 i m).1)

lemma exists_inside (g : Generates r A) (h : Many T) :
    ∃ t : Layout r I A, t.Inside T := by
  induction g generalizing T with
  | one d => obtain ⟨i,hi⟩ := one_inside (r := r) h d; exact ⟨_,hi⟩
  | unit => exact ⟨nil,.nil⟩
  | pair _ _ a b =>
    obtain ⟨t,ht⟩ := a h
    obtain ⟨u,hu⟩ := b (h.minus t.bag)
    exact ⟨_,ht.pair hu⟩

end Layout

namespace Stock

variable [Coherent R] {X : R → Type*} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X]
  (S : Stock X D)

lemma dist_put_apart {s t : Tray S.reg I} (h : s.Apart t)
    (x : X (A ◇ s.reg)) (y : X (A ◇ t.reg)) :
    dist (S.put s x) (S.put t y) =
      dist (x ⊠ t.box.patch S.pad) (run wakeG (y ⊠ s.box.patch S.pad)) := by
  rw [← S.put_pad (Tray.left_le_pair h), ← S.put_pad (Tray.right_le_pair h),
    (S.put_iso _).dist_eq, Tray.pad_pair, Tray.pad_pair_right,
    ← dist_run (invG assocG), run_inv]
  simp only [wakeG, run_seq]

lemma dist_move_put {f g : Rename I J} (h : Separate f g) (s t : Tray S.reg I)
    (x : X (A ◇ s.reg)) (y : X (A ◇ t.reg)) :
    dist (S.move f (S.put s x)) (S.move g (S.put t y)) =
      dist (x ⊠ t.box.patch S.pad) (run wakeG (y ⊠ s.box.patch S.pad)) := by
  rw [S.move_put,S.move_put,S.dist_put_apart (h.apart _ _)]
  change dist (x ⊠ (t.box.map g).patch S.pad) (run wakeG (y ⊠ (s.box.map f).patch S.pad)) = _
  rw [Layout.patch_map, Layout.patch_map]

lemma dist_move_eq {f g : Rename I J} {f' g' : Rename I K}
    (h : Separate f g) (h' : Separate f' g') (x y : S.Stack I A) :
    dist (S.move f x) (S.move g y) = dist (S.move f' x) (S.move g' y) := by
  refine (S.port I A).induction₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
  intro t u v
  rw [S.dist_move_put h, S.dist_move_put h']

lemma fixed_of_fresh {f g : Rename I J} (h : Separate f g) (x : S.Stack I A)
    (fresh : S.move f x = S.move g x) : S.Fixed x := by
  intro r _
  apply (S.move_iso f).injective
  have h' : Separate (r.trans f) g := fun _ _ _ => h _ _ _
  rw [S.move_move, fresh, ← dist_eq_zero, S.dist_move_eq h' h, fresh, dist_self]

section Smaller

/-! A smaller family of stages can already fill out this stack. -/

variable {Y : R → Type*} [∀ A, MetricSpace (Y A)] [Wires Y] [IsometricGates Y]

/-- A subrig has `Access` when it can approximate any stage state
after going to a later stage. It's convenient to ask about padding the
whole register by an extra tray. -/
def Access (f : ∀ {A}, Y A → X A) (I : D → Type 1) : Prop :=
  ∀ (t : Tray S.reg I) {B} (x : X B), ∀ ε > 0,
    ∃ u : Tray S.reg I, t.Apart u ∧ ∃ y : Y (B ◇ u.reg),
      dist (x ⊠ u.box.patch S.pad) (f y) < ε

def narrow
    (pad : ∀ d, Y (S.reg d)) (f : ∀ {A}, Y A → X A)
    (iso : ∀ A, Isometry (@f A))
    (pack : ∀ {A B} (x : Y A) (y : Y B), f (x ⊠ y) = f x ⊠ f y)
    (gate : ∀ {A B} (g : A ⇝ B) (x : Y A), f (run g x) = run g (f x))
    (unit : f vac = vac)
    (background : ∀ d, f (pad d) = S.pad d)
    (access : S.Access f I) (A : R) :
    ((Stock.mk S.reg pad).flight I A).Port (S.Stack I A) where
  land t x := S.put t (f x)
  iso _ := (S.put_iso _).comp (iso _)
  compat := by
    have patch {B} (m : Layout S.reg I B) : f (m.patch pad) = m.patch S.pad := by
      induction m with
      | nil => exact unit
      | one => exact background _
      | pair _ _ a b => rw [Layout.patch, pack, a,b, Layout.patch]
    intro t u h x
    change S.put u (f (Tray.pad pad h x)) = S.put t (f x)
    obtain ⟨r⟩ := Tray.ramp_exists h
    rw [← S.put_pad h, r.pad_eq, r.pad_eq, gate, pack, patch]
  dense := by
    intro x
    refine S.induction isClosed_closure ?_ x
    intro t y
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨u,a,z,d⟩ := access t y ε he
    refine ⟨_, ⟨t.pair u a,run assocG z,rfl⟩,?_⟩
    rw [← S.put_pad (Tray.left_le_pair a), (S.put_iso _).dist_eq,
      gate, Tray.pad_pair, dist_run]
    exact d

end Smaller
end Stock

namespace Catalog
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

variable {X : R → Type 1} [Wires X] {S : Mask R} (C : Catalog S)

abbrev raw (P : StillBase X) : Stock X C.D :=
  ⟨C.reg, fun _ => P.o _⟩

variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  (G : Gallery X) (P : StillBase X)

abbrev admitted : Stock (G.Slot S P) C.D :=
  ⟨C.reg, fun _ => G.put S P (P.o _)⟩

variable (vacuum : P.o unitR = vac)
  (L : C.D → Type 1)

include vacuum in
lemma patch_eq (m : Layout C.reg L B) :
    m.patch (C.admitted G P).pad = G.put S P (P.o B) := by
  induction m with
  | nil => rw [vacuum, Layout.patch, G.put_vac]
  | one => rfl
  | pair _ _ a b => rw [Layout.patch, P.pair, G.put_pack, a,b]

variable [Coherent R] [∀ A, Space (X A)]

include vacuum in
lemma splits : (C.admitted G P).Splits L A := by
  intro t x
  dsimp only
  rw [C.patch_eq G P vacuum]
  exact G.slot_split S P (generated_le C.ok t.box.generates) x

variable [∀ d, Infinite (L d)]

omit [Coherent R] [∀ A, Space (X A)] in
include vacuum in
lemma access : (C.admitted G P).Access (G.put S P) L := by
  intro t B x ε he
  obtain ⟨B',ok,y,d⟩ := x.2 he
  obtain ⟨m,nd,h⟩ := Layout.exists_inside (C.spans ok) (Many.univ.minus t.slots)
  refine ⟨⟨B',m,nd⟩, Multiset.disjoint_left.mpr
    (fun mt mm => (h _ mm).2 mt), y, ?_⟩
  rw [C.patch_eq G P vacuum]
  exact d

variable [IsometricGates X]

/-- Same metric completion even using only raw inputs. -/
def door (vacuum : P.o unitR = vac) (A : R) :
    ((C.raw P).flight L A).Port ((C.admitted G P).Stack L A) :=
  (C.admitted G P).narrow _ (G.put S P)
    (fun _ => G.isometry_put S P) (fun x y => G.put_pack S P x y)
    (fun g x => G.put_run S P g x) (G.put_vac ..) (fun _ => rfl)
    (C.access G P vacuum L) A

omit [IsometricGates X] in
include vacuum in
lemma fixed (x : (C.admitted G P).Stack L A) :
    (C.admitted G P).Fixed x ↔ ∃ y, (C.admitted G P).base L y = x :=
  Stock.fixed_iff _ (C.splits G P vacuum L) x

end Catalog
end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
