module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rattle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-!
# Sparking a Rattle

Input compatibility of marks for adjacent exchanges.
Exchange polynomials have independent positive order in each slot; both marks
vanish to at least that order and their difference has exactly that order.
Unary marks can be monomials (meeting here the common-order hypothesis for the pair).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} (r : S.Rattle) (A : Ordnance S)

/-- Nominal contact order in each active slot. Values on inactive slots are ignored. -/
structure Spark (r : S.Rattle) (A : Ordnance S) where
  order : R.I → ℕ

/-- Adjacent exchanges only needed at pairs of marks separating cleanly at depth > 0.
The unary exchange can use both polynomials monomials c t^e.
 -/
structure Spark.Valid {r : S.Rattle} {A : Ordnance S} (o : r.Spark A) : Prop where
  pos (i a) : (r.tip i).info = some a → 0 < o.order i
  dvd_left (i a) (h : (r.tip i).info = some a) :
    Polynomial.X ^ o.order i ∣ A.T.q (r.left h)
  dvd_right (i a) (h : (r.tip i).info = some a) :
    Polynomial.X ^ o.order i ∣ A.T.q (r.right h)
  ne (i a) (h : (r.tip i).info = some a) :
    (A.T.q (r.left h)).coeff (o.order i) ≠ (A.T.q (r.right h)).coeff (o.order i)
  lt_left (i a) (h : (r.tip i).info = some a) (n : ℕ+) :
    A.N (r.left h) = some n → o.order i < n.val
  lt_right (i a) (h : (r.tip i).info = some a) (n : ℕ+) :
    A.N (r.right h) = some n → o.order i < n.val

/-- Same colors of marks on both sides. -/
structure Match (B : Ordnance r.dst) : Prop where
  q (j) : B.T.q (r.perm j) = A.T.q j
  n (j) : B.N (r.perm j) = A.N j
  depth : A.depth = B.depth

/-- Exact marks needed on the exchanged pair(s) to transport Cell readings. -/
def Exact (N : Precision S) : Prop :=
  ∀ i a (h : (r.tip i).info = some a), N (r.left h) = none ∧ N (r.right h) = none

/-- Index running over active slots only. -/
structure Hot where
  i : R.I
  a : TipData R.n R.E
  h : (r.tip i).info = some a

/-- Reallocate the ordnance (e.g., to choose dummy new side when only needing the
exchange map between raw atlases, not accounting for actual scenes). -/
def castOrd : Ordnance r.dst where
  D := A.D
  T := ⟨A.T.q ∘ r.perm.symm, fun _ => A.T.vanishes _⟩
  N := A.N ∘ r.perm.symm
  floor := A.floor
  depth := A.depth
  positive := A.positive

lemma match_castOrd : r.Match A (r.castOrd A) where
  q j := congrArg A.T.q (r.perm.symm_apply_apply j)
  n j := congrArg A.N (r.perm.symm_apply_apply j)
  depth := rfl

variable {r A} {B : Ordnance r.dst}

lemma Match.symm (m : r.Match A B) : r.symm.Match B A where
  q j := by rw [← m.q, r.symm_perm, Equiv.apply_symm_apply]
  n j := by rw [← m.n, r.symm_perm, Equiv.apply_symm_apply]
  depth := m.depth.symm

lemma tip_symm_onto {i a} (h : (r.symm.tip i).info = some a) :
    ∃ b, (r.tip i).info = some b ∧ b.symm = a :=
  Option.map_eq_some_iff.mp h

lemma Exact.rev (e : r.Exact A.N) (m : r.Match A B) : r.symm.Exact B.N := by
  intro i a h
  obtain ⟨b,h',rfl⟩ := tip_symm_onto h
  rw [← r.perm_left h', ← r.perm_right h', m.n,m.n]
  exact (e _ _ h').symm

def Spark.rev (o : r.Spark A) (B : Ordnance r.dst) : r.symm.Spark B :=
  ⟨o.order⟩

lemma Spark.rev_order (o : r.Spark A) (B : Ordnance r.dst) :
    (o.rev B).order = o.order := rfl

lemma Spark.Valid.rev {o : r.Spark A} (v : o.Valid) (m : r.Match A B) :
    (o.rev B).Valid := by
  constructor
  all_goals
    intro i a h
    obtain ⟨b,h',rfl⟩ := tip_symm_onto h
    simp only [← r.perm_left h', ← r.perm_right h', Spark.rev_order, m.q, m.n]
  · exact v.pos _ _ h'
  · exact v.dvd_right _ _ h'
  · exact v.dvd_left _ _ h'
  · exact Ne.symm (v.ne _ _ h')
  · exact v.lt_right _ _ h'
  · exact v.lt_left _ _ h'

namespace Hot

@[ext] lemma ext {x y : r.Hot} (h : x.i = y.i) : x = y := by
  cases x
  cases y
  cases h
  rename_i i a ha b hb
  cases Option.some.inj (ha.symm.trans hb)
  rfl

instance : Fintype r.Hot := by
  have : Finite r.Hot := Finite.of_injective i (fun _ _ => ext)
  exact Fintype.ofFinite _

def rev (x : r.Hot) : r.symm.Hot :=
  ⟨_,_,(r.tip _).symm_some x.h⟩

lemma subsingleton {i a} (h : r.Solo i a) : Subsingleton r.Hot := by
  have e (x : r.Hot) : x.i = i := by
    by_contra ne
    have := h.2 x.i ne
    rw [x.h] at this
    contradiction
  exact ⟨fun x y => ext ((e x).trans (e y).symm)⟩

lemma solo (x : r.Hot) [Subsingleton r.Hot] : r.Solo x.i x.a := by
  refine ⟨x.h, fun j hj => ?_⟩
  cases hj' : (r.tip j).info with
  | none => rfl
  | some b =>
    have e := Subsingleton.elim (⟨j,b,hj'⟩ : r.Hot) x
    exact (hj (congrArg i e)).elim

end Hot

lemma Match.eval {C : Type} [CommSemiring C] [Algebra R.k C]
    (m : r.Match A B) (t : C) (j) :
    B.T.eval t (r.perm j) = A.T.eval t j := by
  unfold Trait.eval
  rw [m.q]

lemma Match.offset {C : Type} [CommRing C] [Algebra R.k C]
    (m : r.Match A B) (t : C) (e) (j) :
    B.T.offset B.N t (e ∘ r.perm.symm) (r.perm j) = A.T.offset A.N t e j := by
  rw [Trait.offset, Trait.offset, m.eval, m.n, Function.comp_apply, Equiv.symm_apply_apply]

lemma Match.nudge {C : R.Alg} (m : r.Match A B) (b : ℕ) (t : R.Coord C)
    (e : S.inputs C) (j) :
    B.T.nudge B.N b t (e ∘ r.perm.symm) (r.perm j) = A.T.nudge A.N b t e j := by
  change B.T.eval t (r.perm j) + R.relaxed b t (B.N (r.perm j)) * e _ =
    A.T.eval t j + R.relaxed b t (A.N j) * e j
  rw [m.eval, m.n, Equiv.symm_apply_apply]

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
