module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lease
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Quay

/-!
# Indexing ages for raw plate constructions

An eon consists of a marker age, frame depth, and raw level. The dimensions
are not interchangeable. We take ages sufficiently high in sequence.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open Filter

@[ext] structure Eon where
  t : ℕ
  m : ℕ
  l : ℕ
  [t_ne : NeZero t]
  [m_ne : NeZero m]
  [l_ne : NeZero l]

-- NeZero via positivity
instance (q : Eon) : NeZero q.t := q.t_ne
instance (q : Eon) : NeZero q.m := q.m_ne
instance (q : Eon) : NeZero q.l := q.l_ne

namespace Eon

/-- Componentwise. -/
structure Raised (q r : Eon) : Prop where
  t : q.t ≤ r.t
  m : q.m ≤ r.m
  l : q.l ≤ r.l

instance : PartialOrder Eon where
  le := Raised
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ a b := ⟨a.t.trans b.t, a.m.trans b.m, a.l.trans b.l⟩
  le_antisymm _ _ a b := Eon.ext (a.t.antisymm b.t) (a.m.antisymm b.m) (a.l.antisymm b.l)

/-- Sufficiently high in sequence. -/
def high : Filter Eon :=
  ((atTop : Filter ℕ).curry (atTop.curry atTop)).map fun (i,j,k) => ⟨i+1,j+1,k+1⟩


lemma high_iff {P : Eon → Prop} : (∀ᶠ q in high, P q) ↔
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ᶠ k in atTop, P ⟨i+1,j+1,k+1⟩ := Iff.rfl

instance : high.NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have p : ∀ᶠ _ in high, False := by simp [h]
  obtain ⟨_,p⟩ := (high_iff.mp p).exists
  exact p.exists.choose_spec.exists.choose_spec

variable {R : Roster}

structure Valid (q : Eon) (S : Shape R) (a : ℕ) : Prop where
  fits : S.Fits q.m q.l
  safe : S.PortRange a q.t q.m

lemma high_valid (S : Shape R) (a : ℕ) : ∀ᶠ q in high, q.Valid S a := by
  rw [high_iff]
  filter_upwards [eventually_ge_atTop (S.portStart a)] with i hi
  filter_upwards [eventually_ge_atTop (MarkRange.level a (i+1))] with j hj
  filter_upwards [eventually_ge_atTop (j+1+S.buffer)] with k hk
  refine ⟨⟨by simp, ?_⟩, S.portRange_of_le (hi.trans (Nat.le_succ _)) ?_⟩
  · change S.throttle ↑(j+1) ≤ ↑(k+1)
    unfold Shape.throttle
    exact_mod_cast hk.trans (Nat.le_succ _)
  · exact_mod_cast hj.trans (Nat.le_succ _)

variable {q r : Eon}
lemma t_le (h : q ≤ r) : (q.t : ℕ∞) ≤ r.t := by exact_mod_cast h.1
lemma m_le (h : q ≤ r) : (q.m : ℕ∞) ≤ r.m := by exact_mod_cast h.2
lemma l_le (h : q ≤ r) : (q.l : ℕ∞) ≤ r.l := by exact_mod_cast h.3
lemma Valid.smaller {S : Shape R} {a b : ℕ} (h : q.Valid S a) (l : b ≤ a) : q.Valid S b :=
  ⟨h.fits, h.safe.smaller l⟩

lemma high_large (n : ℕ) : ∀ᶠ q in high, n ≤ q.t ∧ n ≤ q.m ∧ n ≤ q.l := by
  rw [high_iff]
  filter_upwards [eventually_ge_atTop n] with i hi
  filter_upwards [eventually_ge_atTop n] with j hj
  filter_upwards [eventually_ge_atTop n] with k hk
  exact ⟨hi.trans (Nat.le_succ _),hj.trans (Nat.le_succ _),hk.trans (Nat.le_succ _)⟩

lemma high_ge (q : Eon) : ∀ᶠ r in high, q ≤ r := by
  filter_upwards [high_large q.t, high_large q.m, high_large q.l] with _ h k g
  exact ⟨h.1,k.2.1,g.2.2⟩

lemma high_atTop : high ≤ atTop := le_iInf fun q => le_principal_iff.mpr (high_ge q)

instance : IsDirectedOrder Eon where
  directed q r := ((high_ge q).and (high_ge r)).exists

instance : Inhabited Eon := ⟨⟨1,1,1⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon
