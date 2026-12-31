module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Lay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Bill

/-!
# Strict transportation of level cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith
open Filter hiding map_sup
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

namespace Stack.Filtered

variable {S : Arith} [S.Coherent] {X Y : S.Bundle} {a : ℕ}
  {s : Stack X a} {t : Stack Y a} {f}
  (k : Fin (a+1) → ℝ)

/-- Histogram deficit pays for non-strictness. -/
theorem bill_gap (h : s.Filtered t f) {x y} (he : (X.map Y f).push x = y) :
    gap (t.dry y) ((s.Y.map t.Y (s.map t f)).push (s.dry x)) ≤
      bill t.c k y - bill s.c k x + bill s.c k (x ⊓ (X.map Y f).ker) := by
  refine (h.deficit he.le).trans ?_
  unfold bill
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : rk y + rk (x ⊓ (X.map Y f).ker) = rk x :=
    he ▸ (len _).sb_push_add (X.map Y f) x
  rw [← e, mul_add]
  exact le_of_eq (by abel)

theorem paid (h : s.Filtered t f) {x y z}
    (he : (X.map Y f).push x = y) (hz : x ⊓ (X.map Y f).ker = z) :
    bill s.c k x ≤ bill t.c k y + bill s.c k z := by
  subst z
  linarith only [(gap_nonneg ..).trans (h.bill_gap k he)]

end Stack.Filtered

variable [∀ i, (A i).R.Coherent]

abbrev Rail.Cuts (R : Rail A n) := ∀ i, (R.X i).Cut

/-- Fractions attached to chain edges. -/
abbrev Rhythm (n : I → ℕ) := ∀ i, Fin (n i + 1) → ℝ

namespace Rail

def bill (R : Rail A n) (k : Rhythm n) (x : R.Cuts) (i : I) : ℝ :=
  Gr.bill (R.s i).c (k i) (x i)

def Level (R : Rail A n) (U : UFrame I) (k : Rhythm n) (x : R.Cuts) : Prop :=
  Tendsto (R.bill k x) U.f (𝓝 0)

variable {R : Rail A n} {k : Rhythm n}

theorem Level.congr {x y} (h : R.Level U k x) (e : ∀ᶠ i in U.f, x i = y i) :
    R.Level U k y :=
  Tendsto.congr' (e.mono fun i => congrArg (Gr.bill (R.s i).c (k i))) h

theorem level_bot : R.Level U k (fun _ => ⊥) :=
  tendsto_const_nhds.congr (fun _ => (bill_bot ..).symm)

end Rail

namespace Rack

variable {R T : Rail A n} {w : ℝ}
  (m : Rack r R) (l : Rack r T) {k : Rhythm n}

theorem dry_le (h : R.Ready U w) {x y} (he : ∀ᶠ i in U.f, x i ≤ y i) :
    m.dry x ≤ m.dry y := by
  rw [m.dry_eq h.active, m.dry_eq h.active]
  exact (m.lim h.active).mono ((h.stack.and he).mono fun _ hi => hi.1.stages_dry.mono hi.2)

theorem dry_sup (h : R.Ready U w) {x y}
    (hx : R.Level U k x) (hy : R.Level U k y)
    (hj : R.Level U k (x ⊔ y)) (hi : R.Level U k (x ⊓ y)) :
    m.dry (x ⊔ y) = m.dry x ⊔ m.dry y := by

  apply le_antisymm _ (sup_le (m.dry_le h (.of_forall fun _ => le_sup_left))
    (m.dry_le h (.of_forall fun _ => le_sup_right)))
  rw [m.dry_eq h.active, m.dry_eq h.active, m.dry_eq h.active, ← map_sup]
  rw [← gap_eq_zero]
  have hz : (0 : ℝ) = 0 + 0 - 0 - 0 := by simp
  refine le_antisymm ?_ (gap_nonneg ..)
  rw [hz]
  apply le_of_tendsto_of_tendsto ((m.lim h.active).tendsto_gap ..)
    (((Tendsto.add hj hi).sub hx).sub hy)
  filter_upwards [h.stack] with i hs
  rw [Pi.one_apply, one_mul]
  exact hs.stages_dry.bill (k i) (x i) (y i)

theorem dry_strict {f} (h : R.Admits U T f) {x y}
    (hx : R.Level U k x) (hy : T.Level U k y)
    (hi : R.Level U k (fun i => x i ⊓ ((R.X i).map (T.X i) (f i)).ker))
    (he : ∀ᶠ i in U.f, Panel.direct f x i = y i) :
    m.push l f (m.dry x) = l.dry y := by
  rw [m.push_eq l h.left h.right, m.dry_eq h.left, l.dry_eq h.right]
  change (m.panel h.left).push _ _ ((m.panel h.left).lim _) = _
  rw [Panel.push_lim]
  apply le_antisymm
  · apply (l.lim h.right).mono
    filter_upwards [h.often, he] with i hs hi
    unfold Rail.dry
    rw [← hi]
    exact hs.push_dry _
  rw [← gap_eq_zero]
  have hz : (0 : ℝ) = 0 - 0 + 0 := by simp
  refine le_antisymm ?_ (gap_nonneg ..)
  rw [hz]
  apply le_of_tendsto_of_tendsto ((l.lim h.right).tendsto_gap ..) ((Tendsto.sub hy hx).add hi)
  filter_upwards [h.often, he] with i hs e
  rw [Pi.one_apply, one_mul]
  exact hs.bill_gap (k i) e

variable {m l}

theorem Read.congr (h : R.Ready U w) {x y z} (hx : m.Read x z)
    (e : ∀ᶠ i in U.f, x i = y i) : m.Read y z := by
  rw [Read, ← m.dry_congr h e]
  exact hx

theorem Read.le (h : R.Ready U w) {x y z u} (hx : m.Read x z) (hy : m.Read y u)
    (e : ∀ᶠ i in U.f, x i ≤ y i) : z ≤ u := by
  rw [← hx.2, ← hy.2, hx.1.le_iff hy.1]
  exact m.dry_le h e

theorem Read.strict {f} (h : R.Admits U T f) {x y z u}
    (ex : m.Read x z) (ey : l.Read y u)
    (hx : R.Level U k x) (hy : T.Level U k y)
    (hi : R.Level U k (fun i => x i ⊓ ((R.X i).map (T.X i) (f i)).ker))
    (he : ∀ᶠ i in U.f, Panel.direct f x i = y i) :
    (m.liftG l f).push z = u := by
  rw [← ex.2, ← (m.push_visible l h _ ex.1).2, m.dry_strict l h hx hy hi he, ey.2]

theorem Read.push_le {f} {w'} (h : R.Admits U T f) (ht : T.Ready U w') {x y z u}
    (ex : m.Read x z) (ey : l.Read y u)
    (he : ∀ᶠ i in U.f, Panel.direct f x i ≤ y i) :
    (m.liftG l f).push z ≤ u := by

  obtain ⟨hp, eq⟩ := m.push_visible l h _ ex.1
  rw [← ex.2, ← eq, ← ey.2, hp.le_iff ey.1]
  exact (m.push_dry l h x).trans (l.dry_le ht he)

variable (m)

/-- The reduced join criterion: find level subcontributors whose join is
already the whole requested join and whose meet is level. -/
theorem dry_fill (h : R.Ready U w)
    {x y z x' y' : R.Cuts} (hx : R.Level U k x') (hy : R.Level U k y')
    (hz : R.Level U k z) (hi : R.Level U k (x' ⊓ y'))
    (e : ∀ᶠ i in U.f, x' i ≤ x i ∧ y' i ≤ y i ∧ x i ⊔ y i = z i ∧ x' i ⊔ y' i = z i) :
    m.dry z = m.dry x ⊔ m.dry y := by
  have eq : ∀ᶠ i in U.f, z i = (x' ⊔ y') i := e.mono fun _ he => he.2.2.2.symm
  apply le_antisymm
  · rw [m.dry_congr h eq, m.dry_sup h hx hy (hz.congr eq) hi]
    exact sup_le_sup (m.dry_le h (e.mono fun _ he => he.1)) (m.dry_le h (e.mono fun _ he => he.2.1))
  · exact sup_le (m.dry_le h (e.mono fun _ he => le_sup_left.trans_eq he.2.2.1))
      (m.dry_le h (e.mono fun _ he => le_sup_right.trans_eq he.2.2.1))

end Rack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
