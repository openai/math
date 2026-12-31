module

public import OAI.NumberTheory.Langlands.OC.Composite
public import OAI.NumberTheory.Langlands.OC.Exhaust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwist
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Twists for composite ordinary scales

First part of ordinary data persistence, assuming the pairing theory.
Lattice compatibility done separately.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Composite

variable {I : Type} {U : UFrame I} {s : I → Scale}
variable {R : I → Arith} {S : Arith} (p : Arith.Passage U R S)
variable {d : ∀ i, Data (s i) (R i)} (e : Exhausts U d)
variable {F E : LField}

variable [Arith.PairTwistAPI]
variable {m n : Divisor (Scale.sigma U s) F} {x y : ∀ i, Divisor (s i) F}

include e in
omit [Arith.PairTwistAPI] in
private theorem lim (h : m.Slices x) :
    Tendsto (fun i => ((d i).twist (x i)).deg) U.f (𝓝 m.deg) :=
  h.degree.congr' ((e.good F).mono fun _ hi => (hi.twistLaw.deg _).symm)

open Arith.Passage

include e in
private theorem exists_eff (h : m.Slices x) (g : ∀ i, 0 ≤ x i) :
    ∃ D, p.PairTwist (fun i => (d i).twist (x i)) D := by
  obtain ⟨c, hc⟩ := exists_gt m.deg
  exact PairTwist.exists_effective
    ((e.good F).mono fun i hi => hi.twistLaw.nonneg (g i))
    ⟨c, (lim e h).eventually (ge_mem_nhds hc)⟩

include e

private theorem exists_pair (h : m.Slices x) :
    ∃ D, p.PairTwist (fun i => (d i).twist (x i)) D := by
  obtain ⟨_, h1⟩ := exists_eff p e (h.sup .zero) (fun _ => le_sup_right)
  obtain ⟨_, h2⟩ := exists_eff p e (h.neg.sup .zero) (fun _ => le_sup_right)
  refine ⟨_, (h1.add h2.neg).congr ((e.good F).mono fun i hi => ?_)⟩
  rw [← hi.twistLaw.neg, ← hi.twistLaw.add, ← sub_eq_add_neg]
  exact congrArg (d i).twist (posPart_sub_negPart _)

private theorem compare (le : m ≤ n) (h : m.Slices x) (k : n.Slices y) {D D'}
    (hd : p.PairTwist (fun i => (d i).twist (x i)) D)
    (hd' : p.PairTwist (fun i => (d i).twist (y i)) D') : D ≤ D' := by
  have w := h.sup k
  rw [sup_eq_right.mpr le] at w
  obtain ⟨L, hl⟩ := exists_pair p e w
  have e1 := tendsto_nhds_unique hd'.degree (lim e k)
  have e2 := tendsto_nhds_unique hl.degree (lim e w)
  have hle : D' ≤ L := hd'.mono hl ((e.good F).mono fun _ hi => hi.twistLaw.mono le_sup_right)
  have heq : D' = L := by
    apply Arith.Twist.ext
    by_contra hne
    exact (Arith.Form.deg_lt_of_lt (lt_of_le_of_ne hle hne)).ne (e1.trans e2.symm)
  rw [heq]
  exact hd.mono hl ((e.good F).mono fun _ hi => hi.twistLaw.mono le_sup_left)

def twist (m : Divisor (Scale.sigma U s) F) : S.Twist :=
  (exists_pair p e m.exists_slices.choose_spec).choose

theorem twist_pair (h : m.Slices x) :
    p.PairTwist (fun i => (d i).twist (x i)) (twist p e m) := by
  obtain ⟨D, hd⟩ := exists_pair p e h
  suffices twist p e m = D from this.symm ▸ hd
  have g := m.exists_slices.choose_spec
  have b := (exists_pair p e g).choose_spec
  exact le_antisymm (compare p e le_rfl g h b hd) (compare p e le_rfl h g hd b)

theorem twist_mono (le : m ≤ n) : twist p e m ≤ twist p e n := by
  obtain ⟨_, h⟩ := m.exists_slices
  obtain ⟨_, k⟩ := n.exists_slices
  exact compare p e le h k (twist_pair p e h) (twist_pair p e k)

variable (m n)

theorem twist_degree : (twist p e m).deg = m.deg := by
  obtain ⟨_, h⟩ := m.exists_slices
  exact tendsto_nhds_unique (twist_pair p e h).degree (lim e h)

theorem twist_add : twist p e (m+n) = twist p e m + twist p e n := by
  obtain ⟨_, h⟩ := m.exists_slices
  obtain ⟨_, k⟩ := n.exists_slices
  refine (twist_pair p e (h.add k)).uniq ?_
  exact ((twist_pair p e h).add (twist_pair p e k)).congr
    ((e.good F).mono fun _ hi => (hi.twistLaw.add ..).symm)

theorem twist_pull (le : F ≤ E) : twist p e (m.pull le) = twist p e m := by
  obtain ⟨_, h⟩ := m.exists_slices
  exact (twist_pair p e (h.pull le)).uniq ((twist_pair p e h).congr
    ((e.compatible le).mono fun _ hi => (hi.pull _).symm))

theorem twist_path (v : Place F) (a : ℝ) {u : ∀ i, (R i).Place} {w : S.Place}
    (h : ∀ᶠ i in U.f, (d i).twist (.single (s i) v a) = (u i).twist a)
    (br : Arith.PlaceBridge p u w) :
    twist p e (.single _ v a) = w.twist a :=
  ((twist_pair p e (.single v a)).congr h).uniq (PairTwist.path br a)

end Composite
end OAI.NumberTheory.Langlands.OC
