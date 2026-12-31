module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kin

/-!
# Kinsmen gather the same packet mounts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open CategoryTheory.Langlands
open Filter LatticeModifications
open scoped Ac

variable {b : Bench} {H : Heart} (e : b.Eye H)
variable {R R' : Graded b.N PIT.Grade}
variable {c : Coat R} {c' : Coat R'} {d : c.Ink b.A} {d' : c'.Ink b.A}
variable (v : d.Adder) (w : d'.Adder)

private lemma gather {ι : Fidx} {m m' : ι → Mount e}
    {s : BiproData (fun i => (m i).obj)} {s' : BiproData (fun i => (m' i).obj)}
    (h : v.sum = w.sum) (k : m = m') (p : s ≍ s') :
    v.gather ι m s = w.gather ι m' s' := by
  cases k
  cases p
  unfold Ink.Adder.gather
  rw [h]

lemma Kin.packet {T} (k : c.Kin c' T) (h : v.sum = w.sum)
    {p : Pkt b.N PIT.Grade} (t : p.Housed T) :
    v.packet e p = w.packet e p := by
  apply gather _ _ _ h
  · exact funext fun i => (k.same (t i)).plate e _
  · have u : (fun i => (p.term i).val R) = (fun i => (p.term i).val R') := by
      funext i
      unfold Atom.val
      rw [k.gear.obj (t i)]
    let castSum (a : p.idx → b.N) := e.eval.mapBipro (biproData a)
    have key {a a' : p.idx → b.N} (h : a = a') : castSum a ≍ castSum a' := by rw [h]
    exact key u

lemma Mount.reboard {e : b.Eye H} {p p' q q' : Mount e} (hp : p = p') (hq : q = q')
    (d : Medium b.A)
    {f : Mor p.obj q.obj} {f' : Mor p'.obj q'.obj} (he : ArrowEq f f')
    {g : b.Arr p.wire q.wire} (h : d.ok g) (hf : p.Fits q g f) :
    ∃ g', d.ok g' ∧ p'.Fits q' g' f' ∧ ArrowEq g g' := by
  subst p' q'
  rw [← he.eq]
  exact ⟨g,h,hf,.rfl⟩

lemma Mount.restain {e : b.Eye H} {p p' : Mount e} (hp : p = p')
    {u : Sb p.obj} {u' : Sb p'.obj} (h : u ≍ u') :
    p.q.pull u ≍ p'.q.pull u' := by
  subst p'
  rw [eq_of_heq h]

end OAI.NumberTheory.Langlands.LatticeModifications.Coat
