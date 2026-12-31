module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
public import OAI.NumberTheory.Langlands.EN.Em.Lattice
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# More `Sees` operations

Wrappers around emitter lattice API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Langlands

open Langlands.EN _root_.Filter Topology

variable {G : Geo finiteKit} {A B C : AL} {X : L}

lemma sees_pair_iff {p : Em G A} {q : Em G B} {x : State G X} {f} :
    Sees (p.pair q) x f ↔
      Sees p x (fun a => (f a).1) ∧ Sees q x (fun a => (f a).2) :=
  Em.emit_pair_iff

lemma pair_eq_of_maps {p : Em G A} {q : Em G B} {r : Em G (A.prod B)}
    (hl : Sees p r.state Prod.fst) (hr : Sees q r.state Prod.snd)
    (hinl : Sees r p.state (fun a => (a,0)))
    (hinr : Sees r q.state (fun b => (0,b))) :
    r = p.pair q :=
  le_antisymm
    ((Em.pair_emit_iff (x := p) (y := q) (.id _) r.state).mpr ⟨hinl,hinr⟩)
    ((sees_pair_iff (p := p) (q := q) (x := r.state) (f := id)).mpr ⟨hl,hr⟩)

lemma sees_limit {I : Type*} {l : Filter I} [l.NeBot]
    {x : State G X} {p : Em G A} {u : I → State G X} {q : I → Em G A} {f}
    (hx : Tendsto u l (𝓝 x)) (hp : Tendsto q l (𝓝 p))
    (h : ∀ᶠ i in l, Sees (q i) (u i) f) :
    Sees p x f := by
  have ht := hx.tens ((Em.isometry_state.continuous.tendsto _).comp hp)
  exact tendsto_nhds_unique ((ht.pushState _).congr' h) ht

variable [EmCore G]

lemma sees_sup_iff {p q : Em G A} {x : State G X} {f} :
    Sees (p ⊔ q) x f ↔ Sees p x f ∧ Sees q x f :=
  Em.emit_sup

lemma sees_inf_left {p q : Em G A} {r : Em G B} (f : A →+ B)
    (h : Sees r p.state f) (k : Sees r q.state f) :
    Sees r (p ⊓ q).state f := by
  refine EmCore.quot_test (.diff A) (p.pair q) (g := ⟨f,True.intro⟩) ?_
  change Sees r (p.state ⊗ₑ q.state) (fun a => f (a.2 - a.1))
  simp_rw [map_sub]
  exact (k.snd _).sub (h.fst _)

lemma Sees.inf {p q : Em G A} {r s : Em G B} (f : A →+ B)
    (h : Sees r p.state f) (k : Sees s q.state f) :
    Sees (r ⊓ s) (p ⊓ q).state f :=
  sees_inf_left f (h.mono inf_le_left) (k.mono inf_le_right)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

