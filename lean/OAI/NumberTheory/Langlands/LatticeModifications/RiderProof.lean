module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Trim
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.LeaseScan
import OAI.NumberTheory.Langlands.DG.Graph.Rep.RiderSpan
import OAI.NumberTheory.Langlands.Elastic

/-!
# Extension of a lease to the wider seed graph

We work throughout with the loose tester. Start with a venue and a lease
on it, using strict seeds (the sibling actions). Assume the hypotheses of
`Bonus.Port.Rider.extend`, including `CanvasLaw`. We get a lease on the *same*
venue using loose seeds, with the generator representation extending the
given one up to isomorphism.

Key point: in the loose studio the strict seed subgraph resolves, in the
sense of fractional additive spans. Indeed:

* Transport any finite diagram into the strict seed subgraph using
  `Chords`. Scan detects that squares commute and transport legs act by
  isomorphisms.
* Apply the criterion in `DG.Graph.Rep.RiderSpan`.

By this library's studio theory (compare `Studio.Valid.stretches`) this yields
the claimed extension: resolution gives an isomorphism (with DMap morphisms)
between strict-seed and loose-seed venues, matching strict generators
and prices. Thus the equivalence of the strict-seed venue with the original
one can carry *all* the loose seed generators over as well.

We include a guarantee for trimming: any permitted trim of the loose seed
graph also resolves. For this we use resolution by trimmed strict seeds on the
original representation and the corresponding trimming part of `Chords`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory

open DG Licence

section Lease

variable [CanvasLaw] {ι : Type} {U : Studio ι} {L : Lab ι} {b : ℕ}
    {m : Seal.Mode} {H : Graph} {u : Graph.Map H U.seed}

/-- Extend from a resolving subgraph onto the same venue. -/
private theorem lease_extend (v : U.Valid L b)
    (r : ((U.stage L).gen m).Resolves u)
    {V : L.Venue} {g : H.Rep V.C.Obj} (l : Lease (U.pre u) L b m V g) :
    ∃ X : U.seed.Rep V.C.Obj, Nonempty (X.pre u ≅ g) ∧ Lease U L b m V X := by
  -- Comparison iso from the large presentation to the small one
  obtain ⟨a, s, ⟨i⟩⟩ := (v.sublease r).forward
  obtain ⟨-, d, t⟩ := l
  let Y := (U.stage L).gen m
  refine ⟨(Y.post a.hom.h).post d.hom.h,
    ⟨Graph.Rep.isoPost i d.hom.h ≪≫ t.gen.some⟩,
    v, a ≪≫ d, ⟨Y.postIso (a.hom.hComp d.hom)⟩, fun z hz => ?_⟩
  have h := (s hz).trans (t.shows hz)
  rw [one_mul] at h
  exact h

end Lease

namespace Bonus.Port.Rider

open Emission PIT Supply FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}

section Detection

variable {C : Type*} [Category* C] [Preadditive C] {X : P.seedL.Rep C}
    {σ : Scan X (rollLL P π)} (h : σ.Detects (stock P π).testL.high)
include h

private theorem leg_iso (w : PairLL P s π)
    {i j} (f : P.EdgeL i j) (g : Gilt P f) :
    IsIso (X.map f) := by
  apply h.iso
  filter_upwards [h.live i, h.live j] with x a b
  exact ⟨_, h.stroke f a b, (w.acts f g x a b).2⟩

private theorem square {i j k l} {f : P.EdgeL i j} {g : P.EdgeL k l}
    {p : P.EdgeL i k} {q : P.EdgeL j l} (sq : StrokeSquare P f g p q) :
    X.map f ≫ X.map q = X.map p ≫ X.map g := by
  apply h.eq
  filter_upwards [h.live i, h.live j, h.live k, h.live l, sq π] with x a b c d e
  refine ⟨_, h.seq (h.stroke f a b) (h.stroke q b d), ?_⟩
  rw [e]
  exact h.seq (h.stroke p a c) (h.stroke g c d)

private theorem resolves (c : Chords P) (w : PairLL P s π) :
    X.Resolves P.inclL := by
  apply X.resolves_of_finite_transport
  · intro i j f
    exact ⟨⟨f.shoot, f.width, f.supports⟩, rfl⟩
  · intro J E _ _ v src tgt f
    obtain ⟨u, d, t, k⟩ := c.finite J E v src tgt f
    exact ⟨u, d, fun j => leg_iso h w _ (t j),
      fun e => (k e).imp fun _ sq => square h sq⟩

private theorem resolves_trim (c : Chords P) (w : PairLL P s π)
    (q : Aglet I → Prop) (p : P.H.PatchL q)
    (t : (X.pre P.inclL).Resolves (P.trimMap q)) :
    X.Resolves (P.trimMapL q) := by
  let u : Graph.Map (P.trim q) (P.trimL q) :=
    ⟨fun i => ⟨P.inclL.obj i.val, i.property⟩, fun f => P.inclL.map f⟩
  have r : X.Resolves (u.comp (P.trimMapL q)) := (resolves h c w).trans t
  apply r.intermediate
  intro i
  obtain ⟨j, a, f, g⟩ := c.trim q p i.val i.property
  let f' : (P.trimL q).edge i (u.obj ⟨j, a⟩) := f
  have : IsIso ((X.pre (P.trimMapL q)).map f') := leg_iso h w f g
  exact ⟨⟨j, a⟩, asIso _, .edge f'⟩

end Detection

variable [CanvasLaw] {m : Seal.Mode} {e : P.Extension} {z : P.Sibling m e}

public theorem gilt_iso (r : P.Rider s π z) (w : PairLL P s π)
    {i j} (f : P.EdgeL i j) (g : Gilt P f) :
    IsIso (r.seeds.map f) := by
  obtain ⟨_, h⟩ := r.lease.scan
  exact leg_iso h w f g

public theorem extend
    (l : Lease (studioL P π) P.F.cone (P.F.light s) m (P.A.sec m) z.seeds)
    (t : ∀ q, P.H.Patch q → z.seeds.Resolves (P.trimMap q))
    (c : Chords P) (w : PairLL P s π) :
    Nonempty (P.Rider s π z) := by
  obtain ⟨_, h⟩ := w.valid.scan m
  obtain ⟨X, ⟨i⟩, k⟩ := lease_extend w.valid (resolves h c w) l
  refine ⟨⟨X, i, k, fun q p => ?_⟩⟩
  obtain ⟨_, h'⟩ := k.scan
  exact resolves_trim h' c w q p ((t q p.toPatch).replace i.symm)

end Bonus.Port.Rider
end OAI.NumberTheory.Langlands.LatticeModifications
