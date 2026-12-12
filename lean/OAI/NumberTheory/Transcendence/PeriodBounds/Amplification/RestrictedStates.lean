module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.MaskRestriction
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueProjection

/-!
# Skimming through restricted baths

Suppose a closed convex wire subfamily has an admission test:
to get in, it's enough to be approximable after adding certain
baths (in their prescribed states). Suppose also the ambient system
is saturated.

* A priori we only get to use *specific* bath states.
  Skimming in those backgrounds preserves the subfamily: apply
  the test with iterated dilution states, as skimming is itself
  based on dilution.
* But in a nice system skimming extracts a factor from its tensor
  with **any** state in that bath, still using the *prescribed*
  background. The skimming operation is nonexpanding. This implies
  the admission test works for arbitrary bath states too!
* Thus all these backgrounds (in the subfamily) give access to the
  first observation, yielding saturation for the subfamily with
  respect to these baths.

Uses Skim (PeriodBounds.Current.Skim), the PeriodRelations Particle resolution theory
(including the Extracts argument),
and MetricCompletion.Gallery and friends for the concrete admission test. Intended
for the OAI.NumberTheory.Transcendence §D1 stabilization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter
open Particle
open scoped Topology

variable {R : Type 1} [GateSystem R] [Coherent R] {A B : R}

namespace Supply

variable {X : R → Type*} [∀ A, MetricSpace (X A)] [Wires X] [∀ A, Space (X A)]

structure Soap (F : Subfamily X) where
  bath {B : R} (b : X B) : Prop
  mem {B : R} {b : X B} : bath b → b ∈ F.carrier B
  double {B : R} {b : X B} : bath b → bath (b ⊠ b)
  test {A : R} (x : X A) :
    (∀ ε > 0, ∃ B, ∃ b : X B, bath b ∧ ∃ y ∈ F.carrier (A ◇ B), dist (x ⊠ b) y < ε) →
    x ∈ F.carrier A
  geo (A : R) : Geoconvex (F.carrier A)
  closed (A : R) : IsClosed (F.carrier A)

variable [IsometricGates X] [Saturated X] [∀ A, CompleteSpace (X A)]

namespace Soap

lemma skim_any [Nice X] (x : X A) (b o : X B) :
    skim ⟨B,o,x ⊠ b⟩ = x := by
  let p : Particle X A := ⟨B,o,x ⊠ b⟩
  have h (n) : (p.series n).Extracts x := by
    induction n with
    | zero => exact ⟨b,rfl⟩
    | succ n ih => exact ih.step
  refine dist_le_zero.mp (ge_of_tendsto' (skim_tendsto p) fun n => ?_)
  obtain ⟨b',hb'⟩ := h n
  rw [delta_atom, hb']
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {F : Subfamily X} (s : Soap F)

lemma skim_mem {b : X B} (hb : s.bath b) {y : X (A ◇ B)} (hy : y ∈ F.carrier _) :
    skim ⟨B,b,y⟩ ∈ F.carrier A := by
  let p : Particle X A := ⟨B,b,y⟩
  have h (n) : s.bath (p.series n).bg ∧ (p.series n).body ∈ F.carrier _ := by
    induction n with
    | zero => exact ⟨hb,hy⟩
    | succ n ih =>
      have a := F.pack_mem ih.2 (s.mem ih.1)
      exact ⟨s.double ih.1, F.run_mem _ (s.geo _ a (F.run_mem _ a) _)⟩
  apply s.test
  intro ε he
  obtain ⟨n,hn⟩ := ((skim_tendsto p).eventually (gt_mem_nhds he)).exists
  rw [delta_atom] at hn
  exact ⟨_,_,(h n).1,_,(h n).2,hn⟩

lemma split {b : X B} (hb : s.bath b) {y : X (A ◇ B)} (hy : y ∈ F.carrier _) :
    ∃ z ∈ F.carrier A, dist y (z ⊠ b) ≤ dist (y ⊠ b) (run wakeG (y ⊠ b)) := by
  let p : Particle X A := ⟨B,b,y⟩
  refine ⟨skim p,s.skim_mem hb hy,?_⟩
  have h : delta (atom (skim p)) p ≤ delta p p := (exists_resolves p).choose_spec 0
  rw [delta_atom, dist_comm] at h
  exact h

variable [Nice X]

lemma test_any (x : X A)
    (h : ∀ ε > 0, ∃ B, ∃ o b : X B, s.bath o ∧
      ∃ y ∈ F.carrier (A ◇ B), dist (x ⊠ b) y < ε) :
    x ∈ F.carrier A := by
  apply (s.closed A).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨B,o,b,ho,y,hy,d⟩ := h ε he
  refine ⟨_,s.skim_mem ho hy,?_⟩
  rw [← skim_any x b o]
  exact (skim_contr ..).trans_lt d

lemma split_any {o b : X B} (ho : s.bath o) (hb : b ∈ F.carrier B)
    {y : X (A ◇ B)} (hy : y ∈ F.carrier _) :
    ∃ z ∈ F.carrier A, dist y (z ⊠ b) ≤ dist (y ⊠ b) (run wakeG (y ⊠ b)) := by
  let s' : Soap F := {
    bath := fun {B} b => b ∈ F.carrier B ∧ ∃ o : X B, s.bath o
    mem := And.left
    double := fun ⟨h,_,ho⟩ => ⟨F.pack_mem h h,_,s.double ho⟩
    test := fun x h => s.test_any x fun ε he => by
      obtain ⟨B,b,⟨_,o,ho⟩,t⟩ := h ε he
      exact ⟨B,o,b,ho,t⟩
    geo := s.geo
    closed := s.closed }
  exact s'.split ⟨hb,o,ho⟩ hy

lemma saturated (cover : ∀ B, ∃ b : X B, s.bath b) : Saturated F.obj where
  split {A B} y b := by
    obtain ⟨o,ho⟩ := cover B
    obtain ⟨z,hz,d⟩ := s.split_any ho b.2 y.2
    exact ⟨⟨z,hz⟩,d⟩

end Soap

section Center

variable [Anchor X]

def core (F : Subfamily X) : Subfamily (CoreState X) where
  carrier A := CoreState.val ⁻¹' F.carrier A
  pack_mem := fun h k => F.pack_mem h k
  run_mem g := fun h => F.run_mem g h
  vac_mem := F.vac_mem

def Soap.toCore {F : Subfamily X} (s : Soap F) : Soap (core F) where
  bath b := s.bath b.val
  mem h := s.mem h
  double h := s.double h
  test x h := s.test x.val fun ε he => by
    obtain ⟨B,b,hb,y,hy,d⟩ := h ε he
    exact ⟨B,b.val,hb,y.val,hy,d⟩
  geo A := by
    intro x hx y hy t
    change (chord x y t).val ∈ F.carrier A
    rw [CoreState.val_chord]
    exact s.geo _ hx hy t
  closed A := (s.closed _).preimage CoreState.continuous_val

end Center

end Supply

namespace Gallery
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)]
  [∀ A, Lattice (X A)] [∀ A, Book (X A)] [∀ A, Space (X A)]
variable (G : Gallery X) (S : Mask R) (P : StillBase X)

def soap : Supply.Soap (G.family S P) where
  bath := fun {B} b => S.ok B ∧ b = G.send (P.o B)
  mem := by rintro B _ ⟨_,rfl⟩; exact G.admits_send ..
  double := by
    rintro B _ ⟨h,rfl⟩
    exact ⟨S.pair h h, by rw [P.pair, send_pack]⟩
  test x h := admits_of_approx (G := G) fun ε he => by
    obtain ⟨B,_,⟨hB,rfl⟩,t⟩ := h ε he
    exact ⟨B,hB,t⟩
  geo := G.geoconvex_admits S P
  closed := G.closed_admits S P

/-- Even before centering: saturation for the allowed baths with
their prescribed backgrounds. -/
lemma slot_split (hB : S.ok B) (y : G.Slot S P (A ◇ B)) :
    let b := G.put S P (P.o B)
    ∃ z : G.Slot S P A, dist y (z ⊠ b) ≤ dist (y ⊠ b) (run wakeG (y ⊠ b)) := by
  obtain ⟨z,hz,d⟩ := (G.soap S P).split ⟨hB,rfl⟩ y.2
  exact ⟨⟨z,hz⟩,d⟩

variable [Anchor X]

lemma slot_core_split (hB : S.ok B)
    (bal : Balanced (basePt B) (P.o B))
    (y : CoreState (G.Slot S P) (A ◇ B)) (b : CoreState (G.Slot S P) B) :
    ∃ z, dist y (z ⊠ b) ≤ dist (y ⊠ b) (run wakeG (y ⊠ b)) := by
  let : Anchor G.Y := {
    basePt A := (basePt (X := G.Slot S P) A).1
    base_unit := congrArg Subtype.val (Anchor.base_unit (X := G.Slot S P))
    base_pair A B := congrArg Subtype.val (Anchor.base_pair (X := G.Slot S P) A B)
    run_balanced g := Anchor.run_balanced (X := G.Slot S P) g }
  let incl {C} (x : CoreState (G.Slot S P) C) : CoreState G.Y C :=
    ⟨x.val.1,x.balanced⟩
  let o : CoreState (G.Slot S P) B := ⟨G.put S P (P.o B), (G.balanced_put ..).mpr bal⟩
  obtain ⟨z,hz,d⟩ := (G.soap S P).toCore.split_any (o := incl o) (b := incl b)
    (y := incl y) ⟨hB,rfl⟩ b.val.2 y.val.2
  exact ⟨⟨⟨z.val,hz⟩,z.balanced⟩,d⟩

/-- After centering: full saturation restricted to the allowed registers. -/
theorem saturated_deck (T : Mask R) (hTS : T ≤ S)
    (bal : ∀ B, Balanced (basePt B) (P.o B)) :
    Saturated (Deck.troupe T (CoreState (G.Slot S P))) where
  split {A B} := G.slot_core_split S P (A := A.val) (hTS B.ok) (bal B.val)

end Gallery
end OAI.NumberTheory.Transcendence.PeriodBounds
