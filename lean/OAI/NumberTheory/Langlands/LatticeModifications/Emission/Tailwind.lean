module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits

/-!
# Issuing seed arrows

This is the raw fraction production criterion. Within an unrestricted
hedge (no extra guards), if we can get fractions respecting supports
at each individual year, every seed arrow gets fractions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {G : Type} [AddCommGroup G] {I J : Type}

private theorem supports_regrade (B : Bench) (R : Graded B.N G) {g h : G}
    (e : g = h) {X Y : B.N} (f : Car R B.A g X Y) (r : B.S.Region) :
    B.s.Supports r (f.regrade e).arr ↔ B.s.Supports r f.arr := by
  subst h
  rfl

theorem Rod.supports_pure (x : Rod K G) (r : x.B.S.Region)
    (c : Atom K G) (p : x.peg c) :
    x.B.s.Supports r (x.pure c p).arr ↔ x.B.s.Supports r p := by
  rw [pure, Ent.ofEq, supports_regrade]
  change x.B.s.Supports r (p ≫ₐ x.B.F.map (x.gear.eta _).hom) ↔ _
  refine ⟨fun h => ?_,fun h => h.seq (x.B.s.supports_passive ..)⟩
  simpa only [Mor.seq_assoc, ← x.B.F.map_seq, IsoA.hom_inv, x.B.F.map_aid, Mor.seq_aid] using
    h.seq (x.B.s.supports_passive _ (x.gear.eta _).inv)

variable [Serre.Available.{0}]

namespace Scope

variable {x : I → Rod K G} {y : J → Rod K G} {U : UFrame I}
variable {V : UFrame J} {b : U.Branch V} (S : Scope x b y)

/-- Existence of fraction, with extra peg on same denominator. -/
theorem issues (r : ∀ i, (x i).B.S.Region) (s : ∀ j, (y j).B.S.Region)
    (h : ∀ᶠ i in U.f, ∃ good, (S.foot i good).lens.Issues₂ (r i) s)
    (c d : I → Atom K G) (f : ∀ i, (x i).entry (c i) (d i))
    (u : ∀ i, (x i).peg (c i))
    (hf : ∀ᶠ i in U.f, (x i).B.s.Supports (r i) (f i).arr)
    (hu : ∀ᶠ i in U.f, (x i).B.s.Supports (r i) (u i)) :
    ∃ p g q, S.Sail c d f p g ∧ S.Peg c u p q ∧
      ∀ᶠ j in V.f, (y j).B.s.Supports (s j) (p j) ∧
        (y j).B.s.Supports (s j) (g j).arr ∧ (y j).B.s.Supports (s j) (q j) := by
  let Y i := ∀ j, (y j).peg (c i)
  let Z i := ∀ j, (y j).entry (c i) (d i)
  have ex : ∀ᶠ i in U.f, ∃ (p : Y i) (g : Z i) (q : Y i),
    ∃ good, (S.foot i good).Sail (c i) (d i) (f i) p g ∧
      (S.foot i good).Peg (c i) (u i) p q ∧
      ∀ j, (y j).B.s.Supports (s j) (p j) ∧
        (y j).B.s.Supports (s j) (g j).arr ∧ (y j).B.s.Supports (s j) (q j) := by
    filter_upwards [h,hf,hu] with i hi hfi hui
    obtain ⟨good,hi⟩ := hi
    let F := S.foot i good
    obtain ⟨p,g,q,hg,hq,hs⟩ := hi (F.atom (c i)).cross
      (F.lens.tensor (F.atom (d i)).cross (F.grade.v _)) (f i).arr (u i) hfi hui
    exact ⟨p,g,q,good,hg,hq,hs⟩
  obtain ⟨A,hA,eA⟩ := Filter.eventually_iff_exists_mem.mp ex
  choose! p g q hs using eA
  refine ⟨fun j => p _ j,fun j => g _ j,fun j => q _ j,?_,?_,?_⟩
  · filter_upwards [hA] with i hi
    intro good
    apply (hs _ hi).choose_spec.1.congr <;>
      (filter_upwards [b.back i] with j h; subst i; simp)
  · filter_upwards [hA] with i hi
    intro good
    apply (hs _ hi).choose_spec.2.1.congr <;>
      (filter_upwards [b.back i] with j h; subst i; simp)
  · filter_upwards [b.tendsto.eventually hA] with j hj
    exact (hs _ hj).choose_spec.2.2 j

end Scope

namespace Projector

variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}

/-- Primitive criterion for admissibility, with fraction-sharing. -/
structure Tailwind (P : Projector x y b) : Prop where
  face : x.hedge.st.F = y.hedge.st.F
  kit : ∀ᶠ j in y.U.f,
    (x.hedge.st.K (b.base j)).tokens ⊆ (y.hedge.st.K j).tokens
  roles : ∀ᶠ j in y.U.f, x.hedge.roles (b.base j) ⊆ y.hedge.roles j
  guard : y.hedge.guard = Guard.any y.M
  issues : ∀ᶠ i in x.U.f, ∃ good,
    (P.scope.foot i good).lens.Issues₂ (x.hedge.region i) y.hedge.region

namespace Tailwind
variable {P : Projector x y b} (h : P.Tailwind)

include h

/-- Issue a sale with an extra peg on the same denominator. -/
theorem sale {c d : Grain (fun _ => K)} (f : x.Arrow c d) (u : x.Peg c)
    (hu : ∀ᶠ i in x.U.f, (x.rod i).B.s.Supports (x.hedge.region i) (u i)) :
    ∃ (a : P.Sale f) (q : y.Peg (rep b.base c)),
      y.hedge.Legal (y.pure q) ∧ P.scope.Peg c.atom u a.peg q := by
  obtain ⟨p,g,q,s,t,hs⟩ := P.scope.issues _ _ h.issues c.atom d.atom
    f.shoot u f.legal.supports hu
  refine ⟨⟨p,?_,⟨g,?_⟩,s⟩,q,?_,t⟩
  · exact ⟨.of_forall fun _ => le_rfl,
      hs.mono (fun j a => ((y.rod j).supports_pure ..).mpr a.1),
      by rw [h.guard]; exact .of_forall fun _ => trivial⟩
  · exact ⟨b.tendsto.eventually f.legal.width, hs.mono (fun _ a => a.2.1),
      by rw [h.guard]; exact .of_forall fun _ => trivial⟩
  · exact ⟨.of_forall fun _ => le_rfl,
      hs.mono (fun j a => ((y.rod j).supports_pure ..).mpr a.2.2),
      by rw [h.guard]; exact .of_forall fun _ => trivial⟩

theorem shares : P.Shares :=
  fun _ _ f p e => h.sale f p (e.supports.mono fun i a => ((x.rod i).supports_pure ..).mp a)

theorem whole : P.scope.Whole :=
  h.issues.mono fun _ a => a.choose

theorem grown (a : x.core.V) : y.hedge.Grown (y.grain (rep b.base a.val)) := by
  let c := a.val
  have ha : x.hedge.Grown (x.grain c) := a.property
  constructor
  · have hy := ha.usage
    refine ⟨⟨?_,?_⟩,b.tendsto.eventually hy.regular,?_,?_⟩
    · filter_upwards [b.tendsto.eventually hy.valid,h.kit] with _ p q
      exact p.trans q
    · rw [← h.face]
      exact b.tendsto.eventually hy.fits
    · filter_upwards [b.tendsto.eventually hy.roles,h.roles] with _ p q
      exact fun _ ht => q (p _ ht)
    · rcases hy.spare with ⟨⟨f,hf,ha⟩,⟨g,hg,hb⟩⟩
      exact ⟨⟨f,hf,b.tendsto.eventually ha⟩,⟨g,hg,b.tendsto.eventually hb⟩⟩
  · rw [← h.face]
    have hw := ha.width
    exact ⟨hw.supports,b.tendsto.eventually hw.current,b.tendsto.eventually hw.le,
      hw.tendsto.comp b.tendsto⟩
  · obtain ⟨M,hM⟩ := ha.bound
    refine ⟨M+1,(b.assemble (P := fun i j => (y.rod j).B.rank
      ((y.rod j).wires (c.aux i)) ≤ M + 1)).mpr ?_⟩
    filter_upwards [hM,h.whole] with i hi good
    let F := P.scope.foot i good
    exact (F.lens.tendsto_rank (F.src.cross (c.aux i))).eventually
      (ge_mem_nhds (lt_of_le_of_lt hi (lt_add_one M)))

theorem admits : P.Admits :=
  ⟨h.grown,fun _ _ f => (h.sale f (fun _ => 0) (.of_forall fun i =>
    (x.rod i).B.s.supports_zero ..)).nonempty⟩

end Tailwind
end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
