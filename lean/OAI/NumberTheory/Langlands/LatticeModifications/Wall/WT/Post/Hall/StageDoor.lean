module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Queue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tally
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dinner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Loss

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT.Post
open Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [CarryAPI R.toGround]
    {X Y : Node R.k}
    {P : Post (A.usingLabels B.D) σ Unit X} {Q : Post B τ Unit Y}
    {a : (A.usingLabels B.D).ChartBook σ} {b : B.ChartBook τ}
    {j : ℕ}

namespace Hall
variable {ξ η ζ : Y.E} {i k m : Q.cells}
    (h : Q.Hall b)

omit [CarryAPI R.toGround] in
lemma offer (h : Q.Hall b) (r : Q.Recipe j ξ i) : r.offer.Valid b :=
  h.issues j ξ r

include h

lemma loads (r : Q.Recipe j ξ i) {x} (a : Q.Tests x) (δ) :
    Q.Loaded j ξ (Q.dye δ x) (.refl ..) (r.offer.test δ x.plaque) := by
  refine ⟨h.valid.ok a _,?_⟩
  filter_upwards [h.enters.pass i] with k
  rintro ⟨l⟩
  have e : (Node.Roof.refl Y).pull ξ = ξ := Node.Roof.pull_refl _
  refine ⟨l.carry h.valid e r,?_⟩
  have z : Bind (.refl ..) (r.offer.test δ x.plaque)
      ((l.carry h.valid e r).offer.test (δ+0) x.plaque) :=
    ⟨l.atTest h.valid e r h.enters h.valid a a δ,
      l.reserved h.valid e r h.enters h.valid a a δ,rfl⟩
  rw [add_zero] at z
  exact z

lemma duet (r : Q.Recipe j ξ i) (t : Q.Recipe j η k) {I}
    (e : Q.Tunes b j ξ η I) {x} (a : Q.Tests x) (δ) :
    Duet b (.refl ..) (.refl ..) I (r.offer.test δ x.plaque) (t.offer.test δ x.plaque) :=
  e.duet h.valid.soon (h.loads r a δ) (h.loads t a δ)

variable (g : b.Scaffold)
include g


/-- On any session-compatible menu, at all cells in the hall,
exact comparison term by term on all sufficiently refined rigs. -/
theorem performance (r : Q.Recipe j ξ i) (t : Q.Recipe j η k) {I}
    (e : Q.Tunes b j ξ η I) {P : B.D.Batch} {K z}
    (w : r.offer.Menu P K z) :
    ∀ᶠ Z : B.Rig in atTop, ∀ y : b.shelf.Active Z,
      Nonempty (r.offer.House P K z b y) ∧ Nonempty (t.offer.House P K z b y) ∧
      ∀ (u : r.offer.House P K z b y) (v : t.offer.House P K z b y),
        ∀ i, I.hears _ (u i).load (v i).load := by
  have v : t.offer.Menu P K z := ⟨w.test,w.large⟩
  have d (i : P.I × K) : Duet b (.refl ..) (.refl ..) I
      (r.offer.request P K z i) (t.offer.request P K z i) :=
    h.duet r t e (x := ⟨_,_⟩) (w.test i.1) _
  filter_upwards [w.serves (h.offer r) g, v.serves (h.offer t) g,
    eventually_all.mpr fun i => (d i).runs g] with Z sw sv e
  intro y
  refine ⟨sw y,sv y,fun u u' i => ?_⟩
  obtain ⟨x,x',k⟩ := e i y
  rw [(u i).pinned (by exact True.intro) (w.unique (h.offer r) _) x,
    (u' i).pinned (by exact True.intro) (v.unique (h.offer t) _) x']
  exact k

variable [R.Valid] (port : B.D.Portrait)
include port

omit g [CarryAPI R.toGround] in
lemma fine (r : Q.Recipe j ξ i) : AfterFine B.D r.offer.CanTest :=
  ⟨‹_›,port,h.valid.tests⟩


theorem fare_law (r : Q.Recipe j ξ i) (t : Q.Recipe j η k) (n : Q.Recipe j ζ m)
    (q : ℚ) (e : EO.part j ξ = EO.part j η + q • EO.part j ζ) :
    r.offer.fare b = t.offer.fare b + (q : ℂ) • n.offer.fare b := by
  apply (h.mixed port q e r t n).step_ext
  rintro V co c ⟨x,y,z,m⟩ hs
  rw [LinearMap.add_apply, LinearMap.smul_apply,
    (h.offer r).fare_bit (h.fine port r) g co x (s := Q.sectors) (fun _ => id),
    (h.offer t).fare_bit (h.fine port t) g co y (s := Q.sectors) (fun _ => id),
    (h.offer n).fare_bit (h.fine port n) g co z (s := Q.sectors) (fun _ => id),
    smul_comm (q : ℂ), ← smul_add, Finset.smul_sum (r := (q : ℂ)), ← Finset.sum_add_distrib]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun δ _ =>
    (m δ).ask g ((h.offer r).test_unique x _) ((h.offer t).test_unique y _)
      ((h.offer n).test_unique z _))

theorem fare_loss (r : Q.Recipe j ξ i) (t : Q.Recipe j η k)
    {I} (e : Q.Tunes b j ξ η I) (z) :
    r.offer.fare b z - I.ratio • t.offer.fare b z ∈ (Tour.id b).loss I := by
  rw [← Tour.id_take (r.offer.fare b z), ← Tour.id_take (t.offer.fare b z)]
  exact (h.duets port e r t).loss g g g (h.offer r) (h.offer t)
    (h.fine port r) (h.fine port t) (Tour.to_self _) (Tour.to_self _) z

end Hall
end WT.Post
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
