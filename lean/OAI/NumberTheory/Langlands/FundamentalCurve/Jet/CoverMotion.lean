module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.SeedAPI

/-!
# Motion theorem on a given tape

Use with an existential realization result. `Recovered l D`:

* Outside a finite set, at used primes, there is a continuous displacement satisfying
  the local rule, and **any** displacement satisfying the rule describes the tangent
  stabilizer on the cover.
* At all used primes with that rule, the uniform duration estimate. Thus also the germ
  condition for any family of such displacements.

Here D is a cover of a valid arithmetic base, i.e. `IsCover` including a regular label
on a neutral wire of mass one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

structure Recovered (l : t.Label G) (D : R.wires.SubRightAct (TimeGroup G)) : Prop where
  displacement : ∀ᶠ p in cofinite, p ∈ t.uses →
    (∃ g, l.LocalAt p g ∧ Continuous g) ∧
    ∀ g, l.LocalAt p g → ∀ (e : P.Eval p) z,
      D.TanStab (P.spec p) e z ↔ z ∈ Subgroup.zpowers (pitch p (g e))
  estimate (X : R.N) (x : R.wires.pred X) : D.sub.mem x →
    TestEstimates l (R.ofN X) (fun z => D.eval z x)
  matching (M : PrimeMotion P G) : M.retained ⊆ t.uses →
    (∀ p ∈ M.retained, l.LocalAt p (M.h p)) →
      ∀ (X : R.N) (x : R.wires.pred X), D.sub.mem x →
        M.sample.Matching (R.ofN X) (fun z => D.eval z x)

/-- `fc:M:motion`, given realization. Use e.g. with `RealizeAPI.single`. -/
def MotionTheorem : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor] {L} {t : Tape B.P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {D : B.R.wires.SubRightAct (TimeGroup G)} {l : t.Label G}
    {m : PrimeMotion B.P G},
    IsCover B D → t.Full → l.Phase m → D ≤ m.D → Recovered l D

variable [T2Space G]
variable {D : R.wires.SubRightAct (TimeGroup G)} {l : t.Label G} {Q : Set (Probe R G)}

set_option backward.isDefEq.respectTransparency.types false in
theorem Seed.recovered [TangentAPI] [MotionAPI]
    (h : Seed P D Q) (hc : D.IsContinuous)
    (ht : t.Valid) (hr : RecoveryLaws l)
    (test : ∀ (X : R.N) x, D.sub.mem x →
      Tested l (R.ofN X) (fun z => D.eval z x)) :
    Recovered l D := by
  have est : ∀ (X : R.N) x, D.sub.mem x →
      TestEstimates l (R.ofN X) (fun z => D.eval z x) :=
    fun X x hx => hr.estimate _ _ (test X x hx)
  refine ⟨?_, est, ?_⟩
  · filter_upwards [h.thin] with p thin hp
    have := ht.places.spec hp
    constructor
    · have tq : ∀ q ∈ Q, Tested l q.C q.Y := by
        intro q hq
        obtain ⟨X,x,hx,_,rfl⟩ := h.member q hq
        exact test X x hx
      obtain ⟨g,hg,c,_⟩ := h.extract hr tq hp thin
      exact ⟨g,hg,c⟩
    intro g hg e z
    let H := stabilizer D.probes (P.spec p) e
    have iff (w) : D.TanStab (P.spec p) e w ↔ w ∈ H :=
      D.tanStab_iff ..
    have hs : Spaced p H := fun w hw => thin e w (h.stab ((iff w).mpr hw))
    have mem : pitch p (g e) ∈ H := by
      rintro _ ⟨X,x,hx,rfl⟩ z
      exact (est X x hx).pitch hp hg e z
    rw [iff z, hs.eq_zpowers mem]
  · intro M sub m X x hx
    refine MotionAPI.matching (ht.places.mono sub)
      ((est X x hx).hasEstimate sub m) (hc.eval x) ?_
    intro z z' w
    change dist (D.eval (z * w) x) (D.eval (z' * w) x) =
      dist (D.eval z x) (D.eval z' x)
    simp only [D.eval_of_mem _ hx, WireSys.RightAct.act_mul_app,
      WireSys.Emb.dist_app]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
