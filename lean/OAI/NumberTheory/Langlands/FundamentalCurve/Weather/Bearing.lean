module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SoundDown
public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.KernelWise

/-!
# Subaction determination with radial kernels

For an action `s.D` containing a subspace `E.sub`, fixed by a compact subgroup,
kernels in `E` sufficiently near that subgroup still determine points there.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

open WireSys SubRightAct

variable {H : Type} [Group H] [TopologicalSpace H]

theorem bright (h : Weather l s) : s.D.Bright := ⟨h.spin _⟩

/-- A separated bright sub-system fixed by `K`. -/
structure Bearing (s : Sample P G) (E : R.wires.SubRightAct H)
    (K : Subgroup (TimeGroup G)) : Prop where
  src : s.D.Structured
  bright : E.Bright
  sep : E.Separated
  le : E.sub ≤ s.D.sub
  compact : IsCompact (K : Set (TimeGroup G))
  fixed (z) : z ∈ K → ∀ {X : R.N} {p : R.wires.pred X}, E.sub.mem p → s.D.eval z p = p

variable {E : R.wires.SubRightAct H} {K : Subgroup (TimeGroup G)}
    (d : Bearing s E K)

namespace Bearing

variable [HaveRestricts] [IntervalAPI]
include h d

theorem cod [ClearAPI] : E.Structured :=
  d.src.of_le h.bright d.bright d.sep d.le

theorem orbit_res {z : TimeGroup G} (k : z ∈ K) (x) :
    s.D.res E (s.D.actPoint z x) = s.D.res E x := by
  simpa using h.bright.res_act d.bright d.le z 1 (by
    intro X p hp
    rw [d.fixed z k hp]
    exact (E.eval_one hp).symm) x

variable [T2Space G] [SecondCountableTopology G] [CampBudget] [TotalKit R]

theorem close {x y : s.D.Spec}
    (eq : ∀ U, IsOpen U → (K : Set (TimeGroup G)) ⊆ U →
      ∃ a : Profile G, 0 < a.mass ∧ Function.support a ⊆ U ∧
        Camp.Vat.Chord l (W := .all) (U := E.sub) (s.D.res E x) (s.D.res E y) a) :
    ∃ z ∈ K, s.D.actPoint z x = y := by
  have e (U) (o : IsOpen U) (k : (K : Set (TimeGroup G)) ⊆ U) :
      ∃ a : Profile G, 0 < a.mass ∧ Function.support a ⊆ U ∧ Knell l x y a := by
    obtain ⟨a,p,q,c⟩ := eq U o k
    refine ⟨a,p,q,c.mono (fun w answers n => ?_)⟩
    obtain ⟨r,m,t⟩ := answers n
    exact ⟨r,(h.bright.answer_under d.bright d.le m.has x).mp m,
      (h.bright.answer_under d.bright d.le t.has y).mp t⟩
  suffices z : ∃ z ∈ K, ∃ u ∈ K, s.D.actPoint z x = s.D.actPoint u y by
    obtain ⟨z,k,u,p,c⟩ := z
    exact ⟨_, K.mul_mem (K.inv_mem p) k, by rw [s.D.actPoint_mul,c,s.D.inv_actPoint_actPoint]⟩
  by_cases g : y.IsGeneric
  · by_cases f : x.IsGeneric
    · exact ⟨1, K.one_mem,1,K.one_mem,by rw [show x = y from Point.ext fun X => (f X).trans (g X).symm]⟩
    have w := h.whisper d.src.toSeparated d.compact (x := y) (y := ⟨x,f⟩)
    obtain ⟨u,p,z,k,c⟩ := w (by
      intro U o k
      obtain ⟨a,p,q,c⟩ := e U o k
      exact ⟨a,p,q,c.mono (fun _ e n => (e n).imp (fun _ => And.symm))⟩)
    exact ⟨z,k,u,p,c.symm⟩
  exact h.whisper d.src.toSeparated d.compact (y := ⟨y,g⟩) e

theorem equal {x y : E.Spec}
    (eq : ∀ U, IsOpen U → (K : Set (TimeGroup G)) ⊆ U →
      ∃ a : Profile G, 0 < a.mass ∧ Function.support a ⊆ U ∧
        Camp.Vat.Chord l (W := .all) (U := E.sub) x y a) :
    x = y := by
  obtain ⟨x,rfl⟩ := surjective_res d.le d.sep x
  obtain ⟨y,rfl⟩ := surjective_res d.le d.sep y
  obtain ⟨z,k,rfl⟩ := d.close h eq
  exact (d.orbit_res h k x).symm

/-- Kernels locally available. -/
def Near (l : t.Label G) (E : R.wires.SubRightAct H) (K : Subgroup (TimeGroup G)) :=
  ∀ U, IsOpen U → (K : Set (TimeGroup G)) ⊆ U →
    ∃ a : Profile G, 0 < a.mass ∧ Function.support a ⊆ U ∧ ∃ᶠ w in atTop,
      ∀ n : (t.T w).Neutral, E.sub.mem (X := n.inN) (l.kernel w a)

theorem fibers (near : Near l E K) {x y : s.D.Spec}
    (r : s.D.res E x = s.D.res E y) : ∃ z ∈ K, s.D.actPoint z x = y := by
  by_cases g : x.IsGeneric ∧ y.IsGeneric
  · exact ⟨1,K.one_mem,by
      rw [s.D.actPoint_one]; exact Point.ext fun X => (g.1 X).trans (g.2 X).symm⟩
  obtain ⟨z,p⟩ : ∃ z : s.D.Pt, s.D.res E x = s.D.res E z :=
    (not_and_or.mp g).elim (fun n => ⟨⟨x,n⟩,rfl⟩) (fun n => ⟨⟨y,n⟩,r⟩)
  apply d.close h
  intro U o k
  obtain ⟨a,m,s,F⟩ := near U o k
  rw [← r,p]
  refine ⟨a,m,s,F.mono (fun w hw n => ?_)⟩
  have hp := hw n
  have ans := (h.bright.answer_under d.bright d.le hp z).mpr (d.src.answer h.bright z (d.le hp))
  exact ⟨_,ans,ans⟩

end Bearing
end OAI.NumberTheory.Langlands.FundamentalCurve.Weather
