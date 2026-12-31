module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Pulse
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.PrimeSummable

/-!
# Restoring motion at primes with a small slice
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Jet _root_.MeasureTheory Set

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}

private theorem add_primes (hl : l.Phase m) (s : Set Nat.Primes)
    (hs : ∀ p ∈ s, p ∈ t.uses ∧ ∃ h, Continuous h ∧ l.LocalAt p h) :
    ∃ n : PrimeMotion P G, l.Phase n ∧ n.retained = m.retained ∪ s ∧
      ∀ p ∈ m.retained, n.h p = m.h p := by
  classical
  have data (p) : ∃ h : P.Eval p → G, Continuous h ∧
      (p ∈ m.retained ∪ s → l.LocalAt p h) ∧ (p ∈ m.retained → h = m.h p) := by
    by_cases hp : p ∈ m.retained
    · exact ⟨_,hl.motion.continuous hp,fun _ => hl.localAt hp,fun _ => rfl⟩
    by_cases hps : p ∈ s
    · obtain ⟨_,h,hc,hL⟩ := hs p hps
      exact ⟨h,hc,fun _ => hL, fun h => (hp h).elim⟩
    · exact ⟨fun _ => 1,continuous_const, fun a => (a.elim hp hps).elim, fun h => (hp h).elim⟩
  choose h hc hL eq using data
  let n : PrimeMotion P G := ⟨m.retained ∪ s,h⟩
  have sub : n.retained ⊆ t.uses := union_subset hl.subset (fun _ hp => (hs _ hp).1)
  have hn : n.Valid :=
    ⟨hl.tape.places.mono sub,
      hl.motion.sparse.mono (compl_subset_compl.mpr subset_union_left),
      fun _ => hc _,fun p => (hc p).measurable⟩
  refine ⟨n,⟨⟨hl.tape,hn,hl.label,hl.separation,sub,hL _⟩,?_⟩,rfl,eq⟩
  have bound (k : PrimeMotion P G) (hk : k.Valid) (p) : (k.measure p).real univ ≤ 1 := by
    unfold PrimeMotion.measure
    split
    · simp [measureReal_def, k.law_eq_map p (hk.measurable p).aemeasurable,
        Measure.map_apply (hk.measurable _)]
    · simp
  apply HorizonLaw.congr_sparse hl.horizon (bound m hl.motion) (bound n hn) hl.motion.sparse
  intro p hp
  rw [notMem_compl_iff] at hp
  rw [m.measure_of_mem hp, n.measure_of_mem (Or.inl hp), PrimeMotion.law, ← eq p hp]
  rfl

theorem restore {Ω : Measure (TimeGroup G)} (hl : l.Phase m)
    (a : CoreMotionLaws l m.sample)
    (c : ∀ p ∈ t.uses, Contact l p (tangent m p) Ω) :
    Restoration l m Ω := by
  intro s hs
  apply add_primes hl
  intro p hp
  obtain ⟨use,j,hj,small⟩ := hs p hp
  refine ⟨use,a.restore use ?_⟩
  intro e
  obtain ⟨D,hD⟩ := (pulse a use e).group
  let H := D.comap (MonoidHom.inr (Multiplicative ℝ) G)
  obtain ⟨h,hit⟩ := (pulse a use e).hit j
  have nil : H = ⊥ := by
    apply small H h
    intro k hk
    rw [(c p use).support j hj]
    apply subset_closure
    apply mem_iUnion_of_mem e
    rw [hD] at hit ⊢
    change (_,_) ∈ D at hit ⊢
    simpa using D.mul_mem hit (show (1,k) ∈ D from hk)
  intro g hg
  have : g ∈ H := hD.le (show (1,g) ∈ tangent m p e from hg)
  simpa [nil] using this

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
