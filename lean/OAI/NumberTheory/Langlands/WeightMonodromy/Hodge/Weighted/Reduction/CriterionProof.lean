module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Signed
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Recovery
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Statement
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.CompletelySplitBasic

/-!
# Restricting to a finite extension and wrapping the DF criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I] {S : Set (FinPlace F)}
  {r : ClosureHom F K} (s : Sample r S)
  (X : I → FRep (QpBar p) (AbsGal F)) (w : I → QpBar p)

def source : Track p F := ⟨sumTrace X w, S, s.degree⟩

variable (r) in
def restricted : Chorus (QpBar p) (AbsGal K) I :=
  ⟨fun i => (X i).galRes r,w⟩

variable (ok : ∀ i, (X i).TraceOK)
include ok

lemma link : (source s X w).Feeds (listen (restricted r X w)) ∧
    (listen (restricted r X w)).Feeds (source s X w) := by
  let a := source s X w
  let b := listen (restricted r X w)
  have glue : ∀ᶠ v in b.test cofinite, a.f (v.restrict r.base) = b.f v := by
    rw [Track.test_cofinite]
    change ∀ᶠ v in degreeOne K, _=_
    filter_upwards [eventually_all.mpr fun i => (ok i).finitelyRamified.eventually_aFrobTrace_galRes r]
      with v hv
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (w i * ·) (hv i).1.symm
  rw [Track.test_iff] at glue
  have ext := Track.flush (eventually_degreeOne_iff.mp s.extends_at)
  change a.Feeds b ∧ b.Feeds a
  constructor <;> apply Track.feeds_of_copy <;> rw [Track.test_iff]
  · filter_upwards [glue,ext] with q g e v hv rfl
    refine ⟨_,?_,v.p_restrict r.base,g v hv rfl⟩
    exact (e _ (v.p_restrict _) (FinPlace.degreeOne_restrict r.base hv).1).mpr
      ⟨v,rfl,hv⟩
  · filter_upwards [glue,ext] with q g e u hu rfl
    obtain ⟨v,rfl,v1⟩ := (e u rfl (a.degree u hu)).mp hu
    exact ⟨v,v1,(v.p_restrict _).symm,(g v v1 (v.p_restrict _).symm).symm⟩

include s in
theorem criterion [PeriodRings] [FeeFacts] [Detection] [Recovery] :
    Criterion r X w S := by
  let a := source s X w
  let c := restricted r X w
  have hc : ∀ i, (c.V i).TraceOK := fun i => (ok i).galRes r
  obtain ⟨J,_,z,b⟩ := breakdown c hc
  have lk : a.Feeds (listen c) ∧ (listen c).Feeds a := link s X w ok
  have sg (W) (simple : W.Simple) (n : entry c W ≠ 0) : Signal a W :=
    lk.1.signal (detect hc W simple n)
  rw [b.listen_eq] at lk
  have nz (j) : entry c (z.V j) ≠ 0 := by rw [b.weight]; exact b.ne _
  have pos : HeightCondition a.f (a.test primeDensity) → Supported r X w := by
    intro height W hw n
    refine ⟨(sg W hw n).geom height,?_⟩
    obtain ⟨j,e⟩ := b.cover W hw n
    change IsAlgebraic ℚ (entry c W)
    rw [entry_congr c e,b.weight]
    exact recover b.toClear (fun i => (sg _ (b.simple i) (nz i)).geom height)
      (lk.1.height primeDensity_le_cofinite height) j
  have back : Supported r X w → HeightCondition a.f (a.test cofinite) := by
    intro h
    apply lk.2.height le_rfl
    apply chorus_height b.toClear
    · exact fun j => (h _ (b.simple j) (nz j)).1
    · intro j
      rw [← b.weight]
      exact (h _ (b.simple j) (nz j)).2
  constructor
  · change HeightCondition a.f (primeDensityPlaces F ⊓ 𝓟 a.S) ↔ _
    rw [←Track.test_density]
    exact ⟨pos,fun h => (back h).mono a.thin⟩
  · change HeightCondition a.f (cofinite ⊓ 𝓟 a.S) ↔ _
    rw [←Track.test_cofinite]
    exact ⟨fun h => pos (h.mono a.thin),back⟩
  · intro W hw n
    exact (sg W hw n).far

omit ok in
theorem traces [PeriodRings] [FeeFacts] [Detection] [Recovery] :
    WeightedTraces := by
  intro _ _ _ _ _ _ _ _ r _ _ X w cont finite ss S s
  exact criterion s X w fun i => ⟨cont i,finite i,ss i⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
