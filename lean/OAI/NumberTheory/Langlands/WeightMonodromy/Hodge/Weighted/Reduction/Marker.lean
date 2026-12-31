module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Rational
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Signed
public import OAI.ArithmeticGeometry.Langlands.MarkerAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.TraceInduction
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Marker induction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open ArithmeticGeometry.Langlands Langlands

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

open Langlands.FRep

private lemma schur {k G : Type} [Field k] [Group G] (X : FRep k G)
    (s : X.Semisimple) (d : X.homDim X = 1) : X.Simple := by
  have pos : 0 < X.dim := by
    by_contra! h
    have i := X.iso_zero_iff.mpr (Nat.eq_zero_of_le_zero h)
    simp [i.homDim i] at d
  have nt : Nontrivial X := Module.nontrivial_of_finrank_pos pos
  refine simple_of_span_range pos (top_unique fun p _ => ?_)
  have ne : (1 : X.Hom X) ≠ 0 := by
    intro e
    obtain ⟨x,n⟩ := exists_ne (0 : X)
    exact n (DFunLike.congr_fun e x)
  have comm (f : X.Hom X) (x) : f (p x) = p (f x) := by
    obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ ne).mp d f
    exact (p.map_smul a x).symm
  obtain ⟨a,rfl⟩ := s.density p comm
  exact X.alg_mem_span _

variable {e : ClosureHom ℚ F} {χ : AbsGal F →* QpBar p}
  {I : Type} [Fintype I] {c : Chorus (QpBar p) (AbsGal F) I}

private lemma back [PeriodRings] [GeoAPI] [IndGeomAPI]
    {X : FRep (QpBar p) (AbsGal F)} {a : Track p F}
    (openL : (line χ).OpenKer) (g : (line χ).Geometric) (sq : χ^2 = 1)
    (s : Signal a ((X.twist χ).galInd e)) : Signal a X := by
  have pull := ((X.twist χ).geometric_galInd_iff e).mp
  have t := s.transfer pull (fun h => ((pull h).effective_galInd_iff e).mp)
  have i : ((X.twist χ).tensor (line χ)).Iso X := by
    have v := (X.twist χ).tensor_line χ
    simpa [twist_twist,← pow_two,sq,twist_one] using v
  refine Signal.embeds (t.transfer (fun h => h.tensor g) ?_) i.symm.embeds
  intro h r τ j
  rw [h.ht_tensor g,openL.ht_eq,Multiset.mem_bind]
  rintro ⟨x,hx,hj⟩
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hj
  simpa [Multiset.eq_of_mem_replicate hy] using r τ x hx

private def lift (e : ClosureHom ℚ F) (c : Chorus (QpBar p) (AbsGal F) I)
    (χ : AbsGal F →* QpBar p) : Chorus (QpBar p) (AbsGal ℚ) I :=
  ⟨fun i => ((c.V i).twist χ).galInd e,c.a⟩

private lemma mix_sum (a : Track p F) (q : Nat.Primes) (r : FinPlace F → QpBar p)
    (hr : ∀ v, r v = 1 ∨ r v = -1) (s : Finset (FinPlace F))
    (hs : ∀ v ∈ s, v ∈ a.S ∧ v.p = q)
    {n} (le : s.card ≤ n) :
    a.Mix q n (∑ v ∈ s, r v * a.f v) := by
  classical
  induction s using Finset.induction generalizing n with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert v s h ih =>
    rw [Finset.card_insert_of_notMem h] at le
    obtain _|n := n
    · omega
    obtain ⟨mem,hp⟩ := hs v (by simp)
    rw [Finset.sum_insert h]
    exact .step v mem hp _ (hr v) (ih (fun w hw => hs w (by simp [hw])) (by omega))

private lemma feeds [IndFrobAPI]
    (h : ∀ i, ((c.V i).twist χ).FinitelyRamified) (sq : χ^2 = 1) :
    (listen c).Feeds (listen (lift e c χ)) := by
  refine ⟨e.base.degree,?_⟩
  rw [Track.test_cofinite]
  refine Eventually.filter_mono inf_le_left ?_
  filter_upwards [eventually_all.mpr (fun i => eventually_aFrobTrace_galInd (h i) e)] with v hv
  have eq : (listen (lift e c χ)).f v =
      ∑ w ∈ v.overOne e.base, χ w.aFrob * (listen c).f w := by
    change (∑ i, c.a i * (((c.V i).twist χ).galInd e).aFrobTrace v) = _
    simp_rw [hv,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [aFrobTrace,listen,Track.all,Chorus.char,Finset.mul_sum,mul_left_comm]
  rw [eq]
  refine mix_sum _ _ (fun w => χ w.aFrob) ?_ _ ?_
    ((Finset.card_filter_le ..).trans (v.card_over_le _))
  · intro w
    exact sq_eq_one_iff.mp (DFunLike.congr_fun sq w.aFrob)
  · intro w hw
    have hp : w.p = v.p := by
      rw [← (w.mem_over ..).mp (Finset.mem_filter.mp hw).1,FinPlace.p_restrict]
    exact ⟨show w.q = _ by rw [FinPlace.q_of_mem_overOne hw,v.q_rat,hp],hp⟩

theorem marker [PeriodRings] [GeoAPI] [IndGeomAPI] [IndFrobAPI] [MarkerAPI]
    [FeeFacts] [CoreTheorem] [FarTheorem]
    (artin : ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)}, X.OpenKer → X.Geometric) :
    Detection := by
  constructor
  intro F _ _ p _ I _ c hc i W iw
  let e := ClosureHom.of (algebraMap ℚ F)
  have fin : ∀ X ∈ Set.range c.V, X.FinitelyRamified := by
    rintro _ ⟨j,rfl⟩
    exact hc.fin j
  obtain ⟨χ,op,sq,mark⟩ := MarkerAPI.exists_marker e (Set.finite_range c.V) fin
  have openL : (line χ).OpenKer := openKer_one.twist _ op
  have g := artin openL
  have ok (j) : ((c.V j).twist χ).TraceOK :=
    ⟨((hc.cont j).tensor g.isContinuous).of_embeds ((c.V j).tensor_line χ).symm.embeds,
      ((hc.fin j).tensor g.finitelyRamified).of_embeds ((c.V j).tensor_line χ).symm.embeds,
      ((hc.simple j).twist χ).semisimple⟩
  let z := lift e c χ
  have clean (j) : (z.V j).TraceOK := (ok j).galInd e
  have m (j k) : (z.V j).homDim (z.V k) = (c.V j).homDim (c.V k) :=
    mark _ (Set.mem_range_self j) _ (Set.mem_range_self k)
  have simple (j) : (z.V j).Simple :=
    schur _ (clean j).semisimple (by rw [m,(hc.simple j).homDim_self])
  have clear : Clear z := by
    refine ⟨fun j => (clean j).isContinuous,fun j => (clean j).finitelyRamified,simple,?_,hc.ne⟩
    intro j k ne
    rw [← (simple j).homDim_pos_iff (simple k),m,(hc.simple j).homDim_pos_iff (hc.simple k)]
    exact hc.distinct ne
  have feed : (listen c).Feeds (listen z) := feeds (fun j => (ok j).finitelyRamified) sq
  have pull := back openL g sq (feed.signal (rational clear i))
  exact pull.embeds iw.embeds

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
