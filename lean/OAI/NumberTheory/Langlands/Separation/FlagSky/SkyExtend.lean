module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyExact
import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyLaw
import OAI.NumberTheory.Langlands.ArrayScale
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Passing finite-test Gaussian conclusions to a reindexing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

section

open ProbabilityTheory MeasureTheory Filter

universe u

private def NormalSeq (A : ℕ → Stage) :=
  ∀ N t, ∀ ε > 0, ∀ᶠ L in atTop, ∀ j : ℕ, NormalAt (A j).C N t L ε

private theorem of_meso (hn : NormalAPI.{u}) {A : ℕ → Stage.{u}}
    (meso : Mesoscopic A) : NormalSeq A := by
  obtain ⟨γ,hg,H,c,hm⟩ := meso
  let P : ClassPred.{u} := fun C _ _ _ _ =>
    ∀ m t L ε, (∀ j : ℕ, MesoAt (A j).C γ H c m t L ε) → MesoAt C γ H c m t L ε
  have h : UniformMeso P := by
    refine ⟨γ,hg,H,c,fun m hp t ε he => ?_⟩
    filter_upwards [hm m hp t ε he] with L hL C _ _ _ _ hc
    exact hc _ _ _ _ hL
  intro N t ε he
  filter_upwards [hn.2 P h N t ε he] with L hL j
  exact hL _ fun _ _ _ _ h => h j

private theorem rescale {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    {L N : ℕ} {ε : ℝ} {s} {E : C} {F : WordFamily L E}
    (h : GoodFlags N ε s F) (e : 0 < len C E)
    (scl : ∀ r > 0, ∃ f : AF C C, f.Scales r) :
    ∃ D : C, ∃ G : WordFamily L D, len C D = 1 ∧ GoodFlags N ε s G := by
  obtain ⟨f,hf⟩ := scl _ (inv_pos.mpr e)
  have e' (n : ℕ) : 0 < (hf.arrayHom (Words L n) E).scale := by simpa using e
  let G : WordFamily L (f E) := fun n => hf.array (F n)
  have fr (n m) : front G n m = hf.array (front F n m) := (hf.array_tile _ _).symm
  have bk (n m) : back G n m = hf.array (back F n m) := (hf.array_tile _ _).symm
  refine ⟨_,G,(hf.len_mul E).trans (inv_mul_cancel₀ e.ne'), {
    bounded n := (h.bounded n).mapScore _
    law n hn := by
      simpa [G, AF.Scales.array, RankHom.nlaw_mapScore _ (e' n)] using h.law n hn
    moment n hn := by
      simpa [G, AF.Scales.array, RankHom.nd2_mapScore_zero _ (e' n)] using h.moment n hn
    motion n hn g hg := by
      unfold G
      rw [← hf.array_act]
      simpa [AF.Scales.array, RankHom.nd2_mapScore _ (e' n)] using h.motion n hn g hg
    pair n m hnm := by
      rw [fr,bk]; unfold AF.Scales.array
      rw [RankHom.npairLaw_mapScore _ (e' _)]
      exact h.pair n m hnm
    add n m hnm := by
      rw [fr,bk]; unfold G AF.Scales.array
      rw [← RankHom.mapScore_add, RankHom.nd2_mapScore _ (e' _)]
      exact h.add n m hnm
  }⟩

private abbrev Test (A : ℕ → Stage) := ∀ j n, Gate (A j).L n

variable {A : ℕ → Stage} {V : UFrame ℕ}

private def Approaches {I : Type} [Weather I] (j : (skyU I).Reindex V)
    (x : ∀ i, Sample (A (j i))) : Prop :=
  ∀ N, ∀ ε > 0, ∀ g : Test A, ∀ᶠ i in (skyU I).f,
    GoodFlags N ε (fun n => {g (j i) n}) (x i).F

private theorem samples (normal : NormalSeq A) (scl : Rescalings A)
    (lim : Tendsto (fun j => (A j).L) V.f atTop) :
    ∃ (I : Type) (_ : Weather I) (j : (skyU I).Reindex V)
      (x : ∀ i, Sample (A (j i))), (∀ i, len _ (x i).E = 1) ∧ Approaches j x := by
  classical
  let R := ℕ × Finset (Test A)
  let tab (r : R) (j n : ℕ) := r.2.image (fun g => g j n)
  obtain ⟨s,-,hs,hs0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have get (r : R) (j : ℕ) : ∃ y : Sample (A j), len _ y.E = 1 ∧
      (NormalAt (A j).C r.1 r.2.card (A j).L (s r.1) →
        GoodFlags r.1 (s r.1) (tab r j) y.F) := by
    by_cases h : NormalAt (A j).C r.1 r.2.card (A j).L (s r.1)
    · obtain ⟨_,_,e,g⟩ := h (tab r j) (fun _ => Finset.card_image_le)
      obtain ⟨D,G,d,hG⟩ := rescale g e (scl j)
      exact ⟨⟨D,G,hG.bounded⟩,d, fun _ => hG⟩
    · obtain ⟨_,a⟩ := (normal 0 0 1 one_pos).exists
      obtain ⟨_,_,e,g⟩ := a j (fun _ => ∅) (by simp)
      obtain ⟨D,_,d,_⟩ := rescale g e (scl j)
      exact ⟨⟨D, fun _ => 0, fun _ => Score.bounded_zero⟩,d, fun h' => (h h').elim⟩
  choose y len1 good using get
  have : V.CI := ⟨_,lim⟩
  let W : UFrame R := ⟨Ultrafilter.of atTop⟩
  let j := W.prodSnd V
  let : Weather (R × ℕ) := ⟨W.prod V, j.ci⟩
  refine ⟨_,this,j,fun i => y i.1 i.2, fun _ => len1 _ _, ?_⟩
  intro N ε he g
  apply (UFrame.eventually_prod W).2
  apply Ultrafilter.of_le
  obtain ⟨K,hK⟩ := (hs0.eventually_le_const he).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop ((max K N, {g}) : R)] with r hr
  have hN : N ≤ r.1 := (le_max_right ..).trans hr.1
  have he' := hK r.1 ((le_max_left ..).trans hr.1)
  filter_upwards [lim.eventually (normal r.1 r.2.card _ (hs r.1))] with k hk
  have ok := good r k (hk k)
  exact {
    bounded := ok.bounded
    law n hn := (ok.law n (hn.trans hN)).trans he'
    moment n hn := (ok.moment n (hn.trans hN)).trans he'
    motion n hn f hf :=
      (ok.motion n (hn.trans hN) f (Finset.mem_image.mpr
        ⟨g,hr.2 (Finset.mem_singleton_self g),(Finset.mem_singleton.mp hf).symm⟩)).trans he'
    pair n m hn := (ok.pair n m (hn.trans hN)).trans he'
    add n m hn := (ok.add n m (hn.trans hN)).trans he'
  }

variable {I : Type} [Weather I]

private theorem law_eq {T : Type} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    {μ ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d : I → ℝ}
    (t : Tendsto d (skyU I).f (𝓝 (levyProkhorovDist μ ν)))
    (h : ∀ ε > 0, ∀ᶠ i in (skyU I).f, d i ≤ ε) :
    μ = ν := by
  let a : LevyProkhorov (ProbabilityMeasure T) := .ofMeasure ⟨μ,inferInstance⟩
  let b : LevyProkhorov (ProbabilityMeasure T) := .ofMeasure ⟨ν,inferInstance⟩
  have e : a = b := by
    by_contra hh
    obtain ⟨ε,hε,hε'⟩ := exists_between (dist_pos.mpr hh)
    obtain ⟨_,lt,le⟩ := ((t.eventually_const_lt hε').and (h ε hε)).exists
    exact lt.not_ge le
  exact congrArg (fun z => (z.toMeasure : Measure T)) e

private theorem pure_limit {j : (skyU I).Reindex V} {x : ∀ i, Sample (A (j i))}
    (len1 : ∀ i, len _ (x i).E = 1) (app : Approaches j x) :
    PureExists A V := by
  let h : Obj (A ∘ j) := ⟨fun i => (x i).E,.of_forall fun i => (len1 i).symm ▸ one_pos⟩
  let F (n) : WSeq h n := fun i => (x i).F n
  have this (n) : ∃ X : Flag h n, Pass (F n) X := by
    have b : ∀ᶠ i in (skyU I).f, (F n i).nd2 0 ^ 2 ≤ n + 1 := by
      filter_upwards [app n 1 one_pos 1] with i hi
      rw [add_comm]
      exact sub_le_iff_le_add.mp (abs_le.mp (hi.moment n le_rfl)).2
    obtain ⟨X,hX,_⟩ := pass_some (X:=h.slot n) (f:=F n) (fun i => ((x i).bounded n).l2) _ b
    exact ⟨X,hX⟩
  choose X p using this
  have fix {n} (g : ∀ k, Gate (A k).L n) :
      act (fun i => g (j i)) (X n) = X n := by
    let g' : Test A := fun k => Function.update (fun _ => 1) n (g k)
    refine ((p n).eq ((p n).gates (fun i => g (j i))) (fun ε he => ?_)).symm
    filter_upwards [app n ε he g'] with i hi
    exact hi.motion n le_rfl _ (Finset.mem_singleton.mpr (Function.update_self ..).symm)
  have law (n) : (X n).law = gaussianReal 0 n :=
    law_eq ((p n).levy _) fun ε he => (app n ε he 1).mono fun _ hi => hi.law n le_rfl
  refine ⟨I, inferInstance, j, h, X, len1, law, fun n => (p n).tgt, fix, ?_, ?_⟩
  · intro n k σ e
    have hf : act (fun i => shuffles _ n σ) (X n) = X n := fix (fun _ => shuffles _ n σ)
    rw [← up_trans _ _ (p n).tgt, ← act_shuffles _ (p n).tgt, hf]
  · intro n m k e
    dsimp only
    rw [← up_trans _ _ (p n).tgt, ← up_trans _ _ (p m).tgt,
      law_up, law_up, law_up, law_up, law, law, ← up_add]
    have pl := (p n).up_slots (Fin.castAddEmb m)
    have pr := (p m).up_slots (Fin.natAddEmb n)
    constructor
    · congr 1
      refine (pl.add pr).eq (p _) (fun ε he => ?_)
      filter_upwards [app (n+m) ε he 1] with i hi
      have ok := hi.add n m le_rfl
      rw [front_eq, back_eq] at ok
      exact ok
    · simp only [up]
      rw [RankHom.pairLaw_mapScore, Arrow.lift_scale,
        ENNReal.ofReal_one, one_smul]
      refine law_eq (pl.pair_levy pr _) fun ε he => ?_
      filter_upwards [app (n+m) ε he 1] with i hi
      have ok := hi.pair n m le_rfl
      rw [front_eq, back_eq] at ok
      exact ok

private theorem of_normal (h : NormalSeq A) (scl : Rescalings A)
    (lim : Tendsto (fun j => (A j).L) V.f atTop) : PureExists A V := by
  obtain ⟨_,_,_,_,len1,app⟩ := samples h scl lim
  exact pure_limit len1 app

end

open Filter

universe v

theorem extend_normal (hn : NormalAPI.{v}) {A : ℕ → Stage.{v}} {V : UFrame ℕ}
    (h : Mesoscopic A ∨ ∀ j, Separating (A j).C)
    (scl : Rescalings A) (lim : Tendsto (fun j => (A j).L) V.f atTop) :
    PureExists A V := by
  refine of_normal ?_ scl lim
  rcases h with h|h
  · exact of_meso hn h
  · intro N t ε he
    filter_upwards [hn.1 N t ε he] with L hL j using hL _ (h j)

end OAI.NumberTheory.Langlands.Separation.FlagSky
