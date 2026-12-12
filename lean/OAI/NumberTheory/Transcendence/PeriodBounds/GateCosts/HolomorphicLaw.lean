module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeterPrices

/-!
# The holomorphic meter law

Use UL.exists_limC_mem on a modest hull.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology CuspComparison
open scoped Alphabet unitInterval

section
namespace Cart

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy]
  {X : Track F} {c : Cart 0 X}

local notation "Raw" => Dome F.C F.Bin
local notation "u" => (F.u : Filter F.J)

open Reel SurfaceEnergy
local instance (F : ThermalInput) : Fact (0 < F.ratio) := ⟨F.ratio_pos⟩

def LoopLoad (c : Cart 0 X) (x : ∀ j, C(Circle, Raw (X j)))
    (p : Circle → F.room c.reel) : Prop :=
  ∀ ⦃s : F.J → Circle⦄ ⦃t⦄, Tendsto s u (𝓝 t) → c.Load (fun j => x j (s j)) (p t)

private lemma put_iso (c : Cart 0 X) : Isometry (put (X := F.sea.Lake) c.birth) :=
  Isometry.of_dist_eq fun _ _ => by simp [shrink]

lemma LoopLoad.center {x} {p} (h : c.LoopLoad x p) :
    ∃ hp : Continuous p, c.Load (fun j => wCenter (x j)) (wCenter ⟨p,hp⟩) := by
  have m t : ∃ a, put c.birth a = p t :=
    let ⟨_,a,_,e⟩ := h (t := t) tendsto_const_nhds; ⟨a,e⟩
  choose a ha using m
  let y j : C(Circle, Raw (c.Port.obj j).val) :=
    ⟨_,(isometry_run (c.board j)).continuous.comp (x j).continuous⟩
  have l : F.sea.LimC (fun j => y j) a := by
    intro s t ht
    obtain ⟨_,b,l,k⟩ := h ht
    rw [show a t = b from (put_iso c).injective ((ha t).trans k.symm)]
    exact l
  have ca : Continuous a := UL.LimC.continuous (g := a)
    (f := fun j t => Zoom.mk (y j t)) l
  refine ⟨((put_iso c).continuous.comp ca).congr ha, ?_⟩
  rw [← (wMap_put c.birth).map ⟨a,ca⟩ _ ha]
  refine ⟨c.birth,_, (WireLimit.LimC.wCenter (v := ⟨a,ca⟩) l).congr ?_, rfl⟩
  exact .of_forall fun j => ((PreservesInterpolation.wMap_run _).map (x j) (y j) (fun _ => rfl)).symm

-- As in WireLimit.exists_limC but with subset constraints.
lemma lift_loop (S : ∀ j, Set (Raw (X j))) (hs : ∀ j, Geoconvex (S j))
    (p : C(Circle, F.room c.reel))
    (h : ∀ t, Up c (p t) fun j x => x ∈ S j) :
    ∃ x, c.LoopLoad x p ∧ ∀ᶠ j in u, ∀ t, x j t ∈ S j := by
  let T j : Set (F.sea.Stage j c.Port) :=
    {a | run (invG (c.board j)) a.val ∈ S j}
  have ht j : Geoconvex (T j) := by
    rintro ⟨a⟩ ha ⟨b⟩ hb t
    rw [← Zoom.mk_chord]
    change run (X := Raw) (invG (c.board j)) (chord a b t) ∈ S j
    erw [(isometry_run _).map_chord]
    exact hs j ha hb _
  have m t : ∃ a : F.sea.Lake c.Port, put c.birth a = p t ∧ a ∈ UL.limSet T := by
    obtain ⟨x,⟨_,a,l,e⟩,k⟩ := h t
    refine ⟨a,e,fun j => Zoom.mk (run (X := Raw) (c.board j) (x j)),l,k.mono fun j kj => ?_⟩
    change run (invG (c.board j)) (run (c.board j) (x j)) ∈ S j
    rw [run_inv]
    exact kj
  choose a e ta using m
  have ca : Continuous a := (put_iso c).isEmbedding.continuous_iff.mpr
    (p.continuous.congr fun t => (e t).symm)
  obtain ⟨b,l,k⟩ := UL.exists_limC_mem (.of_forall ht) ⟨a,ca⟩ ta
  let y j : C(Circle, Raw (c.Port.obj j).val) :=
    ⟨_,Zoom.continuous_val.comp (b j).continuous⟩
  have l' : F.sea.LimC (fun j => y j) a := l
  refine ⟨fun j => ⟨_,(isometry_run (invG (c.board j))).continuous.comp (y j).continuous⟩,?_,k⟩
  intro s t st
  exact ⟨c.birth,a t,(l' st).congr (.of_forall fun j => (run_inv' (c.board j) (y j (s j))).symm),e t⟩

lemma Load.also {p x} (l : c.Load x p) {y}
    (h : Tendsto (fun j => Dist.dist (x j) (y j)) u (𝓝 0)) : c.Load y p := by
  obtain ⟨_,a,l,rfl⟩ := l
  refine ⟨c.birth,a,l.congr_dist ?_,rfl⟩
  change Tendsto (fun i => F.ratio * Dist.dist (run (c.board i) (x i)) (run (c.board i) (y i))) _ _
  simpa only [dist_run,mul_zero] using h.const_mul F.ratio

lemma Load.chord {p x} (l : c.Load x p) {q y} (k : c.Load y q) (t : I) :
    c.Load (fun j => chord (x j) (y j) t) (chord p q t) :=
  (ThermalInput.Paint.chord l k tendsto_const_nhds).congr
    (.of_forall fun _ => ((isometry_run _).map_chord ..).symm)

lemma Load.transit {p x} (l : c.Load x p) {Y : Track F} {d : Cart 0 Y}
    {q g} (h : Transit c d g p q) : d.Load (fun j => run (g j) (x j)) q := by
  obtain ⟨a,ha,rfl⟩ := h
  apply (ThermalInput.Paint.perform l c.birth d.birth a).congr
  exact .of_forall fun _ => by rw [ha,run_seq,run_inv,run_seq]

end Cart
end

open scoped Matrix.Norms.L2Operator
local notation "D" => Metric.closedBall (0:ℂ) 1

open MeasureTheory

lemma waves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ThermalInput) {X Q : Type} [Fintype Q] [DecidableEq Q] {S : Set E}
    (p : E → X → Q → ℂ) (hp : ∀ x q, AnalyticOnNhd ℂ (fun z => p z x q) S) :
    let g := fun z x => wave (fun q => F.k * p z x q)
    ContinuousOn g S ∧ ∀ x i j, AnalyticOnNhd ℂ (fun z => (g z x).val i j) (interior S) := by
  intro g
  have gh x i j : AnalyticOnNhd ℂ (fun z => (g z x).val i j) S := by
    simp only [g,wave_val,Matrix.diagonal_apply]
    split_ifs
    · exact (analyticOnNhd_const.mul (hp x i)).cexp
    · exact analyticOnNhd_const
  refine ⟨continuousOn_pi.mpr (fun x => Units.isOpenEmbedding_val.isInducing.continuousOn_iff.mpr ?_),
    fun x i j => (gh x i j).mono interior_subset⟩
  exact AnalyticOnNhd.continuousOn (fun z hz => Leakage.analyticAt_l2.mpr
    (fun i j => gh x i j z hz))

lemma compare_loop {M N : Type*} [MetricSpace M] [MetricSpace N] [WSpace M] [WSpace N]
    {j : M → N} (w : WMap j) (a : C(Circle,M)) (v : ℂ → N → N)
    (step : ∀ b : C(Circle,N), (∀ z, b z = j (a z)) →
      ∃ q : C(Circle,N), wCenter q = v 0 (wCenter b) ∧ ∀ z : Circle, q z = v z (b z)) :
    dist (v 0 (j (wCenter a))) (j (wCenter a)) ≤
      ∫ z : Circle, dist (v z (j (a z))) (j (a z)) ∂OAI.Analysis.Harmonic.circleMeasure := by
  let b : C(Circle,N) := ⟨_,w.continuous.comp a.continuous⟩
  obtain ⟨q,k,t⟩ := step b (fun _ => rfl)
  have m := dist_wCenter_le q b
  simp only [k,t,← w.map a b (fun _ => rfl)] at m
  exact m

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy]
  {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] [Nonempty Q]

section
variable [Nonempty X]
  {n : ℕ} {A : Set (Dome F.C F.Bin (F.page n (X × Q)))} {r : ℝ}

local notation "Y" => Dome F.C F.Bin (F.page n (X × Q))

lemma Modest.loop (m : Modest A r) (k : Keeps A)
    {g : ℂ → X → ComplexGL Q} (gc : ContinuousOn g D)
    (gh : ∀ x i j, AnalyticOnNhd ℂ (fun z => (g z x).val i j) (interior D))
    (a : C(Circle,Y)) (h : ∀ z, a z ∈ A) :
    ∃ b : C(Circle,Y), wCenter b = travel (g 0) (wCenter a) ∧
      ∀ z : Circle, b z = travel (g z) (a z) := by
  -- As in Hydro.disk_action
  have d := m.wholo (wholo_fill a) (fun _ => k.fill h) gc gh
  let b : C(Circle,Y) :=
    ⟨_,d.continuousOn.comp_continuous continuous_subtype_val circle_closed⟩
  exact ⟨b,by
    simpa using d.center id ⟨continuousOn_id,differentiableOn_id⟩
      (Set.mapsTo_id _) b (fun _ => rfl),by
    intro z
    change travel (g z) (fill a z) = travel (g z) (a z)
    simp⟩

local notation "f" => (F.u : Filter F.J)

lemma Modest.travel_small (m : Modest A r) (a : F.J → Y)
    (h : ∀ᶠ j in f, a j ∈ A)
    {g : X → ComplexGL Q} {v : F.J → X → ComplexGL Q} (gv : Tendsto v f (𝓝 g)) :
    Tendsto (fun j => dist (travel g (a j)) (travel (v j) (a j))) f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨U,t,b⟩ := m.strong g (ε/2) (half_pos he)
  rw [nhdsWithin_univ] at t
  filter_upwards [h, gv.eventually t] with j aj vj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm]
  exact lt_of_le_of_lt ((b (fun _ => v j) (fun _ => vj)).2 _ aj) (half_lt_self he)

lemma loop_up (m : Modest A r) (k : Keeps A)
    {g : ℂ → X → ComplexGL Q} (gc : ContinuousOn g D)
    (gh : ∀ x i j, AnalyticOnNhd ℂ (fun z => (g z x).val i j) (interior D))
    {c : RegisterList F 0 n (X × Q)}
    {v : (X → ComplexGL Q) → F.room c.reel → F.room c.reel}
    (t : ∀ w p, Transit c c (fun _ => ride F n (block w)) p (v w p))
    (p : C(Circle, F.room c.reel))
    (h : ∀ z, Up c (p z) fun _ a => a ∈ A) :
    ∃ q : C(Circle, F.room c.reel), wCenter q = v (g 0) (wCenter p) ∧
      ∀ z : Circle, q z = v (g z) (p z) := by
  obtain ⟨a,l,ha⟩ := Cart.lift_loop (fun _ => A) (fun _ _ x _ => k.convex _ x _) p h
  have : Nonempty C(Circle,Y) := ⟨a (ha.exists.choose)⟩
  obtain ⟨b,hb⟩ := (ha.mono fun _ => m.loop k gc gh _).choice
  have bl : c.LoopLoad b (fun z : Circle => v (g z) (p z)) := by
    intro s z st
    refine ((l st).transit (t (g z) _)).also ?_
    apply (m.travel_small (fun j => a j (s j)) (ha.mono fun _ h => h _)
      ((gc.comp_continuous continuous_subtype_val circle_closed).continuousAt.tendsto.comp st)).congr'
    filter_upwards [hb] with j bj
    rw [bj.2]
    rfl
  obtain ⟨_,pa⟩ := l.center
  obtain ⟨cv,qb⟩ := bl.center
  refine ⟨⟨_,cv⟩,?_,fun _ => rfl⟩
  exact ThermalInput.Paint.unique qb (ThermalInput.Paint.congr (pa.transit (t (g 0) _))
    (hb.mono fun _ e => congrArg _ e.1.symm))

end

variable (F) [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [Alphabet X] [F.Admit Q]

abbrev globe := (black F 0 X).join (white F 0 Q)
abbrev twirl (g : X → ComplexGL Q) := (lens F 0 X Q).act (drive F 0 g)

local notation "G" => globe (X := X) (Q := Q) F

lemma transit_twirl [PreservesMeans] [F.MatchedTemperature] (g : X → ComplexGL Q) (p) :
    Transit G G (fun _ => ride F 0 (block g)) p (twirl F g p) := by
  have t p : Transit (lens F 0 X Q) G (fun _ => F.zipG 0 X Q) p p := .turn ..
  refine ((t p).symm.trans ((Transit.act ((liftedGateBounds ..).usable 0) p).trans (t _))).same ?_
  intro
  rw [Panel.drive_glide]
  rw [Circuit.seq_assoc, inv_seq_self_cancel,Circuit.seq_assoc,inv_seq_self,seq_id]

local notation "H" l:arg u:arg => hull (duoSet F 0 X Q (max |l| |u|))
variable [OldUnits] {S : Type}

omit [DecidableEq X] [DecidableEq Q] in
lemma chord_up {l u : ℝ} (h : l ≤ u) (f g : X → S) (t : I) :
    Up G (seat F (chord (reread F.A l u f) (reread F.A l u g) t) Q u)
      (fun _ a => a ∈ H l u) := by
  have k (f : X → S) :
      Up G (seat F (reread F.A l u f) Q u) (fun _ a => a ∈ H l u) := by
    obtain ⟨x,a,j⟩ := chair_tap F h f 0
    exact ⟨_, (a.pair ((scale F Q).snow 0 u).2).turn (fun _ => F.zipG 0 X Q),
      j.mono fun _ b => subset_hull ⟨l,u,_,le_max_left .., le_max_right .., b,rfl⟩⟩
  obtain ⟨_,a,b⟩ := k f
  obtain ⟨_,d,e⟩ := k g
  have i := chord_seat F (reread F.A l u f) (reread F.A l u g) u u t (Q := Q)
  rw [show (1-(t:ℝ))*u+t*u = u by ring] at i
  rw [← i]
  exact ⟨_, a.chord d t, b.and e |>.mono fun _ p =>
    (keeps_hull _).convex _ p.1 _ p.2 _⟩

lemma charge_hol [PreservesMeans] [F.MatchedTemperature] {l u : ℝ} (h : l ≤ u)
    (a : C(Circle,F.A X))
    (ha : ∀ z, ∃ (f g : X → S) (t : I), a z = chord (reread F.A l u f) (reread F.A l u g) t)
    (p : ℂ → X → Q → ℂ)
    (hp : ∀ x q, AnalyticOnNhd ℂ (fun z => p z x q) D) :
    charge F u (wCenter a) (p 0) ≤ ∫ z : Circle, charge F u (a z) (p z) ∂OAI.Analysis.Harmonic.circleMeasure := by
  simp only [charge_zero_stage]
  apply compare_loop (wMap_seat F X Q u) a (fun z => twirl F fun x => wave fun q => F.k*p z x q)
  intro b hb
  obtain ⟨gc,gh⟩ := waves F p hp
  apply loop_up (duoModest F 0 (max |l| |u|)).hull (keeps_hull _) gc gh (transit_twirl F)
  intro z
  obtain ⟨_,_,_,e⟩ := ha z
  rw [hb,e]
  exact chord_up F h ..

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
