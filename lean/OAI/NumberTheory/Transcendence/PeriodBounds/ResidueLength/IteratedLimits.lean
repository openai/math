module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FixedRecentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.LimitRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.WireSystem
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CircleApproximation

/-!
# Washing out two layers of limits

For *Arithmetic estimates* H4c realization. Pull representatives in replica spaces down
to Dome. Two filters: replica exponent (`atTop`) and cold bath (`F.u`).
Builds on MetricCompletion.Model and MetricCompletion.RepresentsStage. In particular an entire tail of
replica exponents works for any finite set of tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel Topology

lemma twin_tendsto {α β γ ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ} {a : α} {b : β} {l : Filter ι} {x : ι → α}
    {y : ι → β} (h : Continuous (fun p : α × β => f p.1 p.2))
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => f (x i) (y i)) l (𝓝 (f a b)) :=
  (h.tendsto _).comp (hx.prodMk_nhds hy)

namespace WireLimit
open SurfaceEnergy

variable {ι : Type} {R : ι → Type 1} [∀ i, GateSystem (R i)]
variable {D : WireLimit R} [UL.Free D.U]
  [∀ i A, Space (D.X i A)] [∀ i A, WSpace (D.X i A)]

lemma shade_lim {B : D.Reg} {α : Type*}
    (r : CircleInterpolant α) {x : ∀ i, α → D.X i (B.obj i)} {a : α → D.Lake B}
    (h : ∀ t, D.Lim (fun i => x i t) (a t)) :
    D.Lim (fun i => r.shade (x i)) (r.shade a) := by
  have : ∀ i, Fact (0 < (D.c i : ℝ)) := fun i => ⟨D.c_pos i⟩
  exact UL.Lim.congr (r.shade_lim h) (Eventually.of_forall fun i =>
    (r.map_shade Zoom.wMap_mk (r := D.c i) (fun _ _ => rfl) _).symm)

variable [∀ i, Coherent (R i)] [∀ i, Nice (D.X i)] [∀ i, PreservesInterpolation (D.X i)]

lemma shade_portray {B : Reel D.Reg} {α : Type*} {n : ℕ}
    (r : CircleInterpolant α) (b : B.birth ≤ n)
    {x : ∀ i, α → D.X i ((B.obj n).obj i)} {p : α → Rep D.Lake B}
    (h : ∀ t, D.RepresentsStage n (fun i => x i t) (p t)) :
    D.RepresentsStage n (fun i => r.shade (x i)) (r.shade p) := by
  have d : ∀ t, ∃ l, D.Lim (fun i => x i t) l ∧ put b l = p t := by
    intro t
    obtain ⟨_, q⟩ := h t
    exact q
  choose l hl hu using d
  refine ⟨b, _, shade_lim r hl, ?_⟩
  rw [r.map_shade (wMap_put b) (dist_put b)]
  exact congrArg _ (funext hu)

end WireLimit

namespace ThermalInput

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy]
  {A B : Reel F.sea.Reg}

abbrev pool2 := (atTop : Filter ℕ).curry (F.u : Filter F.J)

omit [OperatorBounds] [Stabilize] [Digit] [F.Policy] in
lemma large_pool2 : F.pool2.map Prod.fst = atTop := by
  ext
  simp [pool2, mem_curry_iff]

abbrev LevelSequence (A : Reel F.sea.Reg) (n : ℕ) :=
  ∀ j, Dome F.C F.Bin ((A.obj n).obj j).val

def wash (p : F.room A) (n : ℕ) : F.LevelSequence A n :=
  F.sea.rep (render p n)

def sink (p : F.room A) (n : ℕ) : F.room A :=
  place n (render p n)

lemma wash_paint (p : F.room A) {n} (a : A.birth ≤ n) :
    F.Paint n (F.wash p n) (F.sink p n) := by
  rw [sink, place_of_le a]
  exact (F.sea.lim_rep _).portray a

lemma tendsto_sink (p : F.room A) : Tendsto (F.sink p) atTop (𝓝 p) :=
  model_render p

def IteratedLimit (x : ∀ n, F.LevelSequence A n) (p : F.room A) : Prop :=
  ∃ l, Tendsto l atTop (𝓝 p) ∧ ∀ᶠ n in atTop, F.Paint n (x n) (l n)

lemma washes (p : F.room A) : F.IteratedLimit (F.wash p) p :=
  ⟨_, F.tendsto_sink p, (eventually_ge_atTop A.birth).mono fun _ => F.wash_paint p⟩

variable {F} {x y : ∀ n, F.LevelSequence A n} {p q : F.room A}

lemma IteratedLimit.dist (h : F.IteratedLimit x p) (k : F.IteratedLimit y q) :
    Tendsto (fun i => dist (x i.1 i.2) (y i.1 i.2) / F.unit i.1)
      F.pool2 (𝓝 (dist p q)) := by
  obtain ⟨a, ha, u⟩ := h
  obtain ⟨b, hb, v⟩ := k
  intro s hs
  refine mem_curry_iff.mpr ?_
  filter_upwards [u, v, (ha.dist hb).eventually (eventually_eventually_nhds.mpr hs)]
    with n pn qn e
  exact (pn.dist qn).eventually e

lemma IteratedLimit.error (h : F.IteratedLimit x p) :
    Tendsto (fun i => Dist.dist (x i.1 i.2) (F.wash p i.1 i.2) / F.unit i.1) F.pool2 (𝓝 0) := by
  have e := h.dist (F.washes p)
  rwa [dist_self] at e

lemma IteratedLimit.pack (h : F.IteratedLimit x p)
    {y : ∀ n, F.LevelSequence B n} {q : F.room B} (k : F.IteratedLimit y q) :
    F.IteratedLimit (fun n j => x n j ⊠ y n j) (p ⊠ q) := by
  obtain ⟨a, ha, u⟩ := h
  obtain ⟨b, hb, v⟩ := k
  refine ⟨fun n => a n ⊠ b n, ?_, ?_⟩
  · exact twin_tendsto continuous_pack ha hb
  filter_upwards [u, v] with n a b
  exact a.pack b

lemma IteratedLimit.run (h : F.IteratedLimit x p) (g : A ⇝ B) :
    F.IteratedLimit (fun n j => run (F.hatch (g.g n) j) (x n j)) (run g p) := by
  obtain ⟨a, ha, u⟩ := h
  refine ⟨_, ((continuous_run g).tendsto _).comp ha, ?_⟩
  obtain ⟨m, s⟩ := eventually_atTop.mp g.eventual
  filter_upwards [u, eventually_ge_atTop B.birth, eventually_ge_atTop m] with n hn bn mn
  exact hn.run g bn (fun i ni => s i (mn.trans ni))

variable (F)
variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

lemma washes_shade {α : Type*} (r : CircleInterpolant α) (x : α → F.room A) :
    F.IteratedLimit (fun n j => r.shade (fun t => F.wash (x t) n j)) (r.shade x) := by
  refine ⟨fun n => r.shade (fun t => F.sink (x t) n), (r.continuous_shade.tendsto x).comp ?_, ?_⟩
  · exact tendsto_pi_nhds.mpr fun t => F.tendsto_sink (x t)
  filter_upwards [eventually_ge_atTop A.birth] with n hn
  exact WireLimit.shade_portray r hn (fun t => F.wash_paint (x t) hn)

variable {F} [Fact (FlagTests.FlagTemplateLaws F.C)] {M : Arena}

namespace ShiftRealization
open scoped Alphabet

variable (r : F.ShiftRealization M)

lemma exact_washes {X : Type} [Alphabet X] (x : r.G X)
    (a : ∀ n, Dome F.C F.Bin (F.page n X))
    (h : ∀ n, F.Paint n (fun _ => a n) (r.showIn X x)) :
    F.IteratedLimit (fun n _ => a n) (r.showIn X x) :=
  ⟨_, tendsto_const_nhds, Eventually.of_forall h⟩

def schedule : r.G.Schedule F (Dome F.C F.Bin) F.sheet where
  J := ℕ × F.J
  cue := Prod.snd
  n := Prod.fst
  L := F.pool2
  large := F.large_pool2
  raw i _ _ x := F.wash (r.showIn _ x) i.1 i.2
  distance {X} _ x y := by
    rw [← (r.showIn X).dist_eq x y]
    exact (F.washes (r.showIn X x)).dist (F.washes (r.showIn X y))
  tile X _ t ht := (r.exact_washes (r.G.tile X t) (fun n => F.sheet n X t)
    (fun n => by rw [r.heat X ht]; exact F.paint_tile X n 0 t)).error
  shade {X} _ p := by
    have d := p.map_shade (r.inside X) (r := 1) (by simp [(r.showIn X).dist_eq]) id
    have e := F.washes_shade p (r.showIn X ∘ id)
    rw [← d] at e
    exact e.error
  gate {X Y} _ _ x e := by
    simp only [r.perm]
    exact ((F.washes (r.showIn X x)).run (F.freshMap e)).error
  prod {X Y} _ _ x y := by
    simp only [r.tensor]
    exact (((F.washes (r.showIn X x)).pack (F.washes (r.showIn Y y))).run (F.freshZip X Y)).error

theorem exact_play {X : Type} [Alphabet X] (x : r.G X)
    (a : ∀ n, Dome F.C F.Bin (F.page n X))
    (h : ∀ n, F.Paint n (fun _ => a n) (r.showIn X x)) :
    r.schedule.season.Plays x (fun c => a c.n) := by
  apply r.schedule.transfer (r.exact_washes x a h).error
  filter_upwards [r.schedule.stable x] with i e
  rw [e]
  rfl

end ShiftRealization
end ThermalInput
end OAI.NumberTheory.Transcendence.PeriodBounds
