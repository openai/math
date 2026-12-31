module
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedEcho
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.SplicePile

/-! # Sample recipe with matched rolls on a window -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory DG Probe _root_.Filter

variable {I : Type} (U : UFrame I) [Serre.Available.{0}]
  {A : Heart} {H : I → Heart}
  (E : AF A.C (Heart.step U H).C)
  {G : Graph} {S : I → Graph} (h : ∀ i, G.Dap (S i))
  {T : Type} [SmallCategory T]

/-- A row of windows across which two readings match. -/
structure Fenestration
    (R : Roll G T A.C)
    (r : ∀ i, Roll (S i) T (H i).C)
    (W : ∀ i, Roll G T (H i).C) where
  total : Graph.Dap.Total U.f h
  window (i) : Roll.Window (h i) (W i) (r i)
  lit (v t) : R.live v t → ∀ᶠ i in U.f, (W i).live v t
  coils : Heart.Coils U E R W

namespace Fenestration

-- Avoid unfolding projection chains on metal and light structures.
set_option backward.isDefEq.lazyProjDelta false
open Lab

variable {U E h} {σ : Type} {d : σ → ℕ}
    {R : Roll G (Line ℚ d) A.C}
    {r : ∀ i, Roll (S i) (Line ℚ d) (H i).C}
    {W : ∀ i, Roll G (Line ℚ d) (H i).C}
    (w : Fenestration U E h R r W)
    {Y : ∀ i, Mint (H i)}
include w

theorem splice [U.CI] [BUP.Law]
    {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {j : ∀ i, Light (C i) (Y i).metal d}
    {x : ∀ i, (S i).Rep (C i).Obj}
    {L : Mint.Pile U Y} (l : L.Valid)
    (a : ∀ᶠ i in U.f, Light.Draws (j i) ((r i).post (Y i).up) (x i)) :
    Light.Splice j (fun i => (h i).fill (x i)) (R.post (L.mint.pull E).up) :=
  Light.Splice.of_glimmers (l.coils w.coils)
    (Roll.Window.glimmers w.total (fun i => (w.window i).post _)
      (fun i => (((h i).gloss (x i)).post (j i).h).post _)
      a w.lit)

variable {ι : Type} {L : Lab ι} [Fintype σ] {s : Stencil σ ι}
  {a : Scene L} {m : Seal.Mode} {f : G.Map a.seed} {b b' : ℕ}
  (e : E.Scales 1)
  (c : s.Covers L)
  (k : R.High)
  {t : ℝ} (flat : (a.sec m).Feeds ((a.gen m).pre f) s R t)
  (dense : a.Dense m f)
  (ready : a.Ready) (bench : (a.sec m).P.Bench b)
  [U.CI] [SealLaw] [PackLaw] [PrismLaw] [MintLaw] [PileLaw]
  [Finite ι]


include e c k flat dense ready bench

/-- Windows for a single covering light certify an echo. -/
theorem echo {V : I → Venue L} {x : ∀ i, (S i).Rep (V i).C.Obj} {μ : I → ℝ}
    (vb : ∀ᶠ i in U.f, (V i).P.Bench b')
    (g : ∀ v, (Catalog.family U V).Band (fun i => ((h i).fill (x i)).obj v))
    (lim : Tendsto μ U.f (nhds t))
    (row : ∀ᶠ i in U.f, (V i).Feeds (x i) s (r i) (μ i)) :
    let B := Catalog.family U V
    let u := (a.gen m).pre f
    let y := fun i => (h i).fill (x i)
    B.Echoes (a.sec m) u y (B.echo _ u y) := by
  let Y := fun i => (H i).mint
  have y (i) : (Y i).Good 1 := (H i).master.toGood
  let ok i (j : Light (V i).C (Y i).metal d) :=
    Light.Softly (V i) j s (μ i) ∧ Light.Draws j ((r i).post (Y i).up) (x i)
  let j i := Classical.epsilon (ok i)
  have u : ∀ᶠ i in U.f, ok i (j i) := row.mono fun i ri =>
    Classical.epsilon_spec (ri.feeds_one (y i))
  have p : Light.Arrayed (Catalog.family U V) j s t := by
    intro z hz h
    refine ⟨fun i => (y i).metal, L.tube_subset_ctube h, hz, flat.pos, μ, lim, ?_⟩
    refine u.mono fun i ui => ?_
    change Light.Pays (V i) (j i) _ _ (μ i * 1)
    rw [mul_one]
    exact ui.1 (Stencil.soft hz h)
  obtain ⟨P,l⟩ := PileLaw.pile U Y y
  have v : (Catalog.family U V).Stock b' :=
    ⟨inferInstance,inferInstance,vb.mono fun i t =>
      ⟨inferInstanceAs (Finite ι),t,(Venue.Passport.refl (V i)).safe,one_pos⟩⟩
  exact dense.echo ready bench v c g
    (k.positive (P.mint.pull E))
    (flat.beam bench (l.good.pull_one e)) p (w.splice l (u.mono fun _ ui => ui.2))

end Fenestration

end OAI.NumberTheory.Langlands.LatticeModifications
