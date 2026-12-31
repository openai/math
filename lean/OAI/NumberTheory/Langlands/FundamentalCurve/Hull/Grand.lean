module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Matrix
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Budget
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ED.K0

/-!
# Column reactor stage

The background data supplied by Spindle for one word.
`Grand` is a pre and post chart for each column arity
plus a landing function (effectively gr then rank limit).
`Shows` says the charts support Reactor budgets with the given costs,
and the limit witness `arrive` is the specified landing.
Cost per copy is fixed for each sign.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Reactor Entangle Spindle ED
open scoped Ac

variable {I : Type}
variable {C D : Ac.{0}}
  [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]

/-- Charts and arrival for all column arities. -/
structure Grand (X : I → C) (Y : D) where
  pre (i : I) (c : Col) : Chart (Sb (c.eval (X i))) (Fin 2)
  post (c : Col) : Chart (Sb (c.eval Y)) (Fin 2)
  land (c : Col) : (∀ i, Sb (c.eval (X i))) → Sb (c.eval Y)

namespace Grand

open Combinatorics.Langlands

variable {X : I → C} {Y : D} (g : Grand X Y)

abbrev before (i : I) (c : Col) : Plate := Plate.of _ (g.pre i c)
abbrev after (c : Col) : Plate := Plate.of _ (g.post c)

/-- Stage for columns x,z with specified grade. -/
abbrev scene (i : I) (x z : Col) {n : ℕ}
    (F : FlagChain (Sb (z.eval (X i))) n)
    (h : (g.pre i z).IsGrade F) : Scene where
  X := g.before i x
  Z := g.before i z
  L := g.before i (x.plus z)
  iX := bip.inl.push
  iZ := bip.inr.push
  n := n
  F := F
  regular := h

/-- Every pair of columns supports the reactor budget. -/
def Shows (U : UFrame I) (β : ℝ) (cost : Bool → ℝ) : Prop :=
  ∀ (x z : Col) (σ : Bool),
    ∃ n : I → ℕ, ∃ F : ∀ i, FlagChain (Sb (z.eval (X i))) (n i),
    ∃ h : ∀ i, (g.pre i z).IsGrade (F i),
    let S := fun i ↦ g.scene i x z (F i) (h i)
    ∃ κ, κ 0 = β ∧
      Budget U (fun _ ↦ 1) S κ σ
        (Fintype.card x.pos) (Fintype.card x.pos * cost σ) ∧
      ∃ q : Background U (fun _ ↦ 1) S (g.after z),
        Witness q ∧ ∀ u, arrive q u = g.land z u

/-- Compatibility of landing with any scalar matrix. -/
def Lands (s : ∀ i, K0 →+* Mor (X i) (X i)) (t : K0 →+* Mor Y Y) : Prop :=
  ∀ (c d : Col) (M : Matrix d.pos c.pos K0) (u : ∀ i, Sb (c.eval (X i))),
    (c.lin d t M).push (g.land c u) ≤
    g.land d fun i ↦ (c.lin d (s i) M).push (u i)

open Filter Topology

private lemma arrival_props {U : UFrame I} {S : I → Scene} {p : Plate}
    (q : Background U (fun _ ↦ 1) S p) :
    Monotone (arrive q) ∧ arrive q ⊤ = ⊤ ∧ arrive q ⊥ = ⊥ ∧
      ∀ u, Tendsto (fun i ↦ rk (u i)) U.f (𝓝 (rk (arrive q u))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v h
    exact OrderHomClass.mono q fun i j ↦ RankIcc.cut_mono _ (h i)
  · refine (congrArg q ?_).trans (map_top q)
    funext i j
    apply RankIcc.ext
    simp [Scene.gr]
    exact (S i).F.le j
  · refine (congrArg q ?_).trans (map_bot q)
    funext i j
    apply RankIcc.ext
    simp [Scene.gr]
  · intro u
    have h (i) : rk ((S i).gr (u i)) = rk (u i) := by
      rw [rk_pi]
      exact (S i).F.sum_rk_cut (u i)
    simpa only [arrive, one_mul, h] using q.tendsto_rk (fun i ↦ (S i).gr (u i))

/-- Landing preserves order, bounds, and asymptotic rank. -/
structure Spans (U : UFrame I) : Prop where
  mono (c) : Monotone (g.land c)
  top (c) : g.land c ⊤ = ⊤
  bot (c) : g.land c ⊥ = ⊥
  rank (c u) : Tendsto (fun i ↦ rk (u i)) U.f (𝓝 (rk (g.land c u)))

lemma Shows.spans {U : UFrame I} {β cost} {g : Grand X Y}
    (h : g.Shows U β cost) : g.Spans U := by
  have a (c : Col) :
      Monotone (g.land c) ∧ g.land c ⊤ = ⊤ ∧ g.land c ⊥ = ⊥ ∧
      ∀ u, Tendsto (fun i ↦ rk (u i)) U.f (𝓝 (rk (g.land c u))) := by
    obtain ⟨_, _, _, _, -, -, q, -, eq⟩ := h .one c false
    have e : g.land c = arrive q := funext fun u ↦ (eq u).symm
    rw [e]
    exact arrival_props q
  exact ⟨fun c ↦ (a c).1, fun c ↦ (a c).2.1, fun c ↦ (a c).2.2.1, fun c ↦ (a c).2.2.2⟩

end Grand

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
