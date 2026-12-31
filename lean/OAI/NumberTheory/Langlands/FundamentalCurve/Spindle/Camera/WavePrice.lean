module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmCall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraLit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sift

/-!
# Horizontal readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera
variable {a : Camera U Λ H} {Z : D}

variable {c : Col}

abbrev latticeCosts (a : Camera U Λ H) (w c) := Grids a.r.tray a.G w c

abbrev Song (t : Angle M U w) (x : w.channel → ℝ) (b : a.latticeCosts w c) :=
  Plays a.band H b t.toDrift x

abbrev sheetCost (b : a.latticeCosts w c) (i) : Degree (a.quay w c i) := (b i).d

abbrev SplitUp (a : Camera U Λ H) (u : a.cord w c) :=
  ∀ i, (a.drum w c i).g.split.Stable (u i)

lemma Sound.stable {u : a.cord w c} (hu : a.Sound u) : a.SplitUp u := fun i => (hu i).1

namespace Harbor
variable (p : a.Harbor Z)

/-- Relaxed scalar prices through lattice costs. -/
structure Listening (b : a.latticeCosts w c) (d : Studio.cut Z w c → EReal) : Prop where
  upper (u : a.cord w c) :
    ∃ r ≤ d (p.q u), Tendsto (fun i => sheetCost b i (u i)) U.f (𝓝 r)
  attain (K) : d K ≠ ⊥ → ∃ u : a.cord w c, p.q u = K ∧
    Tendsto (fun i => sheetCost b i (u i)) U.f (𝓝 (d K))

variable {t : Angle M U w} {x : w.channel → ℝ}
variable {b : a.latticeCosts w c} {d : Studio.cut Z w c → EReal}
variable {u v r : a.cord w c}

variable {p}

lemma Listening.nonpos (s : Song t x b) (h : p.Listening b d) (K) : d K ≤ 0 := by
  by_cases g : d K = ⊥
  · simp [g]
  obtain ⟨v,-,hv⟩ := h.attain K g
  by_contra! q
  obtain ⟨ε,he,hε⟩ := EReal.exists_between_coe_real q
  have e : 0 < ε := EReal.coe_pos.mp he
  refine hε.not_ge (le_of_tendsto hv ?_)
  exact ((a.tuned w c t.p x _ t.follows b s).2 ε e).mono fun i k => k _

lemma Listening.improve (h : p.Listening b d)
    (hu : Tendsto (fun i => sheetCost b i (u i)) U.f (𝓝 (d (p.q v))))
    (hv : ∀ i, sheetCost b i (u i) ≤ sheetCost b i (v i)) :
    Tendsto (fun i => sheetCost b i (v i)) U.f (𝓝 (d (p.q v))) := by
  obtain ⟨r,l,k⟩ := h.upper v
  rwa [← l.antisymm (le_of_tendsto_of_tendsto hu k (Eventually.of_forall hv))]

variable (p)

/-- Sift a sequence, preserving any post-cut with split lift. -/
lemma sift (hu : a.SplitUp u) (e : p.q v = p.q u) :
    ∃ r, p.q r = p.q u ∧ a.SplitUp r ∧
      (∀ (t' : Angle M U w) y (j : a.latticeCosts w c), Song t' y j →
        ∀ i, sheetCost j i (v i) ≤ sheetCost j i (r i)) ∧
      ∀ i P, Sift.Probes (a.drum w c i).g.split P → P (v i) → P (r i) := by
  choose f h g using fun i => Sift.sort (a.drum w c i).g.split
  refine ⟨fun i => f i (v i), ?_,fun i => g _ _,
    fun t y j s i => (h i).price _ (a.lit s i).part_zero _, fun i _ k => (h i).probes k⟩
  rw [p.eq_iff] at e ⊢
  refine squeeze_zero (fun _ => rdist_nonneg ..) (fun i => ?_) e
  have l := rk_mono (le_inf ((h i).mono inf_le_left) ((h i).mono (inf_le_right (a := v i) (b := u i))))
  rw [(h i).size,(h i).fixed (hu i)] at l
  simp only [rdist,gap,inf_comm (u i), (h i).size]
  linear_combination 2*l

variable {p}

lemma Listening.attain_stable (s : Song t x b) (h : p.Listening b d) (hu : a.SplitUp u)
    (f : d (p.q u) ≠ ⊥) :
    ∃ v, p.q v = p.q u ∧ a.SplitUp v ∧
      Tendsto (fun i => sheetCost b i (v i)) U.f (𝓝 (d (p.q u))) := by
  obtain ⟨v,e,hv⟩ := h.attain _ f
  obtain ⟨r,qr,g,m,-⟩ := p.sift hu e
  refine ⟨r,qr,g,?_⟩
  rw [← qr] at hv ⊢
  exact h.improve hv (m _ _ _ s)

end Harbor
end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
