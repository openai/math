module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Room.Valid.Interior
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Boundary

/-!
Pin comparison at the probe.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin

open Filter Topology

private lemma le_at_zero (f : ℝ → ℝ) (hf : Continuous f) {c : ℝ}
    (h : ∀ u, 0 < u → c ≤ f u) : c ≤ f 0 := by
  refine ge_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using h x hx

open Room

private lemma gain_eq {L J : Type} [CompleteLattice L] [Ranked L] [Fintype J]
    (fin reg : L → Prop) (hh d e : L → ℝ) (t : J → ℝ) (K p V) :
    (Bench.mk fin hh reg d).gain t K p V = (Bench.mk fin hh reg e).gain t K p V :=
  rfl

theorem comparison : ComparisonTheorem := by
  intro M ι L _ _ _ _ r h n G hg ex hx
  obtain ⟨Z,hz,hw⟩ := ex
  let w (u : ℝ) := (1+u) * ((r.w G r.X).toReal + u * (r.w G Z).toReal)
  let e (u : ℝ) := r.residualEuler G r.X + u * r.residualEuler G Z
  constructor
  · obtain ⟨pp,p,n,_⟩ := h.step hg hz hw hx zero_lt_one
    refine ⟨(h.weak G _ pp p hg n).1, ?_⟩
    let f (u) := r.D^2 * w u - 2*r.D * e u
    suffices (r.wH G).toReal ≤ f 0 by simpa [f,w,e]
    refine le_at_zero f (by unfold f w e; fun_prop) fun u hu => ?_
    obtain ⟨pp',p',n',g⟩ := h.step hg hz hw hx hu
    apply (h.weak G _ pp' p' hg n').2.trans
    rw [h.e_add]
    exact sub_le_sub (mul_le_mul_of_nonneg_left g (sq_nonneg _)) (le_refl _)
  · intro B T hB hT V C hV hC p J _ t ht K hk
    let f (u) :=
      ((r.D * w u - e u) / B +
        8 / T * (r.D^2 * (4 * w u + 6 * B^2 * rk (⊤ : L)) - 2*r.D * e u)) +
      ∑ i, ((T + rangeCost (p i) t + r.D * B) * rdist (V i) (C i) +
        (G.mass i * rangeCost (p i) t ^ 2 - ∑ j, t j *
          ((r.bench G r.X i).v (K i j) + u * (r.bench G Z i).v (K i j))) / B)
    suffices ∑ i, (r.bench G r.X i).gain t (K i) (p i) (V i) ≤ f 0 by
      simpa [f,w,e,error]
    refine le_at_zero f (by unfold f w e; fun_prop) fun u hu => ?_
    obtain ⟨pp,p',n',g⟩ := h.step hg hz hw hx hu
    have q := h.interior hg pp p' n' B T hB hT V C hV hC p t ht K hk
    apply le_trans _ (q.trans ?_)
    · exact Finset.sum_le_sum fun i _ => le_of_eq (gain_eq ..)
    simp only [error, h.e_add, Valid.v_add, f,w,e]
    have := zero_le_one.trans h.D_one
    gcongr

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin
