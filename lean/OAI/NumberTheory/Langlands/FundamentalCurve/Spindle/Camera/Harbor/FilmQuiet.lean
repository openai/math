module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmTilt
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeCap
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-!
# Semistability of film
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
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

variable {c : Col}

lemma flash_top (w c) : p.Flash (w := w) (c := c) ⊤ :=
  ⟨fun _ => (a.good ..).top,fun t => (p.all t c).top⟩

lemma flash_bot (w c) : p.Flash (w := w) (c := c) ⊥ :=
  ⟨fun _ => (a.good ..).bot,fun t => (p.all t c).bot⟩

variable (t : Angle M U w)

lemma top (c) : (p.film t c).deg ⊤ = 0 := by
  rw [← p.q_top]
  refine LinearMap.ext fun A => tendsto_nhds_unique ((p.flash_top w c).price t A) ?_
  simp [price,fun i => (a.good w c i).cash_top]

lemma nonpos {K} (hk : p.reg w c K) {A} (h : A ∈ tests w.channel) :
    (p.film t c).deg K A ≤ 0 := by
  let o : Office _ := ⟨(p.film t c).reg,(p.film t c).d A⟩
  have f : o.fuel' = 0 := p.zero t c h
  have l : Tendsto (fun z : ℝ => z * rk (⊤ : Studio.cut Z w c)) (𝓝[>] 0) (𝓝 0) := by
    have k : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using k.mul_const (rk (⊤ : Studio.cut Z w c))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds l ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [f] using! Office.cap (p := o) ((p.film t c).raw h) (by simp [f]) hz (p.tilt_reg hk t)

include p in
lemma quiet {x : a.cord w c} (s : a.Sound x) {A} (h : A ∈ tests w.channel) :
    Ceiling U.f (fun i => a.price t.beam A i (x i)) 0 := by
  let l := ceiling ((p.all t c).call A h 0)
  refine l.weaker (((p.film t c).raw h).profit_le (fun K hk => ?_))
    (Eventually.of_forall fun i => ?_)
  · rw [zero_mul,sub_zero]
    exact p.nonpos t (p.tilt_reg hk _) h
  · simp only [one_mul]
    simpa only [zero_mul,sub_zero] using!
      ((a.play t.beam c i).raw h).net_le (s i) 0

lemma only {K} (hk : p.reg w c K) (A B : Test w.channel) (e : A 0 = B 0) :
    (p.film t c).deg K A = (p.film t c).deg K B := by
  obtain ⟨x,rfl,h⟩ := p.flash hk
  refine tendsto_nhds_unique (h.price t A) ((h.price t B).congr fun i => ?_)
  simp [price,aim,ModeAlg.focus,sym,e]

lemma black {x : a.cord w c} (s : a.Sound x) (zero : ∀ i, (a.drum w c i).cash (x i) = 0) :
    p.Flash x ∧ ∀ v : Angle M U w, (p.film v c).deg (p.q x) = 0 := by
  classical
  have l (v : Angle M U w) A :
      Tendsto (fun i => a.price v.beam A i (x i)) U.f (𝓝 0) := by
    simp [price,zero]
  let v := still U (M := M) (w := w) 1
  obtain ⟨k,h⟩ := p.via_value s v one_interior (l v 1)
  have f := p.via_flash s v one_interior (by
    rw [← h.antisymm (p.nonpos v k (interior_subset one_interior))]
    exact l v 1)
  exact ⟨f,fun u => LinearMap.ext fun A => tendsto_nhds_unique (f.price u A) (l u A)⟩

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
