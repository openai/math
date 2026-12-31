module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Matinee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Ink

/-!
# The marker fee vanishes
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


open MeasureTheory Reactor

private lemma residual {K : I → Type} [∀ i, Fintype (K i)] {d m f : ∀ i, K i → ℝ}
    (h : Tendsto (fun i => ∑ j, |d i j|) U.f (𝓝 0))
    (b : ∀ i j, |d i j| ≤ m i j)
    (c : ∃ C, ∀ᶠ i in U.f, ∑ j, m i j * f i j ^ 2 ≤ C) :
    Tendsto (fun i => ∑ j, d i j * f i j) U.f (𝓝 0) := by
  obtain ⟨C,hC⟩ := c
  have q : Tendsto (fun i => (∑ j, d i j * f i j)^2) U.f (𝓝 0) := by
    have v := h.mul_const C
    rw [zero_mul] at v
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (hC.mono fun i hi => ?_) v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun _ _ => abs_nonneg _) (fun j _ =>
        mul_nonneg ((abs_nonneg _).trans (b i j)) (sq_nonneg _)) fun j _ => ?_
    rw [mul_pow,← mul_assoc, ← sq_abs (d i j), sq]
    gcongr
    exact b i j
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.sqrt_sq_eq_abs] using q.sqrt)

variable {c : Col} (v : ∀ i, a.venue w c i)

abbrev recs : a.scorecard w c := fun i => a.record (v i)

abbrev mticket (i) (k : a.sceneIdx w i) :=
  rk (((a.drum w c i).g.cut k).push (v i))

lemma portion_mticket (i f) :
    portion (recs v i) f = ∑ k, mticket v i k * f (a.label w i k) := by
  rw [← (a.idx w c i).sum_comp]
  exact Finset.sum_congr rfl (fun j _ => congrArg (· * _) (a.size_record (v i) j))

lemma cap_mticket (i k) :
    mticket v i k ≤ Fintype.card c.pos * a.mass w i k := by
  obtain ⟨j,rfl⟩ := (a.idx w c i).surjective k
  rw [← a.size_mass,mticket,← a.size_record]
  exact rk_mono le_top

variable [Fintype Λ] [TopologicalSpace Λ]

lemma marked_portion (b : (w.pos → Λ) → ℝ) (h : p.exhibit.Mass w c v b)
    {f} (hf : a.Glass w f)
    (e : a.Value w (fun i k => b (a.label w i k).1 * f (a.label w i k)) 0) :
    Tendsto (fun i => portion (recs v i) f) U.f (𝓝 0) := by
  obtain ⟨B,hB⟩ := Finite.exists_le (fun ℓ => |b ℓ|)
  let t := Fintype.card c.pos + |B|
  let m i k := t * a.mass w i k
  let d i k := mticket v i k - b (a.label w i k).1 * a.mass w i k
  have r : Tendsto (fun i => ∑ k, d i k * f (a.label w i k)) U.f (𝓝 0) := by
    apply residual (d := d) (m := m) h
    · intro i k
      simp only [m,t,d,add_mul]
      refine (abs_sub ..).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (show 0 ≤ mticket v i k from rk_nonneg _)]
        exact cap_mticket ..
      · rw [abs_mul,abs_of_nonneg (a.mass_nonneg ..)]
        exact mul_le_mul_of_nonneg_right ((hB _).trans (le_abs_self B)) (a.mass_nonneg ..)
    · obtain ⟨L,hL⟩ := hf.sq
      simp only [m,mul_assoc,← Finset.mul_sum]
      exact ⟨t*L,hL.mono fun _ hi => mul_le_mul_of_nonneg_left hi (by unfold t; positivity)⟩
  have q := r.add e
  rw [add_zero] at q
  refine q.congr fun i => ?_
  rw [portion_mticket,avg_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  unfold d; ring

lemma marker_fee (z : w.channel → ℤ) (d : ℤ)
    (h : p.exhibit.Mass w c v (a.quota w d z)) (u : w.channel → ℝ)
    (e : ∀ j, (∑ k, z (j,k) * u (j,k)) = 0) :
    Tendsto (fun i => portion (recs v i) (fun x => x.print (probe 0 u))) U.f (𝓝 0) :=
  p.marked_portion v _ h (a.pearl_print w (probe 0 u)).glass (a.marked w u z d e)

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
