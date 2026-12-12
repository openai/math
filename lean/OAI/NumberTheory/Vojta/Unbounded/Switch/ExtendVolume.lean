module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.FiniteChartFamily
import OAI.NumberTheory.Transcendence.Arith.Gauge.Det
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Extending volume

A chart menu may be provided in an abstract rational field, embedded
in the working field. Extend a choice of volume (from a basis of the
abstract field's differentials) to differentials of the working field
and renormalize on the chosen affine coordinates. Thus we can apply
valuative domination to the working field directly.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Module KaehlerDifferential
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

variable {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

private lemma extend_volume {L : Type} [Field L] [CharZero L] (φ : K →+* L)
    (x : I → K) (hai : AlgebraicIndependent ℚ (φ ∘ x)) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ (ℓ : Ω[L⁄ℚ] [⋀^I]→ₗ[L] L) (scale : K), scale ≠ 0 ∧
      ℓ (D ℚ L ∘ φ ∘ x) = 1 ∧
      ∀ f : I → K, ℓ (dlog ℚ ∘ φ ∘ f) = φ scale * φ (b.det (dlog ℚ ∘ f)) := by
  let e := Pi.basisFun L I
  obtain ⟨g, hg⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hai) e
  let ℓ := e.det.compLinearMap g
  have hn : ℓ (D ℚ L ∘ φ ∘ x) = 1 := by
    change e.det (g ∘ D ℚ L ∘ φ ∘ x) = 1
    rw [show g ∘ D ℚ L ∘ φ ∘ x = e from funext hg, e.det_self]
  let := φ.toAlgebra
  let δ := KaehlerDifferential.map ℚ ℚ K L
  let F i := (((e.coord i).comp g).restrictScalars K).comp δ
  let w := (Gauge.evalMatrix F b).det
  have hscale (u : I → Ω[K⁄ℚ]) : ℓ (δ ∘ u) = w * φ (b.det u) := by
    change e.det _ = _
    rw [Basis.det_apply]
    exact (Gauge.det_evalMatrix_mul b F u).symm
  let d := b.det (D ℚ K ∘ x)
  have hwd : w * φ d = 1 := by
    unfold d
    rw [← hscale,
      show δ ∘ D ℚ K ∘ x = D ℚ L ∘ φ ∘ x from funext fun _ => map_D .., hn]
  have hd : d ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at hwd; exact zero_ne_one hwd
  refine ⟨ℓ, d⁻¹, inv_ne_zero hd, hn, fun f => ?_⟩
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_left hwd, ← hscale,
    show δ ∘ dlog ℚ ∘ f = dlog ℚ ∘ φ ∘ f from funext fun _ => map_dlog ..]

public lemma exists_menu {s : Stage} (φ : K →ₐ[ℚ] s.K)
    (x : I → K) (hx : AlgebraicIndependent ℚ x)
    (htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A]
    (f : A → I → K) (hf : ∀ a k, f a k ≠ 0)
    (J : A → K) (hJ : ∀ a, J a = b.det (fun k => dlog ℚ (f a k))) (hJ0 : ∀ a, J a ≠ 0) :
    ∃ m : Menu s I A, m.f = (fun a => φ ∘ f a) ∧ m.J = φ ∘ J := by
  classical
  have hai := hx.map' φ.injective
  obtain ⟨ℓ, scale, hc, hn, hℓ⟩ := extend_volume φ.toRingHom x hai b
  let t : (I ⊕ (A × I)) ⊕ (A ⊕ Unit) → K :=
    Sum.elim (Sum.elim x (Function.uncurry f)) (Sum.elim J (fun _ => scale))
  let tests := Finset.univ.image (φ ∘ t)
  have mem i : φ (t i) ∈ tests := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨{
    x := φ ∘ x
    independent := hai
    ℓ := ℓ
    norm := hn
    f := fun a => φ ∘ f a
    J := φ ∘ J
    scale := φ scale
    jac a := ?_
    tests := tests
    mem_x k := mem (.inl (.inl k))
    mem_f a k := mem (.inl (.inr (a, k)))
    mem_J a := mem (.inr (.inl a))
    mem_scale := mem (.inr (.inr ()))
    nonzero := ?_
    rational := ?_
  }, rfl, rfl⟩
  · rw [Function.comp_apply, hJ]
    exact hℓ _
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Function.comp_apply, map_ne_zero]
    rcases i with (k|⟨a,k⟩) | (a|_)
    · exact hx.ne_zero k
    · exact hf a k
    · exact hJ0 a
    · exact hc
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Set.range_comp, ← IntermediateField.adjoin_map, htop]
    exact ⟨_, trivial, rfl⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
