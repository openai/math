module

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Lefschetz.SNCChart
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Local connectedness around SNC divisors

Open neighborhoods whose intersection with the complement is connected.
-/

open CategoryTheory hiding IsConnected
open Set Topology

namespace AlgebraicGeometry.Scheme.Hom

open OAI.NumberTheory.Transcendence.Analytic Metric

private lemma punctured (c : ℂ) {r : ℝ} (h : 0 < r) :
    IsPathConnected (ball c r ∩ {0}ᶜ) := by
  let e : OpenPartialHomeomorph ℂ ℂ := .univBall c r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have h' : range e = ball c r := by
    rw [← image_univ, ← hs, e.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target _ h
  rw [← h', inter_comm, ← image_preimage_eq_inter_range, preimage_compl]
  have inj : Function.Injective e := injOn_univ.mp (hs ▸ e.injOn)
  exact ((countable_singleton _).preimage inj |>.isPathConnected_compl_of_one_lt_rank
    (by simp)).image (OpenPartialHomeomorph.continuous_univBall _ _)

private lemma ballLemma {I : Type} [Fintype I] {n : ℕ}
    (c : (I → ℂ) × Cn n) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball c r ∩ {p | ∀ i, p.1 i ≠ 0}) := by
  have eq : ball c r ∩ {p | ∀ i, p.1 i ≠ 0} =
      (univ.pi fun i => ball (c.1 i) r ∩ {0}ᶜ) ×ˢ ball c.2 r := by
    rw [← Prod.eta c, ← ball_prod_same, ball_pi _ hr]
    ext p
    simp [mem_pi, forall_and]
    tauto
  rw [eq]
  exact (IsPathConnected.pi (fun _ => punctured _ hr)).isConnected.prod
    (isConnected_ball hr)

variable {X S : Scheme.{0}} {ι : Type}

public theorem SNC.exists_connected_an {f : X ⟶ S} {D : ι → X.IdealSheafData}
    (h : f.SNC D) (s : S.pt ℂ) (x : f.An s) (U : Set (f.An s)) (hU : U ∈ 𝓝 x) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
      IsConnected (V ∩ {y | ∀ i, y.1.support ∉ (D i).support}) := by
  have := h.finite
  obtain ⟨n, e, hx, he⟩ := (h.sncAt x.1.support).exists_anChart (x := x)
  let : Fintype (active x.1.support D) := Fintype.ofFinite _
  obtain ⟨d, hd, hsub, hde, -, r, hr, ht⟩ := e.exists_disk hx hU
  refine ⟨d.source, hd, d.open_source, hsub.trans inter_subset_right, ?_⟩
  let T := {p : (active x.1.support D → ℂ) × Cn n | ∀ i, p.1 i ≠ 0}
  have conn : IsConnected (d.target ∩ T) := ht.symm ▸ ballLemma (e x) hr
  have hi := conn.image d.symm (d.symm.continuousOn.mono inter_subset_left)
  have him : d.symm '' (d.target ∩ T) = d.source ∩ d ⁻¹' T :=
    d.symm.toOpenPartialHomeomorph.image_source_inter_eq' T
  rw [him] at hi
  convert hi using 1
  rw [hde]
  ext y
  simp only [mem_inter_iff, mem_ofPred, and_congr_right_iff, T]
  intro hy
  simp only [he y (hsub hy).1, not_exists]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X U : SFT S} {ι : Type}

public theorem exists_connected_an_of_snc {D : ι → X.X.IdealSheafData} (h : X.π.SNC D)
    (f : U ⟶ X) [IsOpenImmersion f.hom]
    (hf : ∀ x, (∀ i, x ∉ (D i).support) → x ∈ range f.hom)
    (s : S.pt ℂ) (x : X.pt s) (U₀ : Set (X.pt s)) (hU : U₀ ∈ 𝓝 x) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ U₀ ∧ IsConnected (f.an s ⁻¹' V) := by
  obtain ⟨V, hx, ho, hs, hc⟩ := h.exists_connected_an s x _ hU
  refine ⟨V, hx, ho, hs, ?_⟩
  have conn : IsConnected (f.an s '' (f.an s ⁻¹' V)) := by
    rw [image_preimage_eq_inter_range, f.range_an]
    refine hc.subset_closure (fun _ hm => ⟨hm.1, hf _ hm.2⟩) ?_
    exact fun _ hm => ho.inter_closure ⟨hm.1, h.dense_an s _⟩
  exact ⟨conn.1.of_image, (f.isOpenEmbedding_an s).isInducing.isPreconnected_image.mp conn.2⟩

end AlgebraicGeometry.SFT
