module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Tip.TipSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Flow.Characteristic
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Packet

/-! Uniformly eliminate a tier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


lemma ultralimit {S : Type} {X : Type*} [TopologicalSpace X] (u : Ultrafilter S)
    {K : Set X} (h : IsCompact K) (f : S → X) (hf : ∀ᶠ s in u, f s ∈ K) :
    ∃ x ∈ K, Tendsto f u (𝓝 x) :=
  h.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr hf)

lemma Rows.Bound.mono [Fintype τ] {r : Rows n ι τ} {b c : ℝ} (h : Bound A r b) (hle : b ≤ c) :
    Bound A r c :=
  ⟨h.ok,h.mass.trans hle,h.fee.trans hle⟩

namespace Tip

open Rows

lemma herm_resid [Fintype τ] {v : τ → ι} (hd : Herm A D) (u : κ → ι)
    (hp : Pos (D.submatrix v v)) :
    Herm A (residual D u v) :=
  (hd.submatrix u).schur (fun _ _ => hd.over ..) (hd.submatrix v) hp

variable (L : Laws A a V)

variable [Fintype ι] [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ]
variable {u : κ → ι} {v : τ → ι} (he : Function.Bijective (Sum.elim u v))

variable {K : Set (Sq n ι)} (hc : IsCompact K)

include L he hc

section
variable (hp : ∀ D ∈ K, Pos (D.submatrix v v))
include hp

lemma eliminate_layout (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ D ∈ K, Herm A D → ∀ N : τ → ℕ, (∀ j, m ≤ N j) →
    ∀ (σ : Type) [Fintype σ] (r : Rows n κ σ), Bound A r R →
      |V.run a r N ((D-1).submatrix (Sum.elim u v) (Sum.elim u v)) N -
        factor a (D.submatrix v v) * V.v (r.mat a (residual D u v - 1))| ≤
          ε * factor a (D.submatrix v v) := by
  classical
  by_contra! h
  choose d dk dh N hn σ fin r hr bad using h
  let F : Flow A a V κ τ ℕ :=
    { laws := L
      u := Ultrafilter.of atTop
      N := N
      big := fun j => (tendsto_atTop_mono (fun m => hn m j) tendsto_id).mono_left
        (Ultrafilter.of_le _)
      old := σ
      fin := fin
      row := r
      bounded := ⟨R, Eventually.of_forall hr⟩ }
  obtain ⟨D,dk',dd⟩ := ultralimit F.u hc d (Eventually.of_forall dk)
  have hd : Herm A D := isClosed_herm.mem_of_tendsto dd (Eventually.of_forall dh)
  have pc := hp D dk'
  have hh := (hd.sub Herm.one).submatrix (Sum.elim u v)
  obtain ⟨G,hg,hg'⟩ : ∃ G : space A (κ ⊕ τ),
      G.val.submatrix Sum.inl Sum.inl = residual D u v - 1 ∧
      F.f (hh.vec,1) = factor a (D.submatrix v v) * F.f (G,0) := by
    have hh' := (split_matrix he hd ▸ hh :
      Herm A (attach (D.submatrix u u - 1) (D.submatrix u v) (D.submatrix v v - 1)))
    rw [show hh.vec = hh'.vec from Subtype.ext (split_matrix he hd)]
    obtain ⟨G,hg,hg'⟩ := F.evaluate_one hh' pc
    refine ⟨G,?_,hg'⟩
    rw [hg,residual,schur,schur]
    abel
  have hsub : Continuous (fun D : Sq n ι =>
      (D-1).submatrix (Sum.elim u v) (Sum.elim u v)) := by fun_prop
  have t₁ := F.converge (right_mem_Icc.mpr zero_le_one) (.one F.big) hh.vec
    (Eventually.of_forall fun m => ((dh m).sub Herm.one).submatrix _)
    ((hsub.tendsto D).comp dd)
  have tres : Tendsto (fun m => residual (d m) u v - 1) F.u
      (𝓝 (G.val.submatrix Sum.inl Sum.inl)) := by
    rw [hg]
    exact ((continuousAt_residual pc).tendsto.comp dd).sub_const _
  have t₂ := F.converge_zero G (Eventually.of_forall fun m =>
    (herm_resid (dh m) u (hp _ (dk m))).sub Herm.one) tres
  have t₃ := (continuousAt_factor pc a).tendsto.comp
    (((continuous_id.matrix_submatrix v v).tendsto D).comp dd)
  have hle := le_of_tendsto_of_tendsto (t₃.const_mul ε) (t₁.sub (t₃.mul t₂)).abs
    (Eventually.of_forall fun m => (bad m).le)
  rw [hg',sub_self,abs_zero] at hle
  exact (mul_pos hε (pc.factor_pos a)).not_ge hle

lemma eliminate_all {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ D ∈ K, Herm A D → ∀ N : ι → ℕ, (∀ j, m ≤ N (v j)) →
      |allVol V a D N - factor a (D.submatrix v v) *
        allVol V a (residual D u v) (N ∘ u)| ≤ ε * factor a (D.submatrix v v) := by
  obtain ⟨m,hm⟩ := eliminate_layout L he hc hp (Fintype.card κ) hε
  refine ⟨m,fun D dk hd N hn => ?_⟩
  rw [split_all L he hd]
  exact hm D dk hd (N ∘ v) hn _ _ (bound_many A le_rfl)

end

variable (hp : ∀ D ∈ K, Pos D)
include hp

lemma eliminate_short {ε : ℝ} (hε : 0 < ε) (i : κ) :
    ∃ m : ℕ, ∀ D ∈ K, Herm A D → ∀ N : ι → ℕ, (∀ k, m ≤ N (v k)) →
      ∀ j < N (u i),
      |shortVol L D N (u i) j - factor a (D.submatrix v v) *
        shortVol L (residual D u v) (N ∘ u) i j| ≤ ε * factor a (D.submatrix v v) := by
  have cq := hc.image_of_continuousOn (fun _ hk =>
    (continuousAt_pivot (hp _ hk) (u i)).continuousWithinAt)
  obtain ⟨C,hC,b⟩ := exitLength_bound a cq (by rintro _ ⟨D,hk,rfl⟩; exact (hp D hk).pivot _)
  obtain ⟨m,hm⟩ := eliminate_layout L he hc (fun D hk => ((hp D hk).split he.1).right)
    (Fintype.card κ + (C + 1)) hε
  refine ⟨m,fun D dk hd N hn j hj => ?_⟩
  rw [split_short L he hd, shortVol,pivot_residual (hp D dk) he]
  refine hm D dk hd (N ∘ v) hn _ _ (bound_plan L (N ∘ u) i hj hC.le ?_)
  have hN : (0:ℝ) < N (u i) := by exact_mod_cast Nat.zero_lt_of_lt hj
  refine (le_div_iff₀' hN).mp ?_
  rw [← neg_sub (exitLength ..)]
  exact (neg_le_abs _).trans (b _ ⟨D,dk,rfl⟩ _ _ hj)

end Tip
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
