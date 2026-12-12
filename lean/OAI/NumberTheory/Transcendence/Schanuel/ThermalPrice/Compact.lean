module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-! Topology and compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

namespace Thermal
variable {t : ℝ} {X : Type} [Finite X] [Nonempty X]

lemma ext {P Q : Thermal t}
    (h : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x), P.ρ L x = Q.ρ L x) :
    P = Q := by
  cases P; cases Q; congr
  funext _ _ _ L x; exact h L x

lemma embedding : IsEmbedding (eval (t := t)) where
  eq_induced := rfl
  injective _ _ h := ext fun {X} _ _ L x => congrFun h ⟨X,L,x⟩

instance : T2Space (Thermal t) := embedding.t2Space

lemma tendsto_iff {I : Type*} {l : Filter I} {f : I → Thermal t} {P} :
    Tendsto f l (𝓝 P) ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Tendsto (fun i => (f i).ρ L x) l (𝓝 (P.ρ L x)) := by
  rw [embedding.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h {X} _ _ L x => h ⟨X,L,x⟩, fun h c => h _ _⟩

lemma continuous_iff {I : Type*} [TopologicalSpace I] {f : I → Thermal t} :
    Continuous f ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Continuous (fun i => (f i).ρ L x) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff]
  exact ⟨fun h _ _ _ L x i => h i L x, fun h i _ _ _ L x => h L x i⟩

instance : Small.{0} (Thermal t) := by
  let f (P : Thermal t) (n : ℕ) [Nonempty (Fin n)] (L : Layout Plane (Fin n)) := P.ρ L
  refine small_of_injective (f := f) ?_
  intro P Q h
  apply ext
  intro X _ _ L x
  cases nonempty_fintype X
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let : Nonempty (Fin n) := ⟨e.symm (Classical.arbitrary X)⟩
  rw [← P.comap L e x, ← Q.comap L e x]
  exact congrArg (fun g : ∀ n : ℕ, [Nonempty (Fin n)] → Layout Plane (Fin n) → (Fin n → ℂ) → ℝ =>
    g n (L.comap e) (x ∘ e)) h

open PeriodRelations.TensorCost (width_nonneg)

private lemma equi (L : Layout Plane X) {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (ht : 0 < t) :
    Equicontinuous (fun P : Thermal t => fun x => P.ρ L x ^ (width s + t)⁻¹) := by
  cases nonempty_fintype X
  have hw : 0 < (width s + t)⁻¹ := inv_pos.mpr (add_pos_of_nonneg_of_pos (width_nonneg _) ht)
  obtain ⟨p,hp⟩ := exists_tp_format L
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε he
  have h : Continuous (fun y => (2 ^ p * eu (x-y) ^ t) ^ (width s + t)⁻¹ : _ → ℝ) := by
    fun_prop (disch := first | exact hw.le | exact ht.le)
  obtain ⟨δ,hd,H⟩ := Metric.eventually_nhds_iff.mp
    ((h.tendsto x).eventually (gt_mem_nhds (a := ε)
      (by simpa [Real.zero_rpow ht.ne', Real.zero_rpow hw.ne'])))
  exact ⟨δ, hd, fun y hy P => lt_of_le_of_lt ((P.dist_le L hs hL x y).trans
    (Real.rpow_le_rpow (P.nonneg ..) (P.upper (hp _)) hw.le)) (H hy)⟩

lemma tendsto_ρ {I : Type*} {l : Filter I} {f : I → Thermal t} {P} (hf : Tendsto f l (𝓝 P))
    (L : Layout Plane X) {x : I → X → ℂ} {y} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => (f i).ρ L (x i)) l (𝓝 (P.ρ L y)) := by
  let s := insert 0 L.finite_supp.toFinset
  let w := width s + t
  have hw : 0 < w := add_pos_of_nonneg_of_pos (width_nonneg _) P.tpos
  have h : Tendsto (fun i => (f i).ρ L (x i) ^ w⁻¹) l (𝓝 (P.ρ L y ^ w⁻¹)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    cases nonempty_fintype X
    obtain ⟨δ,hd,H⟩ := Metric.equicontinuousAt_iff.mp
      (equi L (s := s) (by simp [s]) (by simp [s]) P.tpos y) (ε/2) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hx δ hd,
      Metric.tendsto_nhds.mp ((tendsto_iff.mp hf L y).rpow_const
        (.inr (inv_pos.mpr hw).le)) (ε/2) (by positivity)] with i hδ hi
    exact dist_triangle _ ((f i).ρ L y ^ w⁻¹) _ |>.trans_lt
      (add_lt_add ((dist_comm ..).trans_lt (H _ hδ _)) hi |>.trans_eq (add_halves ε))
  simpa only [Real.rpow_inv_rpow (nonneg ..) hw.ne'] using h.rpow_const (.inr hw.le)

@[fun_prop]
lemma continuous_ρ {I : Type*} [TopologicalSpace I] {f : I → Thermal t} (hf : Continuous f)
    (L : Layout Plane X) {x : I → X → ℂ} (hx : Continuous x) :
    Continuous (fun i => (f i).ρ L (x i)) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_ρ (hf.tendsto i) L (hx.tendsto i)

lemma continuous_log (t : ℝ) (L : Layout Plane X) (x : X → ℂ) :
    Continuous (fun P : Thermal t => P.log L x) := by
  by_cases h : x = 0
  · simp [h, log, zero, continuous_const]
  · exact (continuous_ρ continuous_id L continuous_const).log fun P => (P.pos L h).ne'

private lemma continuous_limit (ht : 0 < t) (u : Ultrafilter (Thermal t))
    (L : Layout Plane X) {g : (X → ℂ) → ℝ}
    (h : ∀ x, Tendsto (fun P : Thermal t => P.ρ L x) u (𝓝 (g x))) :
    Continuous g := by
  let s := insert 0 L.finite_supp.toFinset
  let w := width s + t
  have hw : 0 < w := add_pos_of_nonneg_of_pos (width_nonneg _) ht
  have gn x := ge_of_tendsto (h x) (.of_forall fun P => P.nonneg ..)
  have hc : Continuous (fun x => g x ^ w⁻¹) :=
    (tendsto_pi_nhds.mpr (fun x => (h x).rpow_const (.inr (inv_pos.mpr hw).le))).continuous_of_equicontinuous
      (equi L (s := s) (by simp [s]) (by simp [s]) ht)
  simpa only [Real.rpow_inv_rpow (gn _) hw.ne'] using hc.rpow_const (fun _ => .inr hw.le)

private lemma lim_ρ (u : Ultrafilter (Thermal t)) (L : Layout Plane X) (x : X → ℂ) :
    ∃ r, Tendsto (fun P : Thermal t => P.ρ L x) u (𝓝 r) := by
  cases nonempty_fintype X
  obtain ⟨p,hp⟩ := exists_tp_format L
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map (fun P : Thermal t => P.ρ L x))
    (le_principal_iff.mpr (show ∀ᶠ P : Thermal t in u, P.ρ L x ∈ Set.Icc 0 (2 ^ p * eu x ^ t) from
      .of_forall fun P => ⟨P.nonneg L x, P.upper (hp x)⟩))
  exact ⟨r,hr⟩

instance : CompactSpace (Thermal t) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun u _ => ?_⟩
  obtain ⟨P₀,_⟩ := u.nonempty_of_mem (show Set.univ ∈ (u : Filter (Thermal t)) from univ_mem)
  have ht := P₀.tpos
  let g {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) := (lim_ρ u L x).choose
  have h {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
      Tendsto (fun P : Thermal t => P.ρ L x) u (𝓝 (g L x)) :=
    (lim_ρ u L x).choose_spec
  let Q : Thermal t := {
    tpos := ht
    ρ := g
    nonneg := fun L x => ge_of_tendsto (h L x) (.of_forall fun P => P.nonneg L x)
    pos := by
      intro X _ _ L x hx
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) t).trans_le
        (ge_of_tendsto (h L x) (.of_forall fun P => P.lower L x i))
    zero := fun L => tendsto_nhds_unique_of_eventuallyEq (h L _) tendsto_const_nhds
      (.of_forall fun P => P.zero L)
    smul := fun L x c => tendsto_nhds_unique_of_eventuallyEq (h L _) ((h L x).const_mul _)
      (.of_forall fun P => P.smul L x c)
    continuous := fun L => continuous_limit ht u L (h L)
    prod := fun L x => tendsto_nhds_unique_of_eventuallyEq (h _ _)
      (tendsto_finsetProd Finset.univ (fun i _ => h (L i) (x i)))
      (.of_forall fun P => P.prod L x)
    kernel := fun e k y => le_of_tendsto_of_tendsto (h _ _) ((h _ y).const_mul _)
      (.of_forall fun P => P.kernel e k y)
    sum := by
      intro X _ _ s L I _ hs hL x
      have hw : 0 ≤ (width s + t)⁻¹ := inv_nonneg.mpr (add_nonneg (width_nonneg _) ht.le)
      exact le_of_tendsto_of_tendsto ((h L _).rpow_const (.inr hw))
        (tendsto_finsetSum Finset.univ (fun i _ => (h L (x i)).rpow_const (.inr hw)))
        (.of_forall fun P => P.sum hs hL x)
    direct := by
      intro X _ _ s L I _ x hx hs hL
      have hw : 0 ≤ (width s + t/2)⁻¹ := inv_nonneg.mpr (add_nonneg (width_nonneg _) (by positivity))
      exact tendsto_nhds_unique_of_eventuallyEq ((h L _).rpow_const (.inr hw))
        (tendsto_finsetSum Finset.univ (fun i _ => (h L (x i)).rpow_const (.inr hw)))
        (.of_forall fun P => P.direct hx hs hL) }
  exact ⟨Q, trivial, tendsto_id'.mp (tendsto_iff.mpr h)⟩

end Thermal

lemma isClosed_profileBound (t : ℝ) (v : Profile) (σ : ℂ → ℂ) (K : Subfield ℂ) :
    IsClosed {P : Thermal t | ProfileBound P v σ K} := by
  rw [isClosed_iff_frequently]
  intro P h
  change ∃ᶠ Q in 𝓝 P, ProfileBound Q v σ K at h
  have lim {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) :=
    Thermal.tendsto_iff.mp (tendsto_id (x := 𝓝 P)) L x
  exact
    { upper := fun L _ hx => le_of_tendsto_of_tendsto_of_frequently (lim L _) tendsto_const_nhds
        (h.mono fun _ hQ => hQ.upper L hx)
      kernel := fun LX LY _ hm _ hop y => le_of_tendsto_of_tendsto_of_frequently (lim LX _)
        ((lim LY y).const_mul _) (h.mono fun _ hQ => hQ.kernel LX LY hm hop y) }

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
