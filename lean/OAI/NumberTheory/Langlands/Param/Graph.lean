module

public import OAI.NumberTheory.Langlands.Param.Embedding
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Graphs of partial embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {F S : Type} [NormedField F]

def Positive (c : S → ℝ) := ∃ δ, 0 < δ ∧ ∀ x, δ ≤ c x

theorem Positive.at_x {c : S → ℝ} (h : Positive c) (x) : 0 < c x :=
  let ⟨_, hδ, hc⟩ := h
  hδ.trans_le (hc x)

structure Graph (R : Subalgebra F (S → F)) (c : S → ℝ) (G : Subring (F × (S → F))) :
    Prop where
  pos : Positive c
  analytic {w} : w ∈ G → w.2 ∈ R
  scale {w} : w ∈ G → ∀ x, ‖w.2 x‖ = ‖w.1‖ ^ c x
  inv {w} : w ∈ G → (w.1⁻¹, w.2⁻¹) ∈ G

namespace Graph

variable {R : Subalgebra F (S → F)} {c : S → ℝ} {G : Subring (F × (S → F))}
variable (h : Graph R c G)

include h in
theorem exists_max : ∃ H, G ≤ H ∧ Maximal (Graph R c) H := by
  refine zorn_le_nonempty₀ {H | Graph R c H} ?_ G h
  intro s hs chain y hy
  have : Nonempty s := ⟨⟨y, hy⟩⟩
  let i := fun z : s => z.val
  have hi : Directed (· ≤ ·) i := chain.directedOn.directed_val
  have good (z : s) : Graph R c (i z) := hs z.property
  refine ⟨⨆ z, i z, ⟨h.pos, ?_, ?_, ?_⟩, fun z hz => le_iSup i ⟨z, hz⟩⟩
  · intro w hw
    obtain ⟨z, hz⟩ := (Subring.mem_iSup_of_directed hi).mp hw
    exact (good z).analytic hz
  · intro w hw
    obtain ⟨z, hz⟩ := (Subring.mem_iSup_of_directed hi).mp hw
    exact (good z).scale hz
  · intro w hw
    obtain ⟨z, hz⟩ := (Subring.mem_iSup_of_directed hi).mp hw
    exact (Subring.mem_iSup_of_directed hi).mpr ⟨z, (good z).inv hz⟩

def source (h : Graph R c G) : Subfield F where
  __ := G.map (RingHom.fst _ _)
  inv_mem' := by
    rintro a ⟨w, hw, rfl⟩
    exact ⟨_, h.inv hw, rfl⟩

theorem source_mem {a : F} (ha : a ∈ h.source) : ∃ f, (a, f) ∈ G := by
  obtain ⟨w, hw, rfl⟩ := ha
  exact ⟨w.2, hw⟩

include h

theorem dist_eq {w v} (hw : w ∈ G) (hv : v ∈ G) (x) :
    dist (w.2 x) (v.2 x) = dist w.1 v.1 ^ c x := by
  simp only [dist_eq_norm]
  exact h.scale (G.sub_mem hw hv) x

theorem unique {a f g} (hf : (a, f) ∈ G) (hg : (a, g) ∈ G) : f = g := by
  ext x
  simpa [Real.zero_rpow (h.pos.at_x x).ne'] using h.dist_eq hf hg x

theorem extends_ring {K : Type} [CommRing K] (e : K →+* F)
    (mem : ∀ a, e a ∈ h.source) :
    ∃ u : S → K →+* F, ∀ a, (e a, fun x => u x a) ∈ G := by
  choose f hf using fun a => h.source_mem (mem a)
  let u (x : S) : K →+* F :=
    { toFun := fun a => f a x
      map_zero' := by
        have hz : f 0 = 0 := h.unique (hf 0) (by rw [map_zero]; exact G.zero_mem)
        simp [hz]
      map_one' := by
        have ho : f 1 = 1 := h.unique (hf 1) (by rw [map_one]; exact G.one_mem)
        simp [ho]
      map_add' := fun a b => by
        have eq : f (a + b) = f a + f b :=
          h.unique (hf _) (by rw [map_add]; exact G.add_mem (hf a) (hf b))
        simp [eq]
      map_mul' := fun a b => by
        have eq : f (a * b) = f a * f b :=
          h.unique (hf _) (by rw [map_mul]; exact G.mul_mem (hf a) (hf b))
        simp [eq] }
  exact ⟨u, hf⟩

omit h

private theorem small (hc : Positive c) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ r, 0 ≤ r → r < η → ∀ x, r ^ c x < ε := by
  obtain ⟨δ, hδ, hc⟩ := hc
  refine ⟨min 1 (ε ^ δ⁻¹), lt_min one_pos (Real.rpow_pos_of_pos hε _), fun r hr h x => ?_⟩
  obtain ⟨hr1, hrε⟩ := lt_min_iff.mp h
  rcases hr.eq_or_lt with rfl | hr0
  · rwa [Real.zero_rpow (hδ.trans_le (hc x)).ne']
  exact (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (hc x)).trans_lt
    ((Real.rpow_lt_rpow hr hrε hδ).trans_eq (Real.rpow_inv_rpow hε.le hδ.ne'))

include h

open Filter Topology

theorem closure_graph (u : Uniform R) : Graph R c G.topologicalClosure := by
  let s := (G : Set (F × (S → F)))
  have sc {w} (hw : w ∈ G.topologicalClosure) (x : S) : ‖w.2 x‖ = ‖w.1‖ ^ c x :=
    closure_minimal (s := s) (t := {w | ‖w.2 x‖ = ‖w.1‖ ^ c x}) (fun _ hw => h.scale hw x)
      (isClosed_eq ((continuous_apply _).comp continuous_snd).norm
        (continuous_fst.norm.rpow_const fun _ => Or.inr (h.pos.at_x x).le)) hw
  refine ⟨h.pos, ?_, sc, ?_⟩
  · intro w hw
    apply u.closed
    intro ε hε
    obtain ⟨η, hη, lt⟩ := small h.pos hε
    obtain ⟨v, hv, hsub⟩ : ∃ v ∈ s, ‖w.1 - v.1‖ < η := by
      obtain ⟨v, hsub, hv⟩ := (mem_closure_iff (s := s)).mp hw {v | ‖w.1 - v.1‖ < η}
        (isOpen_lt (continuous_const.sub continuous_fst).norm continuous_const)
        (show ‖w.1 - w.1‖ < η by simpa)
      exact ⟨_, hv, hsub⟩
    refine ⟨v.2, h.analytic hv, fun x => ?_⟩
    have d := sc (G.topologicalClosure.sub_mem hw (G.le_topologicalClosure hv)) x
    exact d.trans_le (lt _ (norm_nonneg _) hsub x).le
  · intro w hw
    by_cases z : w.1 = 0
    · have : w.2 = 0 := funext fun x => by
        simpa [z, Real.zero_rpow (h.pos.at_x x).ne'] using sc hw x
      have eq : w.2⁻¹ = 0 := by ext x; simp [this]
      rw [eq, z, inv_zero]
      exact G.topologicalClosure.zero_mem
    have : (𝓝[s] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
    have tw : Tendsto (fun a : F × (S → F) => (a.1⁻¹, a.2⁻¹)) (𝓝[s] w) (𝓝 (w.1⁻¹, w.2⁻¹)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine ((continuous_fst.tendsto w).inv₀ z).prodMk_nhds <|
        tendsto_pi_nhds.mpr fun x => ?_
      refine (((continuous_apply x).comp continuous_snd).tendsto w).inv₀ ?_
      exact norm_ne_zero_iff.mp <| (sc hw x).trans_ne
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr z) _).ne'
    apply G.isClosed_topologicalClosure.mem_of_tendsto tw
    exact eventually_mem_nhdsWithin.mono fun a ha => G.le_topologicalClosure (h.inv ha)

omit h

theorem closed_source [CompleteSpace F] (hm : Maximal (Graph R c) G) (u : Uniform R) :
    IsClosed (hm.prop.source : Set F) := by
  have h := hm.prop
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨v, hv, tv⟩ := mem_closure_iff_seq_limit.mp ha
  choose f hf using fun n => h.source_mem (hv n)
  have lim (x : S) : ∃ b, Tendsto (fun n => f n x) atTop (𝓝 b) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨η, hη, lt⟩ := small h.pos he
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp tv.cauchySeq η hη
    exact ⟨N, fun m hm n hn => (h.dist_eq (hf m) (hf n) x).trans_lt
      (lt _ dist_nonneg (hN m hm n hn) x)⟩
  choose g hg using lim
  have hgmem : (a, g) ∈ G.topologicalClosure :=
    G.isClosed_topologicalClosure.mem_of_tendsto (tv.prodMk_nhds (tendsto_pi_nhds.mpr hg))
      (Eventually.of_forall (fun n => G.le_topologicalClosure (hf n)))
  exact ⟨_, hm.2 (h.closure_graph u) G.le_topologicalClosure hgmem, rfl⟩

theorem of_field {K : Type} [Field K] (hc : Positive c) (i : K →+* F) (e : S → K →+* F)
    (ha : ∀ a, (fun x => e x a) ∈ R)
    (hs : ∀ a x, ‖e x a‖ = ‖i a‖ ^ c x) :
    ∃ G', Graph R c G' ∧ ∀ a, (i a, fun x => e x a) ∈ G' := by
  let f : K →+* F × (S → F) := i.prod (RingHom.pi e)
  refine ⟨f.range, ⟨hc, ?_, ?_, ?_⟩, fun a => ⟨a, rfl⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact ha a
  · rintro _ ⟨a, rfl⟩
    exact hs a
  · rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, Prod.ext (map_inv₀ i a) (funext fun x => map_inv₀ (e x) a)⟩

end Graph
end OAI.NumberTheory.Langlands.Param
