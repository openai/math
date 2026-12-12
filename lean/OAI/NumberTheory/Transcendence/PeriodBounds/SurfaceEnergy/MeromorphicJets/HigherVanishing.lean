module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.CechComplex
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.Betti.Subdivision

/-!
# Higher cohomology

Usual proof by partition of unity and local ∂̄ solve.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric Topology
open Betti.Subdivision

namespace Line.Cech

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
variable {L : Line S} {u : ι → Set S} {m : ℕ} {x : S}

/-! ## Local ∂̄ equation on cochains -/

omit [ChartedSpace ℂ S] [IsSurface S] in
lemma open_meet (ho : ∀ i, IsOpen (u i)) (i : Fin m → ι) :
    IsOpen (Meet u i) := by
  rw [show Meet u i = ⋂ j, u (i j) from ext fun _ => mem_iInter.symm]
  exact isOpen_iInter_of_finite fun j => ho _

lemma draw_zsmul {f a : S → ℂ} (h : L.Draw f a x) (k : ℤ) :
    L.Draw (k • f) (k • a) x := by
  simpa only [Int.cast_smul_eq_zsmul] using h.smul k

lemma draw_d {f a : Co ι (S → ℂ) m}
    (h : ∀ i, ∀ x ∈ Meet u i, L.Draw (f i) (a i) x) (i) (x) (hx : x ∈ Meet u i) :
    L.Draw (d f i) (d a i) x := by
  simp only [d_apply, Betti.altSum]
  exact draw_sum fun _ _ => draw_zsmul (h _ _ (fun _ => hx _)) _

/-! ## Elementary splitting by partition of unity -/

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] in
lemma d_scalar (r : S → ℂ) (g : Co ι (S → ℂ) m) :
    d (fun i => r * g i) = fun i => r * d g i :=
  funext fun _ => (Betti.map_altSum (AddMonoidHom.mulLeft r) _).symm

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] in
lemma cons {j : ι} {i : Fin m → ι} (hj : x ∈ u j) (hx : x ∈ Meet u i) :
    x ∈ Meet u (Fin.cons j i) := by
  intro k
  cases k using Fin.cases with
  | zero => simpa
  | succ k => simpa using hx k

variable [CompactSpace S]

lemma split (ho : ∀ i, IsOpen (u i)) (hc : ∀ x, ∃ i, x ∈ u i)
    (P : (S → ℂ) → S → Prop)
    (h0 : ∀ f x, 0 =ᶠ[𝓝 x] f → P f x)
    (ha : ∀ f g x, P f x → P g x → P (f + g) x)
    (hm : ∀ r f x, Soft r x → P f x → P (r * f) x)
    (g : Co ι (S → ℂ) (m+1))
    (hg : ∀ i, ∀ x ∈ Meet u i, P (g i) x)
    (he : ∀ i, EqOn (d g i) 0 (Meet u i)) :
    ∃ f, (∀ i, ∀ x ∈ Meet u i, P (f i) x) ∧
      ∀ i, EqOn (d f i) (g i) (Meet u i) := by
  obtain ⟨t,ρ,hρ,e⟩ := cuts ho hc
  refine ⟨∑ j : t, fun i => ρ j * cone (j : ι) g i, ?_, ?_⟩
  · intro i x hx
    rw [Finset.sum_apply]
    refine Finset.sum_induction _ (fun f => P f x) (fun _ _ => ha _ _ x)
      (h0 _ _ (EventuallyEq.refl ..)) (fun j _ => ?_)
    by_cases hj : x ∈ u j
    · exact hm _ _ _ ((hρ j).soft _) (hg _ _ (cons hj hx))
    · exact h0 _ _ ((hρ j).off hj |>.mono fun _ hy => by simp [hy])
  · intro i x hx
    rw [map_sum, Finset.sum_apply, ← one_mul (g i), ← e, Finset.sum_mul,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d_scalar, show d (cone (j : ι) g) = g - cone (j : ι) (d g) by
      rw [cone_d, sub_sub_cancel]]
    change ρ j x * (g i x - d g (Fin.cons (j : ι) i) x) = ρ j x * g i x
    by_cases hj : x ∈ u j
    · rw [he _ (cons hj hx), Pi.zero_apply, sub_zero]
    · simp [((hρ j).off hj).eq_of_nhds]

/-! ## Refinement with ∂̄ solves -/

def DiskSolver (L : Line S) (U : Set S) : Prop :=
  ∀ a : S → ℂ, (∀ x, L.Clean a x) → ∃ s, ∀ x ∈ U, L.Draw s a x

omit [CompactSpace S] in
lemma disk (L : Line S) (x : S) : ∃ U ∈ 𝓝 x, DiskSolver L U := by
  obtain ⟨c,e,d,rfl⟩ := L.exists_desk x
  refine ⟨c '' ball 0 5, ?_, fun a ha => ?_⟩
  · rw [← c.map_nhds_eq d.zero]
    exact image_mem_map (ball_mem_nhds 0 (by norm_num))
  · obtain ⟨s,h,-⟩ := d.solve ha
    exact ⟨s, forall_mem_image.mpr (fun z hz => h z (mem_ball_zero_iff.mp hz))⟩

lemma DiskSolver.localize {U V W : Set S} (h : DiskSolver L U) (hv : V ⊆ U)
    (ho : IsOpen W) (hc : closure V ⊆ W)
    (a : S → ℂ) (ha : ∀ x ∈ W, L.Clean a x) :
    ∃ s, ∀ x ∈ V, L.Draw s a x := by
  obtain ⟨r,hr,e⟩ := cutoff isClosed_closure ho hc
  obtain ⟨s,hs⟩ := h (r * a) (fun x => by
    by_cases hx : x ∈ W
    · exact (ha x hx).mul (hr.soft _)
    · exact draw_zero.clean.congr ((hr.off hx).mono fun _ hy => by simp [hy]))
  exact ⟨s, fun x hx => (hs x (hv hx)).right ((e _ (subset_closure hx)).mono
    fun _ hy => by simp [hy])⟩

lemma lift (ho : ∀ i, IsOpen (u i)) (hc : ∀ x, ∃ i, x ∈ u i)
    (b : Co ι (S → ℂ) (m+1))
    (hb : ∀ i, ∀ x ∈ Meet u i, L.Clean (b i) x) :
    ∃ (p : S → ι) (v : S → Set S),
      (∀ x, IsOpen (v x)) ∧
      (∀ x, x ∈ v x) ∧
      (∀ x, v x ⊆ u (p x)) ∧
      ∃ f : Co S (S → ℂ) (m+1), ∀ i, ∀ x ∈ Meet v i, L.Draw (f i) (pull p b i) x := by
  choose p hp using hc
  choose U hU hu using disk L
  choose t ht htc h using fun x => exists_mem_nhds_isClosed_subset
    (inter_mem (hU x) ((ho _).mem_nhds (hp x)))
  let v x := interior (t x)
  refine ⟨p,v,fun _ => isOpen_interior,fun x => mem_interior_iff_mem_nhds.mpr (ht x),
    fun x _ hx => (h x (interior_subset hx)).2, ?_⟩
  suffices ∀ i, ∃ s, ∀ x ∈ Meet v i, L.Draw s (pull p b i) x by
    choose f hf using this
    exact ⟨f,hf⟩
  intro i
  refine (hu (i 0)).localize (V := Meet v i) (fun _ hx => (h _ (interior_subset (hx 0))).1)
    (open_meet ho _) ?_ _ (hb _)
  intro x hx j
  exact (h _ (closure_minimal (fun _ (hy : _ ∈ Meet v i) => interior_subset (hy j)) (htc _) hx)).2

/-! ## Vanishing by diagram chase -/

omit [IsSurface S] [CompactSpace S] in
lemma clean_add {a b : S → ℂ} (ha : L.Clean a x) (hb : L.Clean b x) :
    L.Clean (a + b) x := by
  intro c hx e he
  simpa only [div_eq_mul_inv, add_mul] using! (ha c hx e he).add (hb c hx e he)

lemma vanishes (L : Line S) (n : ℕ) : Vanishes L (n+1) := by
  intro ι u ho hc g hg he
  -- Smooth splitting f
  obtain ⟨f,hf,hfg⟩ := split ho hc L.Smooth (fun _ _ => regular_zero.smooth.congr)
    (fun _ _ _ => Smooth.add) (fun _ _ _ h k => k.mul h)
    g (fun i x hx => (hg i x hx).smooth) he
  -- Its ∂̄ is a cocycle
  let a := L.D ∘ f
  have ha (i) (x) (hx : x ∈ Meet u i) : L.Draw (f i) (a i) x :=
    draw (((open_meet ho i).eventually_mem hx).mono (hf i))
  have he' (i) : EqOn (d a i) 0 (Meet u i) := by
    intro x hx
    rw [← (draw_d ha i x hx).here.2,
      D_congr ((hfg i).eventuallyEq_of_mem ((open_meet ho i).mem_nhds hx))]
    exact (hg _ _ hx).D
  -- Thus image of a lower cochain b of (0,1)-forms
  obtain ⟨b,hb,hba⟩ := split ho hc L.Clean (fun _ _ => draw_zero.clean.congr)
    (fun _ _ _ => clean_add) (fun _ _ _ h k => k.mul h)
    a (fun i x hx => (ha i x hx).clean) he'
  -- Write b as ∂̄r after refinement
  obtain ⟨p,v,hv,cv,hp,r,hr⟩ := lift ho hc b hb
  have sub {m} (i : Fin m → S) : Meet v i ⊆ Meet u (p ∘ i) :=
    fun _ hx j => hp _ (hx j)
  -- Correct f by subtracting d r
  refine ⟨S,p,v,hv,fun x => ⟨x,cv x⟩, hp, pull p f - d r, ?_, ?_⟩
  · intro i x hx
    refine (ha _ _ (sub i hx)).diff ((draw_d hr i x hx).right ?_)
    rw [d_pull]
    exact (hba _).eventuallyEq_of_mem ((open_meet ho _).mem_nhds (sub i hx))
  · intro i
    change EqOn _ (d (pull p f - d r) i) _
    rw [map_sub, d_pull, d_d, sub_zero]
    exact (hfg _).symm.mono (sub i)

end Line.Cech

public theorem Higher.of_prerequisites : Higher :=
  fun _ _ _ _ _ => Line.Cech.vanishes

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
