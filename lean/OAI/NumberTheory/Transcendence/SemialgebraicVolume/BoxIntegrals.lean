module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.Quadrature
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Box integrals

The ring and integration closure lemmas for the basic Box class.
Over a set `s`, `BoxOn s f` asks for a **single** representation
working on a neighborhood of the whole set. We can glue across a
chain for purposes of analyticity but don't tacitly assume the
representations glue.
-/

public section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume

open Set Filter Topology Geo

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [SACoord X]
  {f g : X → ℂ} {s : Set X} {x : X}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [SACoord Y]
  {y : Y} {u : Set Y} {p : Y → X}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : X × (ι → ℂ) → ℂ}

namespace Rep

lemma mono (h : Rep s f F) {s' : Set X} (hs : s' ⊆ s) : Rep s' f F :=
  ⟨h.1, h.2.1.mono (prod_mono hs Subset.rfl), h.2.2.filter_mono (nhdsSet_mono hs)⟩

lemma congr (h : Rep s f F) (e : f =ᶠ[𝓝ˢ s] g) : Rep s g F :=
  ⟨h.1, h.2.1, e.symm.trans h.2.2⟩

lemma eq (h : Rep s f F) (hx : x ∈ s) : f x = quad (fun t ↦ F (x,t)) :=
  (eventually_nhdsSet_iff_forall.mp h.2.2 x hx).self_of_nhds

lemma ev_fiber (h : Rep s f F) :
    ∀ᶠ x in 𝓝ˢ s, ∀ t ∈ ccube ι, AnalyticAt ℂ F (x,t) :=
  eventually_fiber_set (compact_ccube _) <|
    eventually_nhdsSet_iff_forall.mpr fun z hz ↦
      (h.2.1 z hz).eventually_analyticAt

lemma ev_cont (h : Rep s f F) :
    ∀ᶠ x in 𝓝ˢ s, ContinuousOn (fun t ↦ F (x,t)) (ccube ι) :=
  h.ev_fiber.mono fun x hx t ht ↦
    ((hx t ht).continuousAt.comp (f := fun t ↦ (x,t))
      (continuous_const.prodMk continuous_id').continuousAt).continuousWithinAt

lemma exists_open (h : Rep s f F) :
    ∃ t, IsOpen t ∧ s ⊆ t ∧ Rep t f F := by
  obtain ⟨t, ot, st, ht⟩ := mem_nhdsSet_iff_exists.mp (h.ev_fiber.and h.2.2)
  exact ⟨t, ot, st, h.1, fun _ hz ↦ (ht hz.1).1 _ hz.2, by
    rw [ot.nhdsSet_eq]
    exact fun _ hx ↦ (ht hx).2⟩

lemma comp (h : Rep s f F) (hp : SA ∅ p)
    (ha : AnalyticOnNhd ℂ p u) (hm : MapsTo p u s) :
    Rep u (fun y ↦ f (p y)) (fun z ↦ F (p z.1, z.2)) := by
  refine ⟨h.1.comp (by sadef),
    h.2.1.comp (s := u ×ˢ ccube ι) (f := fun z ↦ (p z.1, z.2))
      (fun z hz ↦ ((ha _ hz.1).comp analyticAt_fst).prod analyticAt_snd)
      (fun _ hz ↦ ⟨hm hz.1, hz.2⟩), ?_⟩
  exact eventually_nhdsSet_iff_forall.mpr fun y hy ↦ (ha y hy).continuousAt.eventually
    (eventually_nhdsSet_iff_forall.mp h.2.2 _ (hm hy))

private lemma over (h : Rep s f F) (j : ι → κ)
    (he : ∀ g, quad (fun t ↦ g (t ∘ j)) = quad g) :
    Rep s f (fun z ↦ F (z.1, z.2 ∘ j)) :=
  ⟨h.1.comp (by unfold Function.comp; sadef),
    h.2.1.comp (s := s ×ˢ ccube κ) (f := fun z ↦ (z.1, z.2 ∘ j))
      (fun _ _ ↦ analyticAt_fst.prod (analyticAt_pi_iff.mpr
        fun i ↦ analyticAt_pi_iff.mp analyticAt_snd (j i)))
      (fun _ hz ↦ ⟨hz.1, select_ccube hz.2 _⟩),
    h.2.2.mono fun x e ↦ e.trans (he (fun t ↦ F (x,t))).symm⟩

lemma reindex (h : Rep s f F) (e : ι ≃ κ) :
    Rep s f (fun z ↦ F (z.1, z.2 ∘ e)) :=
  h.over _ fun _ ↦ quad_reindex ..

lemma boxOn (h : Rep s f F) : BoxOn s f :=
  ⟨_, _, h.reindex (Fintype.equivFin _)⟩

lemma inl (h : Rep s f F) (κ : Type*) [Fintype κ] :
    Rep s f (fun z : X × (ι ⊕ κ → ℂ) ↦ F (z.1, z.2 ∘ Sum.inl)) :=
  h.over _ quad_inl

lemma inr (h : Rep s f F) (κ : Type*) [Fintype κ] :
    Rep s f (fun z : X × (κ ⊕ ι → ℂ) ↦ F (z.1, z.2 ∘ Sum.inr)) :=
  h.over _ quad_inr

lemma neg (h : Rep s f F) :
    Rep s (fun x ↦ -f x) (fun z ↦ -F z) :=
  ⟨h.1.neg, h.2.1.neg, h.2.2.mono fun _ e ↦
    (congrArg Neg.neg e).trans (quad_neg _).symm⟩

lemma add {G : X × (ι → ℂ) → ℂ} (hf : Rep s f F) (hg : Rep s g G) :
    Rep s (fun x ↦ f x + g x) (fun z ↦ F z + G z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  filter_upwards [hf.2.2, hg.2.2, hf.ev_cont, hg.ev_cont] with x ex ey cx cy
  rw [ex, ey]
  exact (quad_add cx cy).symm

lemma mul {G : X × (κ → ℂ) → ℂ} (hf : Rep s f F) (hg : Rep s g G) :
    Rep s (fun x ↦ f x * g x)
      (fun z ↦ F (z.1, z.2 ∘ Sum.inl) * G (z.1, z.2 ∘ Sum.inr)) := by
  have hf' := hf.inl κ
  have hg' := hg.inr ι
  refine ⟨hf'.1.mul hg'.1, hf'.2.1.mul hg'.2.1, ?_⟩
  filter_upwards [hf.2.2, hg.2.2] with x ex ey
  rw [ex, ey]
  exact (quad_merge_mul _ _).symm

lemma integrate {G : (X × (ι → ℂ)) × (κ → ℂ) → ℂ}
    (h : Rep (s ×ˢ ccube ι) F G) :
    Rep s (fun x ↦ quad (fun t ↦ F (x,t)))
      (fun z ↦ G ((z.1, z.2 ∘ Sum.inl), z.2 ∘ Sum.inr)) := by
  let p (z : X × (ι ⊕ κ → ℂ)) := ((z.1, z.2 ∘ Sum.inl), z.2 ∘ Sum.inr)
  refine ⟨h.1.comp (show SA ∅ p by unfold p Function.comp; sadef),
    h.2.1.comp (f := p) ?_
      (fun _ hz ↦ ⟨⟨hz.1, select_ccube hz.2 _⟩, select_ccube hz.2 _⟩), ?_⟩
  · exact fun _ _ ↦ (analyticAt_fst.prod (analyticAt_pi_iff.mpr
        fun i ↦ analyticAt_pi_iff.mp analyticAt_snd (Sum.inl i))).prod
      (analyticAt_pi_iff.mpr fun j ↦ analyticAt_pi_iff.mp analyticAt_snd (Sum.inr j))
  · filter_upwards [eventually_fiber_set (compact_ccube _) (h.ev_fiber.and h.2.2)]
      with x hx
    have cc : ContinuousOn (fun z ↦ G ((x,z.1),z.2)) (ccube ι ×ˢ ccube κ) :=
      fun _ hz ↦ (((hx _ hz.1).1 _ hz.2).continuousAt.comp
        (f := fun z : (ι → ℂ) × (κ → ℂ) ↦ ((x,z.1),z.2))
        ((continuous_const.prodMk continuous_fst).prodMk
          continuous_snd).continuousAt).continuousWithinAt
    exact Eq.trans (quad_congr (fun _ ht ↦ (hx _ ht).2)) (quad_merge cc).symm

end Rep

namespace BoxOn

lemma mono (h : BoxOn s f) {s' : Set X} (hs : s' ⊆ s) : BoxOn s' f := by
  obtain ⟨_, _, h⟩ := h
  exact (h.mono hs).boxOn

lemma congr (h : BoxOn s f) (e : f =ᶠ[𝓝ˢ s] g) : BoxOn s g := by
  obtain ⟨_, _, h⟩ := h
  exact (h.congr e).boxOn

lemma boxAt (h : BoxOn s f) (hx : x ∈ s) : BoxAt x f :=
  h.mono (singleton_subset_iff.mpr hx)

lemma exists_open (h : BoxOn s f) :
    ∃ t, IsOpen t ∧ s ⊆ t ∧ BoxOn t f := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, o, sub, h⟩ := h.exists_open
  exact ⟨_, o, sub, h.boxOn⟩

lemma eventually (h : BoxOn s f) : ∀ᶠ x in 𝓝ˢ s, BoxAt x f := by
  obtain ⟨_, o, sub, h⟩ := h.exists_open
  exact eventually_nhdsSet_iff_forall.mpr fun _ hx ↦
    eventually_of_mem (o.mem_nhds (sub hx)) fun _ ↦ h.boxAt

lemma analyticOnNhd [FiniteDimensional ℂ X] (h : BoxOn s f) :
    AnalyticOnNhd ℂ f s := by
  obtain ⟨_, _, h⟩ := h
  exact fun x hx ↦ (analyticAt_quad (fun _ ht ↦ h.2.1 _ ⟨hx, ht⟩)).congr
    (EventuallyEq.symm (eventually_nhdsSet_iff_forall.mp h.2.2 x hx))

lemma comp (h : BoxOn s f) (hp : SA ∅ p)
    (ha : AnalyticOnNhd ℂ p u) (hm : MapsTo p u s) :
    BoxOn u (fun y ↦ f (p y)) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.comp hp ha hm).boxOn

lemma of_sa (h : SA ∅ f) (ha : AnalyticOnNhd ℂ f s) : BoxOn s f :=
  ⟨0, fun z ↦ f z.1, h.comp SA.self.fst,
    fun _ hz ↦ (ha _ hz.1).comp analyticAt_fst,
    Eventually.of_forall fun _ ↦ (quad_const _).symm⟩

lemma const {c : ℂ} (hc : SA.Const ∅ c) : BoxOn s (fun _ ↦ c) :=
  of_sa (SA.const hc) fun _ _ ↦ analyticAt_const

lemma I : BoxOn s (fun _ ↦ Complex.I) :=
  of_sa SA.complex_I fun _ _ ↦ analyticAt_const

lemma zero : BoxOn s (fun _ ↦ 0) := of_sa SA.zero fun _ _ ↦ analyticAt_const

lemma one : BoxOn s (fun _ ↦ 1) := of_sa SA.one fun _ _ ↦ analyticAt_const

lemma ratCast (q : ℚ) : BoxOn s (fun _ ↦ q) :=
  of_sa (by sadef) fun _ _ ↦ analyticAt_const

lemma proj {s : Set (ι → ℂ)} (i : ι) : BoxOn s (fun z ↦ z i) :=
  of_sa (by sadef) fun _ _ ↦ analyticAt_pi_iff.mp analyticAt_id i

lemma neg (h : BoxOn s f) : BoxOn s (fun x ↦ -f x) := by
  obtain ⟨_, _, h⟩ := h
  exact h.neg.boxOn

lemma add (hf : BoxOn s f) (hg : BoxOn s g) :
    BoxOn s (fun x ↦ f x + g x) := by
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  exact ((hf.inl _).add (hg.inr _)).boxOn

lemma mul (hf : BoxOn s f) (hg : BoxOn s g) :
    BoxOn s (fun x ↦ f x * g x) := by
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  exact (hf.mul hg).boxOn

lemma sub (hf : BoxOn s f) (hg : BoxOn s g) :
    BoxOn s (fun x ↦ f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma pow (hf : BoxOn s f) (n : ℕ) : BoxOn s (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma sum {α : Type*} {t : Finset α} {f : α → X → ℂ}
    (hf : ∀ i ∈ t, BoxOn s (f i)) :
    BoxOn s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert a t hat ih =>
    rw [Finset.forall_mem_insert] at hf
    simpa only [Finset.sum_insert hat] using hf.1.add (ih hf.2)

lemma prod {α : Type*} {t : Finset α} {f : α → X → ℂ}
    (hf : ∀ i ∈ t, BoxOn s (f i)) :
    BoxOn s (fun x ↦ ∏ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one
  | @insert a t hat ih =>
    rw [Finset.forall_mem_insert] at hf
    simpa only [Finset.prod_insert hat] using hf.1.mul (ih hf.2)

lemma integrate (h : BoxOn (s ×ˢ ccube ι) F) :
    BoxOn s (fun x ↦ quad (fun t ↦ F (x,t))) := by
  obtain ⟨_, _, h⟩ := h
  exact h.integrate.boxOn

lemma integral {F : X × ℂ → ℂ}
    (h : BoxOn (s ×ˢ (Complex.ofReal '' Icc 0 1)) F) :
    BoxOn s (fun x ↦ ∫ t in (0:ℝ)..1, F (x,t)) := by
  have H : BoxOn (s ×ˢ ccube (Fin 1)) (fun z ↦ F (z.1, z.2 0)) := h.comp
    (p := fun z : X × (Fin 1 → ℂ) ↦ (z.1, z.2 0)) (by sadef)
    (fun _ _ ↦ analyticAt_fst.prod (analyticAt_pi_iff.mp analyticAt_snd 0))
    (fun _ hz ↦ ⟨hz.1, mem_ccube.mp hz.2 0⟩)
  exact H.integrate.congr (Eventually.of_forall fun x ↦
    quad_unique (fun t ↦ F (x,t)) 0)

end BoxOn

namespace BoxAt

lemma boxOn (h : BoxAt x f) : BoxOn {x} f := h

lemma congr (h : BoxAt x f) (e : f =ᶠ[𝓝 x] g) : BoxAt x g :=
  h.boxOn.congr (by simpa only [nhdsSet_singleton])

lemma analyticAt [FiniteDimensional ℂ X] (h : BoxAt x f) : AnalyticAt ℂ f x :=
  h.boxOn.analyticOnNhd _ rfl

lemma exists_boxOn (h : BoxAt x f) : ∃ s ∈ 𝓝 x, BoxOn s f := by
  obtain ⟨_,o,s,h⟩ := h.boxOn.exists_open
  exact ⟨_, o.mem_nhds (s rfl), h⟩

lemma eventually (h : BoxAt x f) : ∀ᶠ x in 𝓝 x, BoxAt x f := by
  simpa only [nhdsSet_singleton] using h.boxOn.eventually

lemma comp (h : BoxAt (p y) f) (hp : SA ∅ p)
    (ha : AnalyticAt ℂ p y) :
    BoxAt y (fun z ↦ f (p z)) :=
  h.boxOn.comp hp (by rintro _ rfl; exact ha) (by rintro _ rfl; rfl)

lemma comp_of_eq (h : BoxAt x f) (hp : SA ∅ p)
    (ha : AnalyticAt ℂ p y) (e : p y = x) :
    BoxAt y (fun z ↦ f (p z)) := by
  subst x
  exact h.comp hp ha

lemma reindex {f : (ι → ℂ) → ℂ} {x : κ → ℂ} (j : ι → κ)
    (h : BoxAt (x ∘ j) f) : BoxAt x (fun z ↦ f (z ∘ j)) :=
  h.comp (p := fun z ↦ z ∘ j) (by unfold Function.comp; sadef)
    (analyticAt_pi_iff.mpr fun _ ↦ analyticAt_pi_iff.mp analyticAt_id _)

lemma of_sa (h : SA ∅ f) (ha : AnalyticAt ℂ f x) : BoxAt x f :=
  BoxOn.of_sa h (by rintro _ rfl; exact ha)

lemma const {c : ℂ} (hc : SA.Const ∅ c) : BoxAt x (fun _ ↦ c) :=
  BoxOn.const hc

lemma I : BoxAt x (fun _ ↦ Complex.I) := BoxOn.I

lemma zero : BoxAt x (fun _ ↦ 0) := BoxOn.zero

lemma one : BoxAt x (fun _ ↦ 1) := BoxOn.one

lemma ratCast (q : ℚ) : BoxAt x (fun _ ↦ q) := BoxOn.ratCast q

lemma proj {x : ι → ℂ} (i : ι) : BoxAt x (fun z ↦ z i) := BoxOn.proj i

lemma neg (h : BoxAt x f) : BoxAt x (fun z ↦ -f z) :=
  h.boxOn.neg

lemma add (hf : BoxAt x f) (hg : BoxAt x g) : BoxAt x (fun z ↦ f z + g z) :=
  hf.boxOn.add hg.boxOn

lemma mul (hf : BoxAt x f) (hg : BoxAt x g) : BoxAt x (fun z ↦ f z * g z) :=
  hf.boxOn.mul hg.boxOn

lemma sub (hf : BoxAt x f) (hg : BoxAt x g) : BoxAt x (fun z ↦ f z - g z) :=
  hf.boxOn.sub hg.boxOn

lemma pow (hf : BoxAt x f) (n : ℕ) : BoxAt x (fun z ↦ f z ^ n) :=
  hf.boxOn.pow n

lemma sum {α : Type*} {t : Finset α} {f : α → X → ℂ}
    (hf : ∀ i ∈ t, BoxAt x (f i)) :
    BoxAt x (fun z ↦ ∑ i ∈ t, f i z) := BoxOn.sum hf

lemma prod {α : Type*} {t : Finset α} {f : α → X → ℂ}
    (hf : ∀ i ∈ t, BoxAt x (f i)) :
    BoxAt x (fun z ↦ ∏ i ∈ t, f i z) := BoxOn.prod hf

end BoxAt

end OAI.NumberTheory.Transcendence.SemialgebraicVolume
