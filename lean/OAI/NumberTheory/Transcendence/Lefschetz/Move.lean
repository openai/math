module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # A local condition for transporting fibres

Around each point we ask for a continuous operation moving points to nearby fibres
(preserving a given stratum). This implies strong cohomological consequences
for proper maps. We introduce this condition `CanMove` and prove basic properties.
It is local, satisfied if we have product charts, and amenable to pullback.
-/
@[expose] public section

open Set Filter Topology

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace C]
    {f : X → B} {s : Set X} {x : X}

/-- A local condition for the map `f`: there is a continuous operation moving
a point near `x` over to a given fibre of `f` (nearby), fixing the point if it's
already in that fibre, respecting membership/nonmembership in `s`. -/
def CanMove (f : X → B) (s : Set X) (x : X) : Prop :=
  ∃ N ∈ 𝓝 (x, f x), ∃ g, ContinuousOn g N ∧
    ∀ p ∈ N, f (g p) = p.2 ∧ (g p ∈ s ↔ p.1 ∈ s) ∧ (p.2 = f p.1 → g p = p.1)

namespace CanMove

/-- Reformulation via germs. -/
lemma iff_exists : CanMove f s x ↔
    ∃ g, ∀ᶠ p in 𝓝 (x, f x), ContinuousAt g p ∧ f (g p) = p.2 ∧
      (g p ∈ s ↔ p.1 ∈ s) ∧ (p.2 = f p.1 → g p = p.1) := by
  constructor
  · rintro ⟨N, hN, g, cg, hg⟩
    refine ⟨g, ?_⟩
    filter_upwards [eventually_eventually_nhds.mpr hN] with p hp
    exact ⟨cg.continuousAt hp, hg p (mem_of_mem_nhds hp)⟩
  · rintro ⟨g, h⟩
    exact ⟨_, h, g, fun _ hp ↦ hp.1.continuousWithinAt, fun _ hp ↦ hp.2⟩

lemma eventually (h : CanMove f s x) (cf : ContinuousAt f x) :
    ∀ᶠ x' in 𝓝 x, CanMove f s x' := by
  obtain ⟨N, hN, g, hg⟩ := h
  filter_upwards [(continuousAt_id.prodMk_nhds cf).eventually (eventually_eventually_nhds.mpr hN)]
    with x' hx'
  exact ⟨N, hx', g, hg⟩

lemma congr (h : CanMove f s x) {f' : X → B} {s' : Set X}
    (hf : f =ᶠ[𝓝 x] f') (hs : ∀ᶠ y in 𝓝 x, y ∈ s ↔ y ∈ s') : CanMove f' s' x := by
  obtain ⟨g, hg⟩ := iff_exists.mp h
  obtain ⟨cg, -, -, gx⟩ := hg.self_of_nhds
  have hgx : Tendsto g (𝓝 (x, f x)) (𝓝 x) := by simpa [gx rfl] using cg.tendsto
  have hpx : Tendsto Prod.fst (𝓝 (x, f x)) (𝓝 x) := continuous_fst.continuousAt
  refine iff_exists.mpr ⟨g, ?_⟩
  rw [← hf.eq_of_nhds]
  filter_upwards [hg, hgx.eventually hs, hpx.eventually hs,
      hgx.eventually hf, hpx.eventually hf] with p hgp eq₁ eq₂ eq₃ eq₄
  rwa [← eq₁, ← eq₂, ← eq₃, ← eq₄]

lemma empty (h : CanMove f s x) : CanMove f ∅ x := by
  obtain ⟨N, hN, g, cg, hg⟩ := h
  exact ⟨N, hN, g, cg, fun p hp ↦ ⟨(hg p hp).1, Iff.rfl, (hg p hp).2.2⟩⟩

lemma compl (h : CanMove f s x) : CanMove f sᶜ x := by
  obtain ⟨N, hN, g, cg, hg⟩ := h
  exact ⟨N, hN, g, cg, fun p hp ↦ ⟨(hg p hp).1, not_congr (hg p hp).2.1, (hg p hp).2.2⟩⟩

/-- Pullback through a locally split square (compatible with the given strata).

In the square with horizontal arrows `i`, `j`, we want to deduce the property
for the left side (`f`) from the property for the right side (`q`).
We ask for a map `r` locally retracting the induced map into the pullback,
over the base. -/
lemma of_split {i : X → Y} {j : B → C} {t : Set Y} {q : Y → C}
    (h : CanMove q t (i x))
    (hi : ∀ᶠ z in 𝓝 x, ContinuousAt i z ∧ q (i z) = j (f z) ∧ (i z ∈ t ↔ z ∈ s))
    (hj : ∀ᶠ b in 𝓝 (f x), ContinuousAt j b)
    (r : Y × B → X)
    (hr : ∀ᶠ y in 𝓝 (i x, f x), q y.1 = j y.2 →
      ContinuousWithinAt r {z | q z.1 = j z.2} y ∧
      f (r y) = y.2 ∧ (r y ∈ s ↔ y.1 ∈ t))
    (hl : ∀ᶠ z in 𝓝 x, r (i z, f z) = z) :
    CanMove f s x := by
  obtain ⟨g, hg⟩ := iff_exists.mp h
  let k (p : X × B) := (i p.1, j p.2)
  have c₁ : Tendsto Prod.fst (𝓝 (x, f x)) (𝓝 x) := continuous_fst.continuousAt
  have c₂ : Tendsto Prod.snd (𝓝 (x, f x)) (𝓝 (f x)) := continuous_snd.continuousAt
  have ck : ∀ᶠ p in 𝓝 (x, f x), ContinuousAt k p := by
    filter_upwards [c₁.eventually hi, c₂.eventually hj] with p hi' hj'
    exact (hi'.1.comp continuousAt_fst).prodMk (hj'.comp continuousAt_snd)
  rw [hi.self_of_nhds.2.1] at hg
  have H := ck.self_of_nhds.tendsto.eventually hg
  let l (p : X × B) := (g (k p), p.2)
  have hl₁ : ∀ᶠ p in 𝓝 (x, f x), q (l p).1 = j (l p).2 := H.mono fun _ h' ↦ h'.2.1
  have cl : ∀ᶠ p in 𝓝 (x, f x), ContinuousAt l p := by
    filter_upwards [ck, H] with p ck' cg'
    exact (cg'.1.comp ck').prodMk continuousAt_snd
  have cl₀ := cl.self_of_nhds.tendsto
  rw [show l (x, f x) = (i x, f x) from Prod.ext
    (H.self_of_nhds.2.2.2 hi.self_of_nhds.2.1.symm) rfl] at cl₀
  refine iff_exists.mpr ⟨r ∘ l, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hl₁, cl, H, cl₀.eventually hr,
    c₁.eventually hi, c₁.eventually hl] with p hl₁' cl' H' hr' hi' hl'
  have ⟨cr, eq₁, eq₂⟩ := hr' hl₁'.self_of_nhds
  refine ⟨cr.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cl', hl₁'⟩), eq₁,
    eq₂.trans (H'.2.2.1.trans hi'.2.2), fun hp ↦ ?_⟩
  have hgp : (k p).2 = q (k p).1 := (congrArg j hp).trans hi'.2.1.symm
  simpa only [Function.comp_apply, show l p = (i p.1, f p.1) from
    Prod.ext (H'.2.2.2 hgp) hp] using hl'

lemma of_chart (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source)
    {t : Set Y} {q : Y → B} (h : CanMove q t (e x))
    (he : ∀ᶠ z in 𝓝 x, q (e z) = f z ∧ (e z ∈ t ↔ z ∈ s)) :
    CanMove f s x := by
  have hs := e.open_source.eventually_mem hx
  have ht := e.open_target.eventually_mem (e.map_source hx)
  have ce : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))).tendsto
  refine h.of_split (j := id) ?_ (.of_forall (fun _ ↦ continuousAt_id))
    (fun y ↦ e.symm y.1) ?_ (hs.mono fun z hz ↦ e.left_inv hz)
  · filter_upwards [hs, he] with z hz hez
    exact ⟨e.continuousOn.continuousAt (e.open_source.mem_nhds hz), hez⟩
  · have c₁ : Tendsto Prod.fst (𝓝 (e x, f x)) (𝓝 (e x)) := continuous_fst.continuousAt
    filter_upwards [c₁.eventually ht, c₁.eventually (ce.eventually he)] with y hy hey hy'
    rw [e.right_inv hy] at hey
    exact ⟨((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)).comp
      continuousAt_fst).continuousWithinAt, hey.1.symm.trans hy', hey.2.symm⟩

lemma fst (s : Set X) (p : B × X) :
    CanMove Prod.fst (Prod.snd ⁻¹' s) p := by
  refine ⟨univ, univ_mem, fun q ↦ (q.2, q.1.2),
    (continuous_snd.prodMk continuous_fst.snd).continuousOn, ?_⟩
  exact fun _ _ ↦ ⟨rfl, Iff.rfl, fun e ↦ Prod.ext e rfl⟩

lemma snd (s : Set X) (p : X × B) :
    CanMove Prod.snd (Prod.fst ⁻¹' s) p := by
  refine ⟨univ, univ_mem, fun q ↦ (q.1.1, q.2),
    (continuous_fst.fst.prodMk continuous_snd).continuousOn, ?_⟩
  exact fun _ _ ↦ ⟨rfl, Iff.rfl, fun e ↦ Prod.ext rfl e⟩

lemma of_prod_left (e : OpenPartialHomeomorph X (B × Y)) (hx : x ∈ e.source)
    (t : Set Y)
    (he : ∀ᶠ z in 𝓝 x, (e z).1 = f z ∧ ((e z).2 ∈ t ↔ z ∈ s)) :
    CanMove f s x :=
  of_chart e hx (fst t _) he

lemma of_prod_right (e : OpenPartialHomeomorph X (Y × B)) (hx : x ∈ e.source)
    (t : Set Y)
    (he : ∀ᶠ z in 𝓝 x, (e z).2 = f z ∧ ((e z).1 ∈ t ↔ z ∈ s)) :
    CanMove f s x :=
  of_chart e hx (snd t _) he

/-- Stability under pullback. -/
lemma pullback {i : X → Y} {j : B → C} {t : Set Y} {q : Y → C}
    (h : CanMove q t (i x)) (cj : Continuous j) (hc : ∀ z, q (i z) = j (f z))
    (he : IsEmbedding (fun z ↦ (i z, f z)))
    (hs : ∀ y b, q y = j b → ∃ z, i z = y ∧ f z = b) :
    CanMove f (i ⁻¹' t) x := by
  classical
  let k (z : X) := (i z, f z)
  let : Nonempty X := ⟨x⟩
  let r := Function.invFun k
  have l : Function.LeftInverse r k := Function.leftInverse_invFun he.injective
  let S := {p : Y × B | q p.1 = j p.2}
  have rr (p : Y × B) (hp : p ∈ S) : k (r p) = p := by
    obtain ⟨z, hz, hz'⟩ := hs p.1 p.2 hp
    rw [← show k z = p from Prod.ext hz hz', l z]
  have cr : ContinuousOn r S := he.isInducing.continuousOn_iff.mpr
    (continuousOn_id.congr fun p hp ↦ rr p hp)
  refine h.of_split (.of_forall fun z ↦ ⟨he.continuous.fst.continuousAt, hc z, Iff.rfl⟩)
    (.of_forall fun _ ↦ cj.continuousAt) r (.of_forall ?_) (.of_forall l)
  intro p hp
  exact ⟨cr p hp, congrArg Prod.snd (rr p hp), show i (r p) ∈ t ↔ _ by
    rw [show i (r p) = p.1 from congrArg Prod.fst (rr p hp)]⟩

lemma pullback_subtype {j : B → C} {t : Set Y} {q : Y → C}
    {p : {p : Y × B // q p.1 = j p.2}} (h : CanMove q t p.1.1) (cj : Continuous j) :
    CanMove (fun z ↦ z.val.2) ((fun z ↦ z.val.1) ⁻¹' t) p :=
  pullback h cj (fun z ↦ z.2) IsEmbedding.subtypeVal
    (fun y b h ↦ ⟨⟨(y, b), h⟩, rfl, rfl⟩)

end CanMove
end OAI.NumberTheory.Transcendence.Betti
