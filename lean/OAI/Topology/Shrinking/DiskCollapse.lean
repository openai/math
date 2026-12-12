import OAI.Topology.AmbientIsotopy
import OAI.Topology.Shrinking.StarSets

/-!
Collapse a central disk in a product of balls. Under a radial profile condition the image of a
larger compact set is star-shaped, so the entire set is collapsible.
-/

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {K E : Set X}
 {f g : X → X} {r : X → Y} {q : X → Z}

omit [CompactSpace Y] [CompactSpace Z] in
private theorem homeo_of_same_fibers (v : Continuous r) (s : Surjective r) (v' : Continuous q)
    (s' : Surjective q)
    (h : ∀ x y, r x = r y ↔ q x = q y) : ∃ t : Y ≃ₜ Z, ∀ x, t (r x) = q x := by
  let T := CompactGraph.ofImages isCompact_univ r q v.continuousOn v'.continuousOn
    (by rw [image_univ, s.range_eq]) (by rw [image_univ, s'.range_eq]) (fun x _ y _ => h x y)
  exact ⟨((Homeomorph.Set.univ _).symm.trans T.map).trans (Homeomorph.Set.univ _), fun x =>
    T.map_eq (x := ⟨r x, mem_univ _⟩) ⟨x, mem_univ _, rfl, rfl⟩⟩

omit [CompactSpace X] [CompactSpace Y] in
lemma Collapses.image_comap (i : K ⊆ E) (p : Collapses K r) : r ⁻¹' (r '' E) = E := by
  ext x; constructor
  · rintro ⟨u,v,h⟩; rcases (p.fibers u x).mp h with rfl|t; exact v; exact i t.2
  exact (mem_image_of_mem r ·)

omit [CompactSpace Y] in
lemma Collapses.neighborhood (i : K ⊆ E) (p : Collapses K r) {U : Set X} (u : U ∈ 𝓝ˢ E) :
    r '' U ∈ 𝓝ˢ (r '' E) := by
  let V := (r '' (interior U)ᶜ)ᶜ
  have H : V ∈ 𝓝ˢ (r '' E) :=
    ((p.cont.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl).mem_nhdsSet.mpr
    (by
      rintro y ⟨x, g, rfl⟩ ⟨z, m, h⟩; exact m (subset_interior_iff_mem_nhdsSet.mpr u
        (subset_of_eq (p.image_comap i) (show z ∈ r ⁻¹' (r '' E) from ⟨x, g, h.symm⟩))) )
  refine mem_of_superset H ?_; intro x h; obtain ⟨y, rfl⟩ := p.surj x
  by_contra b
  exact h ⟨y, (fun t => b (mem_image_of_mem r (interior_subset t))), rfl⟩

omit [CompactSpace Y] in
lemma Collapses.transport {C : Set (Set X)} (c : AvoidingFamily E C) (i : K ⊆ E)
    (p : Collapses K r) :
    AvoidingFamily (r '' E) ((r '' ·) '' C) := by
  constructor
  · rintro _ ⟨f, t, rfl⟩; exact (c.compact _ t).image p.cont
  · rintro _ ⟨f, t, rfl⟩; refine disjoint_left.mpr ?_
    rintro _ ⟨x, b, rfl⟩ h
    exact disjoint_left.mp (c.disjoint _ t) b (subset_of_eq (p.image_comap i) h)
  intro δ h; obtain ⟨w, k, d⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    p.cont) δ h
  refine ((c.null w k).image (r '' ·)).subset ?_
  rintro c ⟨⟨a, v, rfl⟩, e⟩; refine ⟨a, ⟨v, fun p => e ?_⟩, rfl⟩
  rintro _ ⟨x, t, rfl⟩ _ ⟨y, b, rfl⟩; exact d (p x t y b)

lemma ApproximableOn.comp (a : ApproximableOn K f) (p : ApproximableOn K g) (c : Continuous f) :
    ApproximableOn K (f ∘ g) := by
  intro ε h
  obtain ⟨δ, b, q⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c)
    (ε/2) (half_pos h)
  obtain ⟨j, v, k⟩ := p δ b
  obtain ⟨m, w, f⟩ := a (ε/2) (half_pos h)
  exact ⟨j.trans m, fun x hx => by rw [Homeomorph.trans_apply, show j x = x from v hx, w hx], fun x =>
    (dist_triangle _ _ _).trans_lt (lt_of_lt_of_le (add_lt_add (f (j x)) (q (k x)))
      (le_of_eq (add_halves ε)))⟩

theorem Collapsible.of_collapse (i : K ⊆ E) (p : Collapses K r) (h : Collapsible K)
    (a : Collapsible (r '' E)) :
    Collapsible E := by
  intro C c U u ε hε
  obtain ⟨g, f, j, k, H⟩ :=
    h C ⟨c.compact, fun u m => (c.disjoint u m).mono_right i, c.null⟩ U (nhdsSet_mono i u) ε hε
  obtain ⟨e, d⟩ :=
    homeo_of_same_fibers f.cont f.surj p.cont p.surj (fun x y => (f.fibers x y).trans
        (p.fibers x y).symm)
  obtain ⟨t, v, l⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    e.symm.continuous) ε hε
  obtain ⟨F, v', t', r', R⟩ := a _ (p.transport c i) _ (p.neighborhood i u) t v
  have b (x) (hx : x ∉ U) : e x ∉ r '' U := by
    rw [← show g x = x from k hx, d]
    intro h; exact hx (subset_of_eq (p.image_comap (subset_trans i (subset_of_mem_nhdsSet u))) h)
  let G := e.symm ∘ F ∘ e
  have w (x) : e.symm (F (r x)) = (G ∘ g) x := by simp [G,d]
  refine ⟨G ∘ g, ⟨(e.symm.continuous.comp (v'.cont.comp e.continuous)).comp f.cont,
    (e.symm.surjective.comp (v'.surj.comp e.surjective)).comp f.surj, ?_⟩,
    ApproximableOn.comp ?_ j (e.symm.continuous.comp (v'.cont.comp e.continuous)), ?_, ?_⟩
  · intro x y
    have H x : r x ∈ r '' E ↔ x ∈ E := by change x ∈ r ⁻¹' (r '' E) ↔ _; rw [p.image_comap i]
    rw [← w, ← w, e.symm.injective.eq_iff, v'.fibers, p.fibers, H x, H y]
    grind
  · intro δ g
    obtain ⟨η, x, d⟩ :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
      e.symm.continuous) δ g
    obtain ⟨q, m, t⟩ := t' η x
    refine ⟨(e.trans q).trans e.symm, fun x hx => ?_, fun y => d (t (e y))⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, show q (e x) = e x from m (b x hx), Homeomorph.symm_apply_apply]; rfl
  · intro x h
    change G (g x) = x
    change x ∉ U at h
    rw [show g x = x from k h]
    unfold G; simp_rw [Function.comp_apply, show F (e x) = e x from r' (b x h), Homeomorph.symm_apply_apply]
  intro x v
  rcases R _ (mem_image_of_mem (r '' ·) v) with S|S
  · refine Or.inl (fun y h z b => ?_); rw [← w, ← w]
    exact l (S _ (mem_image_of_mem r h) _ (mem_image_of_mem r b))
  have z y (h : y ∈ x) : (G ∘ g) y = g y := by
    rw [← w, show F (r y) = r y from S (mem_image_of_mem r h)]; exact e.symm_apply_eq.mpr (d y).symm
  rcases H x v with v|v
  · exact Or.inl (fun y b a t => by rw [z y b, z a t]; exact v y b a t)
  exact Or.inr (fun y t => (z y t).trans (v t))

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
  {ι : Type} {f : X → Y} {A : Set X}

omit [CompactSpace Y] in
private lemma extend_conjugate (v : IsEmbedding f) (h : X → X) (c : Continuous h) {U : Set X}
    (o : IsOpen (f '' U)) (k : EqOn h id Uᶜ) :
    ∃ e : Y → Y, Continuous e ∧ (∀ x, e (f x) = f (h x)) ∧ EqOn e id (f '' U)ᶜ := by
  classical
  let e (y : Y) := if w : y ∈ range f then f (h (v.toHomeomorph.symm ⟨y, w⟩)) else y
  have i (x) : e (f x) = f (h x) := by unfold e; simp
  have a : EqOn e id (f '' U)ᶜ := by
    intro x u; by_cases t : x ∈ range f
    · obtain ⟨y, rfl⟩ := t; rw [i, k (show y ∉ U from mt (mem_image_of_mem _) u)]; rfl
    exact dite_eq_right t
  refine ⟨e, ?_, i, a⟩
  apply continuousOn_univ.mp
  rw [show (univ : Set Y) = range f ∪ (f '' U)ᶜ from (eq_univ_of_forall (fun x => by
    by_cases w : x ∈ f '' U; exact Or.inl (image_subset_range _ _ w); exact Or.inr w)).symm]
  refine ContinuousOn.union_of_isClosed ?_ (continuous_id.continuousOn.congr a)
    (v.continuous.isClosedEmbedding v.injective).isClosed_range o.isClosed_compl
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (v.continuous.comp (c.comp v.toHomeomorph.symm.continuous)).congr
  rintro ⟨x, h⟩; dsimp [Set.domRestrict, e]; rw [dite_eq_left h]

omit [CompactSpace Y] in

theorem Collapsible.image (v : IsEmbedding f) (a : IsCompact A) (b : A.Nonempty) {U : Set X}
    (i : A ⊆ U) (c : IsOpen (f '' U)) (p : Collapsible A) : Collapsible (f '' A) := by
  intro C h K u ε e
  have D : AvoidingFamily A ((f ⁻¹' ·) '' C) := by
    constructor
    · rintro _ ⟨g, t, rfl⟩; exact ((h.compact g t).isClosed.preimage v.continuous).isCompact
    · rintro _ ⟨g, t, rfl⟩; exact disjoint_left.mpr (fun x w u => disjoint_left.mp (h.disjoint g t) w
        (mem_image_of_mem _ u))
    intro b k
    have : CompactSpace (range f) := v.toHomeomorph.compactSpace
    obtain ⟨b, u, m⟩ :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
      v.toHomeomorph.symm.continuous) b k
    refine ((h.null b u).image (f ⁻¹' ·)).subset ?_
    rintro x ⟨⟨x, k, rfl⟩, l⟩
    refine ⟨x, ⟨k, fun i => l ?_⟩, rfl⟩
    intro a c b' d
    simpa using m (show dist (v.toHomeomorph a) (v.toHomeomorph b') < b from i _ c _ d)
  let V := interior K ∩ f '' U
  obtain ⟨δ, P, Q⟩ := (a.image v.continuous).exists_thickening_subset_open
    (show IsOpen V from isOpen_interior.inter c) (subset_inter (subset_interior_iff_mem_nhdsSet.mpr u)
      (image_mono i))
  obtain ⟨η, e1, e2⟩ := AvoidingFamily.uniform_near_set (a.image v.continuous) (b.image f) h P
  let S := thickening η (f '' A) ∩ V
  have k : IsOpen S := isOpen_thickening.inter (isOpen_interior.inter c)
  have W : f '' (f ⁻¹' S) = S := image_preimage_eq_of_subset
    (inter_subset_right.trans (inter_subset_right.trans (image_subset_range _ _)))
  obtain ⟨r, t, B⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous v.continuous) ε e
  have o : IsOpen (f '' (f ⁻¹' S)) := W.symm ▸ k
  obtain ⟨q, j, Q', I', g⟩ := p _ D _ ((k.preimage v.continuous).mem_nhdsSet.mpr
    (show A ⊆ f ⁻¹' S from fun x u => (subset_inter (self_subset_thickening e1 _) ((self_subset_thickening P _).trans Q))
      (mem_image_of_mem f u))) r t
  obtain ⟨R, H, m, f'⟩ := extend_conjugate v q j.cont o I'
  rw [W] at f'
  have near (x : Y) (w : x ∉ range f) : x ∉ S := fun k => w (image_subset_range _ _ (W.symm ▸ k))
  have all (x : Y) : R x ∈ range f ↔ x ∈ range f := by
    by_cases t : x ∈ range f
    · obtain ⟨y, rfl⟩ := t; rw [m]; simp
    rw [show R x = x from f' (near x t)]
  have T : S ⊆ K := inter_subset_right.trans (inter_subset_left.trans interior_subset)
  refine ⟨R, ⟨H, ?_, ?_⟩, ?_, f'.mono (compl_subset_compl.mpr T), ?_⟩
  · intro y; by_cases i : y ∈ range f
    · obtain ⟨z, rfl⟩ := i; obtain ⟨x, rfl⟩ := j.surj z; exact ⟨f x, m x⟩
    exact ⟨y, f' (near y i)⟩
  · intro x y
    by_cases a : x ∈ range f
    · by_cases d : y ∈ range f
      · obtain ⟨z, rfl⟩ := a; obtain ⟨u, rfl⟩ := d; rw [m, m, v.injective.eq_iff, j.fibers, v.injective.eq_iff]
        simp_rw [v.injective.mem_set_image]
      have i : R y ∉ range f := mt (all y).1 d
      refine iff_of_false (fun g => i (g ▸ (all x).2 a)) ?_
      rintro (rfl|p); exact d a; exact d (image_subset_range _ _ p.2)
    by_cases d : y ∈ range f
    · have i : R x ∉ range f := mt (all x).1 a
      refine iff_of_false (fun g => i (g.symm ▸ (all y).2 d)) ?_
      rintro (rfl|p); exact a d; exact a (image_subset_range _ _ p.1)
    rw [f' (near _ a), f' (near _ d)]; exact (or_iff_left (fun t => a (image_subset_range _ _ t.1))).symm
  · intro ε h
    obtain ⟨δ, t, j⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous v.continuous) ε h
    obtain ⟨w, k, r⟩ := Q' δ t
    obtain ⟨p, i, v⟩ := AmbientIsotopy.extend (v.continuous.isClosedEmbedding v.injective) o
      (AmbientIsotopy.const w) (fun x u y => k u)
    refine ⟨p.homeo 0, fun x t => v x (W.symm ▸ notMem_subset T t) 0, fun x => ?_⟩
    by_cases an : x ∈ range f
    · obtain ⟨x, rfl⟩ := an; rw [m, i]; exact j (r x)
    rw [v x (W.symm ▸ near x an) 0, f' (near x an)]; simpa
  intro u h
  by_cases d : Disjoint S u; exact Or.inr (f'.mono (fun x h => disjoint_right.mp d h))
  obtain ⟨z, t, v⟩ := Set.not_disjoint_iff.mp d
  have l (x) (u' : x ∈ u) : x ∈ range f :=
    image_subset_range _ _ (Q ((mem_thickening_iff_infDist_lt (b.image f)).mpr
    (e2 u h z v ((mem_thickening_iff_infDist_lt (b.image f)).1 t.1) x u'))).2
  rcases g _ (mem_image_of_mem (f ⁻¹' ·) h) with i|i
  · refine Or.inl (fun x v y w => ?_); obtain ⟨x, rfl⟩ := l x v; obtain ⟨y, rfl⟩ := l y w; rw [m, m]; exact B (i x v y w)
  refine Or.inr (fun x u => ?_); obtain ⟨x, rfl⟩ := l x u; rw [m, i u]; rfl

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Metric Filter
open scoped unitInterval

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace DiskCollapse

local notation "B" => Cell.Ball (E × F)
variable {r : ℝ} (h : 0 < r) (d : r < 1)

private def factor (r t : ℝ) (s : ℝ) := t+(1-t) * ((max 0 (s-r))/(1-r))/(max r s)

private def ambientMap (r : ℝ) (x : E × F) : E × F := (factor r ‖x.2‖ ‖x.1‖ • x.1, x.2)

private def radius (r t s : ℝ) := t*s+(1-t) * (max 0 (s-r)/(1-r))
include h d

private lemma factor_nonneg {s t} (p : 0 ≤ t) (q : t ≤ 1) : 0 ≤ factor r t s := by
  unfold factor; positivity

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma norm_fst_ambientMap {x : E × F} (q : ‖x.2‖ ≤ 1) :
    ‖(ambientMap r x).1‖ = radius r ‖x.2‖ ‖x.1‖ := by
  change ‖factor r _ _ • x.1‖ = _
  rw [norm_smul_of_nonneg (factor_nonneg h d (norm_nonneg _) q)]
  by_cases p : ‖x.1‖ ≤ r
  · simp [radius, factor, max_eq_left (sub_nonpos.mpr p)]
  unfold radius factor; rw [max_eq_right (le_of_not_ge p), add_mul, div_mul_cancel₀ _ (h.trans (lt_of_not_ge p)).ne']

omit h in
private theorem monotone_radius (_h : 0 < r) {t} (p : 0 ≤ t) (q : t ≤ 1) : Monotone (radius r t) :=
  fun x y hx => by unfold radius; gcongr

omit h in
private theorem strictMono_radius (_h : 0 < r) (t) (p : 0 < t) (q : t ≤ 1) :
    StrictMono (radius r t) := by
  intro x y k
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left k p)
  gcongr

omit h in
private theorem radius_inj (_h : 0 < r) {x y : ℝ} (p : r ≤ x) (q : r ≤ y)
    (u : radius r 0 x = radius r 0 y) :
    x = y := by
  simp [radius, max_eq_right (sub_nonneg.mpr p), max_eq_right (sub_nonneg.mpr q),
    div_left_inj' (sub_pos.mpr d).ne'] at u; exact u

omit h in
private lemma radius_one (_h : 0 < r) {t} : radius r t 1 = 1 := by
  rw [radius, max_eq_right (sub_nonneg.mpr d.le), div_self (sub_pos.mpr d).ne']; ring

omit d in
private lemma radius_zero (_d : r < 1) {t} : radius r t 0 = 0 := by simp [radius, h.le]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma mapsTo_ball (x : B) : ambientMap r x.val ∈ Metric.closedBall 0 1 := by
  have g := Cell.ball_bound x; rw [Prod.norm_def, max_le_iff] at g
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨ (norm_fst_ambientMap h d g.2) ▸ ((monotone_radius d h (norm_nonneg _) g.2) g.1 |>.trans
        (le_of_eq (radius_one d h))), g.2⟩

private def collapse (x : B) : B := ⟨ambientMap r x.val, DiskCollapse.mapsTo_ball h d x⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma continuous_collapse : Continuous (collapse (E := E) (F := F) h d) := by
  refine (Continuous.comp (show Continuous (ambientMap r : E×F→ E×F) from ?_)
      continuous_subtype_val).subtype_mk _
  unfold ambientMap factor; fun_prop (disch:= first | exact sub_ne_zero.mpr d.ne' | intros; exact (h.trans_le (le_max_left ..)).ne')

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma norm_fst_collapse (x : B) : ‖(collapse h d x).val.1‖ = radius r ‖x.val.2‖ ‖x.val.1‖ :=
  norm_fst_ambientMap h d
  ((le_max_right ..).trans (Cell.ball_bound x))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma lift_radius (x : B) (s : ℝ) (m : 0 < s) (u : s ≤ 1) (p : radius r ‖x.val.2‖ s =
      ‖x.val.1‖)
    (o : x.val.1 ≠ 0) : ∃ y : B, collapse h d y = x ∧ y.val.1 = (s/‖x.val.1‖)•x.val.1 ∧
      ‖y.val.1‖ = s ∧ y.val.2 = x.val.2 := by
  have a := norm_pos_iff.mpr o
  let b := s/‖x.val.1‖
  have v : 0 < b := by unfold b; positivity
  have t : ‖b • x.val.1‖ = s := by rw [norm_smul_of_nonneg v.le]; exact div_mul_cancel₀ _ a.ne'
  let y : B := ⟨(b•x.val.1, x.val.2), mem_closedBall_zero_iff.mpr (max_le (t.le.trans u)
    ((le_max_right ..).trans (Cell.ball_bound x)))⟩
  have c : ‖y.val.1‖ = s := t
  let f := factor r ‖x.val.2‖ s
  have g : (collapse h d y).val.1 = (f*b) • x.val.1 := by
    change factor r _ _ • _ = _; rw [c]
    exact smul_smul ..
  refine ⟨y, Subtype.ext (Prod.ext ?_ rfl), rfl, t, rfl⟩
  have H : (f*b) * ‖x.val.1‖ = 1* ‖x.val.1‖ := by rw [one_mul, ← norm_smul_of_nonneg
      (mul_nonneg (factor_nonneg h d (norm_nonneg _) ((le_max_right ..).trans (Cell.ball_bound x))) v.le), ← g, norm_fst_collapse, c]; exact p
  rw [g, mul_right_cancel₀ a.ne' H, one_smul]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem surj : Surjective (collapse (E := E) (F := F) h d) := by
  intro x
  rcases eq_or_ne x.val.1 0 with e|e
  · refine ⟨x, Subtype.ext (Prod.ext ?_ rfl)⟩; change factor _ _ _ • x.val.1 = _; rw [e, smul_zero]
  obtain ⟨t, a, b⟩ := intermediate_value_Icc zero_le_one (show ContinuousOn (radius r ‖x.val.2‖) _ from (show Continuous _ from by unfold radius; fun_prop).continuousOn) (show ‖x.val.1‖ ∈ _ from
    ⟨ (radius_zero h d).le.trans (norm_nonneg _), (le_max_left ‖x.val.1‖ _).trans ((Cell.ball_bound x).trans (radius_one d h).ge)⟩)
  refine (lift_radius h d x t ?_ a.2 b e).imp fun _ t => t.1
  exact lt_of_le_of_ne a.1 (by intro l; rw [← l, radius_zero h d] at b; exact (norm_pos_iff.mpr e).ne b)

private def centralDisk (r : ℝ) : Set B := {x | ‖x.val.1‖≤r ∧ x.val.2=0}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem mem_centralDisk_iff (x : B) : x ∈ centralDisk r ↔ collapse h d x = Cell.center := by
  constructor
  · rintro ⟨k, v⟩; refine Subtype.ext (Prod.ext (norm_eq_zero.mp ?_) v)
    rw [norm_fst_collapse, v]; simp [radius, max_eq_left (sub_nonpos.mpr k)]
  intro b
  have v : x.val.2 = 0 := congrArg (fun y : B => y.val.2) b
  refine ⟨?_, v⟩
  have c := norm_fst_collapse h d x; rw [b, v] at c; by_contra! k
  simp [radius, Cell.center, max_eq_right (sub_nonneg.mpr k.le), div_eq_zero_iff,
      (sub_pos.mpr d).ne', eq_comm (a := (0 : ℝ)), (sub_pos.mpr k).ne'] at c

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem collapses : Collapses (centralDisk (E := E) (F := F) r) (collapse h d) := by
  refine ⟨continuous_collapse h d, surj h d, fun x y => ?_⟩; constructor
  · intro t
    have s : x.val.2 = y.val.2 :=
      (show (collapse h d x).val.2 = (collapse h d y).val.2 from congrArg (fun y : B => y.val.2) t)
    have a := (le_max_right ‖x.val.1‖ _).trans (Cell.ball_bound x)
    by_cases g : x ∈ centralDisk r
    · exact Or.inr ⟨g, (mem_centralDisk_iff h d y).2 (t.symm.trans
            ((mem_centralDisk_iff h d x).1 g))⟩

    have V : radius r ‖x.val.2‖ ‖x.val.1‖ = radius r ‖x.val.2‖ ‖y.val.1‖ := by rw [←norm_fst_collapse h d, s,t, norm_fst_collapse h d]
    have v : ‖x.val.1‖ = ‖y.val.1‖ := by
      by_cases x0 : x.val.2 = 0
      · have g1 : y ∉ centralDisk r :=
          fun k => g ((mem_centralDisk_iff h d x).2 (t.trans ((mem_centralDisk_iff h d y).1 k)))
        rw [x0, norm_zero] at V; apply DiskCollapse.radius_inj d h _ _ V
        · exact le_of_not_ge (fun t => g ⟨t, x0⟩)
        exact le_of_not_ge (fun t => g1 ⟨t, s.symm.trans x0⟩)
      exact (strictMono_radius d h _ (norm_pos_iff.mpr x0) a).injective V
    refine Or.inl (Subtype.ext (Prod.ext ?_ s))
    have H : factor r ‖x.val.2‖ ‖x.val.1‖ ≠ 0 := by
      by_cases u : x.val.2 = 0
      · have b : r < ‖x.val.1‖ := lt_of_not_ge fun v => g ⟨v, u⟩
        rw [factor, u, norm_zero, max_eq_right b.le, max_eq_right (sub_nonneg.mpr b.le)]
        simp only [zero_add, sub_zero, one_mul]; exact (div_pos (div_pos (sub_pos.mpr b) (sub_pos.mpr d)) (h.trans b)).ne'
      have q := norm_pos_iff.mpr u; unfold factor; positivity
    apply smul_right_injective E H
    convert! congrArg (fun y : B => y.val.1) t using 1
    change _ = factor r _ _ • _; rw [s, v]
  rintro (rfl|u); rfl; rw [(mem_centralDisk_iff h d _).1 u.1,(mem_centralDisk_iff h d _).1 u.2]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem norm_le (x : B) : ‖(collapse h d x).val‖ ≤ ‖x.val‖ := by
  simp_rw [Prod.norm_def]; refine max_le_max ?_ le_rfl
  rw [norm_fst_collapse]
  have v : ‖x.val.2‖ ≤ 1 := (le_max_right ..).trans (Cell.ball_bound x)
  have u : ‖x.val.1‖ ≤ 1 := (le_max_left ..).trans (Cell.ball_bound x)
  unfold radius
  calc
    _ ≤ ‖x.val.2‖*‖x.val.1‖ + (1-‖x.val.2‖)*‖x.val.1‖ := by
      gcongr; apply (div_le_iff₀ (sub_pos.mpr d)).mpr; refine max_le ?_ ?_
      · positivity
      nlinarith
    _ = _ := by ring

omit h d

structure Profile (A : Set B) (r : ℝ) : Prop where
  compact : IsCompact A
  avoids_boundary : A ⊆ Cell.ballBoundaryᶜ
  contains_disk (x : B) : ‖x.val.1‖ ≤ r → x.val.2 = 0 → x ∈ A
  radius_bound (x : B) : x ∈ A → x.val.2 ≠ 0 → r ≤ ‖x.val.1‖
  radial_mem (x y : B) (b t : I) : x ∈ A → r ≤ ‖y.val.1‖ → y.val.1 = t.val • x.val.1 →
    y.val.2 = b.val • x.val.2 → y ∈ A

namespace Profile
variable {A : Set (Cell.Ball (E × F))} (p : Profile A r)
include h d

private theorem smul_radius_le (x : ℝ) (m : r ≤ x) {k b : ℝ} (_u : 0 ≤ k) (w : k ≤ 1) (_t : 0 ≤ b) :
    k * radius r b x ≤ radius r (k*b) x := by
  unfold radius; rw [max_eq_right (sub_nonneg.mpr m)]
  let a := (x-r)/(1-r); have i : 0≤a := by unfold a; positivity
  change k*(b*x+(1-b)*a) ≤ _
  change _ ≤ _ + (1-k*b)*a; nlinarith

include p
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma compactStarSet_image : CompactStarSet (collapse h d '' A) := by
  have H : (Cell.center : B) ∈ centralDisk r := ⟨by simpa [Cell.center] using h.le, rfl⟩
  have D : Cell.center ∈ collapse h d '' A :=
    ⟨Cell.center, p.contains_disk _ H.1 H.2, (mem_centralDisk_iff h d _).1 H⟩
  refine ⟨p.compact.image (continuous_collapse h d), D, ?_⟩
  intro x y t a e; obtain ⟨u, m, rfl⟩ := a
  rcases eq_or_ne (collapse h d u) Cell.center with v|v
  · rw [v] at e; rw [← (show Cell.center = y from Subtype.ext (by simpa [Cell.center] using e))]; exact D
  rcases eq_or_ne t.val 0 with v0|v0
  · rw [v0, zero_smul] at e; exact (show Cell.center = y from Subtype.ext e) ▸ D
  have F := congrArg Prod.fst e; have G := congrArg Prod.snd e
  change t.val • u.val.2 = y.val.2 at G
  have L : ‖y.val.2‖ = t.val*‖u.val.2‖ :=
    (congrArg Norm.norm G.symm).trans (norm_smul_of_nonneg t.prop.1 _)
  have R : ‖y.val.1‖ = t.val*radius r ‖u.val.2‖ ‖u.val.1‖ := by
    rw [← show t.val • (collapse h d u).val.1 = y.val.1 from F, norm_smul_of_nonneg t.prop.1,
        norm_fst_collapse]
  have o := (le_max_right ‖u.val.1‖ _).trans (Cell.ball_bound u)
  have Y : r ≤ ‖u.val.1‖ := by
    by_contra a
    apply v; apply (mem_centralDisk_iff h d u).1
    refine ⟨le_of_not_ge a, Classical.byContradiction (fun w => a (p.radius_bound u m w))⟩
  have k : 0 < t.val := lt_of_le_of_ne t.prop.1 (Ne.symm v0)
  have l : ‖y.val.1‖ ∈ Icc (radius r ‖y.val.2‖ r) (radius r ‖y.val.2‖ ‖u.val.1‖) := by
    rw [R, L]; refine ⟨?_, smul_radius_le h d _ Y t.prop.1 t.prop.2 (norm_nonneg _)⟩
    have H := mul_le_mul_of_nonneg_left ((monotone_radius d h (norm_nonneg _) o) Y) t.prop.1
    refine le_trans (le_of_eq ?_) H; unfold radius; simp; ring
  by_cases g : y.val.1 = 0
  · exfalso
    by_cases b : y.val.2 = 0
    · have d0 : y = Cell.center := Subtype.ext (Prod.ext g b)
      rw [d0] at e; exact v (Subtype.ext ((smul_eq_zero.mp e).resolve_left v0))
    have a := norm_pos_iff.mpr b; have c := l.1; rw [g, norm_zero, radius] at c
    simp only [sub_self, le_refl, max_eq_left, zero_div, mul_zero, add_zero] at c
    exact not_le_of_gt (mul_pos a h) c
  obtain ⟨s, w, e⟩ := intermediate_value_Icc Y
    (show ContinuousOn (radius r ‖y.val.2‖) _ from (show Continuous _ from by unfold radius; fun_prop).continuousOn) l
  obtain ⟨x, W, b, E, Z⟩ :=
    lift_radius h d y s (h.trans_le w.1) ((w.2).trans ((le_max_left ..).trans (Cell.ball_bound u)))
      e g
  refine ⟨x, p.radial_mem u _ t ⟨s/‖u.val.1‖, div_nonneg (h.trans_le w.1).le (norm_nonneg _),
    (div_le_one (h.trans_le Y)).mpr w.2⟩ m (le_trans w.1 E.ge) ?_ (Z.trans G.symm), W⟩
  have i := h.trans_le Y
  let f := factor r ‖u.val.2‖ ‖u.val.1‖
  have v : x.val.1 = (s/‖y.val.1‖* (t.val*f)) • u.val.1 := by
    rw [b]; simp only [← smul_smul]; exact congrArg _ (Eq.symm (show t.val• (f • u.val.1) = _ from F))
  rw [v]; apply congrArg (fun (s : ℝ) => s • u.val.1)
  change _ = s/‖u.val.1‖
  apply mul_right_cancel₀ i.ne'
  rw [← norm_smul_of_nonneg (by have b : 0 ≤ f := factor_nonneg h d (norm_nonneg _) o; exact mul_nonneg (div_nonneg (h.trans_le w.1).le (norm_nonneg _)) (mul_nonneg k.le b)), ← v, E,
    div_mul_cancel₀ _ i.ne']

theorem collapsible : Collapsible A := by
  have e : centralDisk r ⊆ A := fun x h => p.contains_disk _ h.1 h.2
  have F : CompactStarSet (centralDisk r : Set B) :=
    ⟨((isClosed_le ((continuous_fst.comp continuous_subtype_val).norm)
    continuous_const).inter (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)).isCompact,
    ⟨by simpa [Cell.center] using h.le, rfl⟩,fun x y t v a=> ?_⟩
  · apply Collapsible.of_collapse e (collapses h d) (F.collapsible (e.trans p.avoids_boundary))
      ((p.compactStarSet_image h d).collapsible ?_)
    rintro _ ⟨x, a, rfl⟩; exact (Cell.not_mem_ballBoundary_iff _).2 ((norm_le h d x).trans_lt ((Cell.not_mem_ballBoundary_iff _).1 (p.avoids_boundary a)))
  change ‖y.val.1‖ ≤ r ∧ y.val.2 = 0
  rw [← (show t.val • x.val.1 = y.val.1 from congrArg Prod.fst a), ← show t.val • x.val.2 =
      y.val.2 from congrArg Prod.snd a]
  refine ⟨?_, ?_⟩
  · rw [norm_smul_of_nonneg t.prop.1]; simpa using (mul_le_mul t.prop.2 v.1 (norm_nonneg _) zero_le_one)
  rw [v.2, smul_zero]

end Profile

end DiskCollapse
end

end OAI.Topology.Shrinking
