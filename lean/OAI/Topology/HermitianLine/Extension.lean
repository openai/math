import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension
import OAI.Topology.HermitianLine.LocalFrames

/-!
Extension of partial sections over neighborhoods and lifting of circle-valued homotopies.
-/

/-! Closed patching and extension. -/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

universe u
variable {X : Type u} {Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Line
variable {s t : Set X} {L M : Line X} {f g : X → Circle} {x : X}

theorem extend_cont [NormalSpace X] [TietzeExtension.{u} Y]
    {a : X → Y} (hs : IsClosed s) (ha : ContinuousOn a s) :
    ∃ b, Continuous b ∧ Set.EqOn b a s := by
  obtain ⟨b, h⟩ := ContinuousMap.exists_restrict_eq hs
    ⟨_, continuousOn_iff_continuous_domRestrict.mp ha⟩
  exact ⟨b, b.continuous, fun x hx => DFunLike.congr_fun h ⟨x, hx⟩⟩

theorem circle_ext [NormalSpace X] (hs : IsClosed s) (h : ContinuousOn f s) :
    ∃ t g, IsClosed t ∧ s ⊆ interior t ∧ ContinuousOn g t ∧ Set.EqOn g f s := by
  classical
  let : TietzeExtension.{u} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨b, hb, he⟩ := extend_cont hs
    (show ContinuousOn (fun x => (f x : ℂ)) s from continuous_subtype_val.comp_continuousOn h)
  let t := {x | (1 : ℝ)/2 ≤ ‖b x‖}
  have mem : s ⊆ interior t := fun x hx => mem_interior_iff_mem_nhds.mpr <|
    mem_of_superset
      ((isOpen_lt continuous_const hb.norm).mem_nhds
        (show (1 : ℝ)/2 < ‖b x‖ by rw [he hx,Circle.norm_coe]; norm_num))
      (fun y h => (show 1/2 < ‖b y‖ from h).le)
  have pos (x) (hx : x ∈ t) : 0 < ‖b x‖ :=
    lt_of_lt_of_le (by norm_num) hx

  let q := fun x => ‖b x‖⁻¹ • b x
  have cq : ContinuousOn q t :=
    (hb.norm.continuousOn.inv₀ (fun x hx => (pos x hx).ne')).smul hb.continuousOn
  have norm (x) (hx : x ∈ t) : q x ∈ Submonoid.unitSphere ℂ := by
    change q x ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right]
    simp [q, (pos x hx).ne']
  let g (x) : Circle := if hx : x ∈ t then ⟨q x, norm x hx⟩ else 1
  refine ⟨t, g, isClosed_le continuous_const hb.norm, mem, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    apply IsInducing.continuous_iff IsInducing.subtypeVal |>.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp cq).congr
      (fun x => by set_option backward.isDefEq.respectTransparency false in simp [g])
  · intro x hx
    apply Subtype.ext
    simp [g, interior_subset (mem hx), q, he hx]

structure PartialSection (L : Line X) where
  domain : Set X
  sectionFun : X → Circle
  isSection : L.SectionOn sectionFun domain

namespace PartialSection

instance : Preorder (PartialSection L) where
  le a b := a.domain ⊆ b.domain ∧ Set.EqOn a.sectionFun b.sectionFun a.domain
  le_refl _ := ⟨subset_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans (k.2.mono h.1)⟩

/-- Combine two partial sections over closed sets. -/
theorem glue {a b : PartialSection L} (ha : IsClosed a.domain) (hb : IsClosed b.domain)
    (he : Set.EqOn a.sectionFun b.sectionFun (a.domain ∩ b.domain)) :
    ∃ c, a ≤ c ∧ b ≤ c ∧ c.domain = a.domain ∪ b.domain := by
  classical
  let g x := if x ∈ a.domain then a.sectionFun x else b.sectionFun x
  have ha' : Set.EqOn g a.sectionFun a.domain := fun _ h => ite_eq_left h
  have hb' : Set.EqOn g b.sectionFun b.domain := fun _ h =>
    if k : _ then (ite_eq_left k).trans (he ⟨k, h⟩) else ite_eq_right k
  exact ⟨⟨_, g, (a.isSection.congr ha').union (b.isSection.congr hb') ha hb⟩,
    ⟨subset_union_left, ha'.symm⟩, ⟨subset_union_right, hb'.symm⟩, rfl⟩

/-- Countable extension principle. -/
theorem fill_lindelof {k : Set X} (hk : IsLindelof k)
    {ι : Type*} (p : ι → PartialSection L) (i₀ : ι) (hs : (p i₀).domain ⊆ k)
    (grow : ∀ x ∈ k, ∃ u ∈ 𝓝 x, ∀ i, ∃ j, p i ≤ p j ∧
      u ∩ k ⊆ interior (p j).domain) :
    ∃ q, p i₀ ≤ q ∧ IsOpen q.domain ∧ k ⊆ q.domain := by
  classical
  rcases k.eq_empty_or_nonempty with he|hn
  · rw [he] at hs ⊢
    exact ⟨_, le_refl _, by rw [subset_empty_iff.mp hs]; exact isOpen_empty, empty_subset _⟩
  choose u hu g using grow
  obtain ⟨t, ht, hc⟩ := hk.elim_nhds_subcover' u hu
  have nt : t.Nonempty := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (hc hx)
    exact ⟨_, hi⟩
  obtain ⟨v, rfl⟩ := ht.exists_eq_range nt
  let U n := u (v n) (v n).property
  have gr (n : ℕ) (i : ι) :
      ∃ j, p i ≤ p j ∧ U n ∩ k ⊆ interior (p j).domain := g _ _ _
  choose step hs' hg using gr

  let seq := Nat.rec (motive := fun _ => ι) i₀ step
  let b := p ∘ seq
  have hm : Monotone b := monotone_nat_of_le_succ (fun n => hs' n _)
  let B := ⋃ n, interior (b n).domain
  have cover : k ⊆ B := by
    intro x hx
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion.mpr ⟨n+1, hg n (seq n) ⟨h, hx⟩⟩
  let d x := if h : ∃ n, x ∈ (b n).domain then (b h.choose).sectionFun x else 1
  have hd (n) : Set.EqOn d (b n).sectionFun (b n).domain := by
    intro x hx
    have h : ∃ m, x ∈ (b m).domain := ⟨_, hx⟩
    rw [show d x = _ from dite_eq_left h]
    exact ((hm (le_max_left h.choose n)).2 h.choose_spec).trans
      ((hm (le_max_right _ n)).2 hx).symm
  have good : L.SectionOn d B := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (((b n).isSection.congr (hd n)).at_of_mem
      (mem_interior_iff_mem_nhds.mp hn)).within B
  exact ⟨⟨B, d, good⟩, ⟨hs.trans cover, (hd 0).symm⟩,
    isOpen_iUnion fun _ => isOpen_interior, cover⟩

end PartialSection

/-- A section on a closed set extends continuously over some neighborhood. -/
theorem LocallyTrivial.extend_nhds [T4Space X] [LindelofSpace X]
    (hL : L.LocallyTrivial) (hs : IsClosed s) (h : L.SectionOn f s) :
    ∃ u g, IsOpen u ∧ s ⊆ u ∧ L.SectionOn g u ∧ Set.EqOn g f s := by
  let ι := {p : PartialSection L // IsClosed p.domain ∧ s ⊆ p.domain}
  let i₀ : ι := ⟨⟨s, f, h⟩, hs, subset_rfl⟩
  suffices ∃ q, i₀.val ≤ q ∧ IsOpen q.domain ∧ s ⊆ q.domain by
    obtain ⟨q, le, o, t⟩ := this
    exact ⟨_, q.sectionFun, o, t, q.isSection, le.2.symm⟩
  apply PartialSection.fill_lindelof hs.isLindelof Subtype.val i₀ (by exact subset_rfl)
  intro x _
  obtain ⟨g, t, tx, hg⟩ := hL x trivial
  rw [nhdsWithin_univ] at tx
  obtain ⟨v, vx, vc, vt⟩ := exists_mem_nhds_isClosed_subset tx
  refine ⟨interior v, interior_mem_nhds.mpr vx, ?_⟩
  rintro ⟨p, pc, ps⟩
  have ct : ContinuousOn (p.sectionFun / g) (p.domain ∩ v) :=
    (p.isSection.mono inter_subset_left).continuous (hg.mono (inter_subset_right.trans vt))
  obtain ⟨w, b, wc, cov, cb, he⟩ := circle_ext (pc.inter vc) ct

  let q : PartialSection L := ⟨w ∩ v, b * g, by
    simpa only [one_mul] using (on_one.mpr (cb.mono inter_subset_left)).mul
      (hg.mono (inter_subset_right.trans vt))⟩
  have qc : IsClosed q.domain := wc.inter vc
  have agree : Set.EqOn p.sectionFun q.sectionFun (p.domain ∩ q.domain) :=
    fun y hy => (div_mul_cancel (p.sectionFun y) (g y)).symm.trans
      (congrArg (· * g y) (he ⟨hy.1, hy.2.2⟩).symm)
  obtain ⟨c, hc, _, eq⟩ := PartialSection.glue pc qc agree
  refine ⟨⟨c, eq.symm ▸ pc.union qc, ps.trans hc.1⟩, hc, ?_⟩
  change _ ⊆ interior c.domain
  rw [eq]
  intro y hy
  apply interior_mono subset_union_right
  change y ∈ interior (w ∩ v)
  rw [interior_inter]
  exact ⟨cov ⟨ps hy.2, interior_subset hy.1⟩, hy.1⟩

open scoped unitInterval

theorem on_singleton (L : Line X) (x) (f) : L.SectionOn f {x} := by
  rintro y (rfl : y = x)
  exact within_iff.mpr continuousWithinAt_singleton

/-- There is a section over a whole (small) tube around a vertical segment. -/
theorem LocallyTrivial.tube [T4Space X] [T4Space (I × X)] [LindelofSpace (I × X)]
    {L : Line (I × X)} (hL : L.LocallyTrivial) (x : X) :
    ∃ s f, s ∈ 𝓝 x ∧ L.SectionOn f (Prod.snd ⁻¹' s) := by
  let F (t : I) := (t, x)
  have cf : Continuous F := continuous_id.prodMk continuous_const
  choose g s hs hg using fun (t : I) => hL (F t) trivial
  have o (t) : IsOpen (F ⁻¹' interior (s t)) := isOpen_interior.preimage cf
  obtain ⟨t, t0, mono, ⟨m, tm⟩, sub⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one o
    (fun i _ => mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr
      (by simpa only [nhdsWithin_univ] using hs i)⟩)
  have sec (n) : ∃ f, L.SectionOn f (Iic (t n) ×ˢ {x}) := by
    induction n with
    | zero =>
      rw [show t 0 = (⊥ : I) from Subtype.ext t0, Iic_bot, singleton_prod_singleton]
      exact ⟨1, on_singleton _ _ _⟩
    | succ n ih =>

      obtain ⟨f, hf⟩ := ih
      obtain ⟨i, hi⟩ := sub n
      let p : PartialSection L := ⟨_, f, hf⟩
      let c := f (t n, x) / g i (t n, x)
      let q : PartialSection L := ⟨Icc (t n) (t (n+1)) ×ˢ {x}, (fun _ => c) * g i, by
        rw [← one_mul L]
        apply SectionOn.mul (on_one.mpr continuousOn_const)
        apply (hg i).mono
        rintro ⟨z, y⟩ ⟨h, rfl : y = x⟩
        exact interior_subset (hi h)⟩
      have he : Set.EqOn p.sectionFun q.sectionFun (p.domain ∩ q.domain) := by
        rintro ⟨z, y⟩ ⟨⟨h, rfl : y = x⟩, h'⟩
        have hz : z = t n := le_antisymm h h'.1.1
        subst z
        exact (div_mul_cancel ..).symm
      obtain ⟨d, _, _, eq⟩ := PartialSection.glue
        (isClosed_Iic.prod isClosed_singleton) (isClosed_Icc.prod isClosed_singleton) he
      refine ⟨_, d.isSection.mono ?_⟩
      rw [eq]
      intro z hz
      rcases le_total z.1 (t n) with h|h
      · exact .inl ⟨h, hz.2⟩
      · exact .inr ⟨⟨h, hz.1⟩, hz.2⟩
  obtain ⟨f, hf⟩ := sec m
  rw [show t m = (⊤ : I) from Subtype.ext (tm m le_rfl), Iic_top] at hf
  obtain ⟨w, b, wo, ws, hb, _⟩ := hL.extend_nhds (isClosed_univ.prod isClosed_singleton) hf
  obtain ⟨_, v, _, vo, u, vx, cov⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton wo ws
  exact ⟨v, b, vo.mem_nhds (vx rfl), hb.mono (fun _ h => cov ⟨u trivial, h⟩)⟩

theorem log_time {w : Set (I × X)}
    (hw : ∀ t : I, MapsTo (fun z => (t * z.1, z.2)) w w)
    {f : I × X → Circle} (hf : ContinuousOn f w)
    (hz : ∀ x, (0, x) ∈ w → f (0, x) = 1) :
    ∃ a : I × X → ℝ, ContinuousOn a w ∧ Set.EqOn (Circle.exp ∘ a) f w := by
  classical
  let p (t : I × w) := (t.1 * t.2.val.1, t.2.val.2)
  have pm (t : I × w) : p t ∈ w := hw _ t.2.property
  let H : C(I × w, Circle) :=
    ⟨f ∘ p, hf.comp_continuous (by unfold p; fun_prop) pm⟩
  have start : ∀ x, H (0, x) = Circle.exp ((0 : C(w, ℝ)) x) := by
    intro x
    change f (0 * _, _) = Circle.exp 0
    have := pm (0, x)
    simp only [p, zero_mul, Circle.exp_zero] at *
    exact hz _ this
  let b := Circle.isCoveringMap_exp.liftHomotopy H 0 start
  let a (z : I × X) := if h : z ∈ w then b (1, ⟨z, h⟩) else 0
  refine ⟨a, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (b.continuous.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)).congr
      (by intro x; simp [a, x.property])

  · intro x hx
    simp only [comp_apply, a, dite_eq_left hx]
    have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 start) (1, ⟨x, hx⟩)
    change Circle.exp (b _) = f (1 * _, _) at h
    rw [one_mul] at h
    exact h

/-- Extend a section from bottom plus a closed collar (or any vertically star-like closed set
containing bottom). -/
theorem LocallyTrivial.homotopy [T4Space X] [T4Space (I × X)] [LindelofSpace (I × X)]
    {L : Line (I × X)} {w : Set (I × X)} {f : I × X → Circle}
    (hL : L.LocallyTrivial) (hw : IsClosed w) (bot : ∀ x, (0, x) ∈ w)
    (star : ∀ t : I, MapsTo (fun z => (t * z.1, z.2)) w w) (hf : L.SectionOn f w) :
    ∃ g, L.IsSection g ∧ Set.EqOn g f w := by
  let D (w' : Set (I × X)) :=
    IsClosed w' ∧ (∀ x, (0, x) ∈ w') ∧ ∀ t : I, MapsTo (fun z => (t * z.1, z.2)) w' w'
  let i₀ : {p : PartialSection L // D p.domain} := ⟨⟨w, f, hf⟩, hw, bot, star⟩
  suffices ∃ q, i₀.val ≤ q ∧ IsOpen q.domain ∧ univ ⊆ q.domain by
    obtain ⟨q, h, _, s⟩ := this
    exact ⟨q.sectionFun, on_univ.mp (q.isSection.mono s), h.2.symm⟩
  apply PartialSection.fill_lindelof isLindelof_univ Subtype.val i₀ (subset_univ _)
  rintro ⟨t, x⟩ -
  obtain ⟨u, g, xu, hg⟩ := hL.tube x
  obtain ⟨v, xv, cv, vu⟩ := exists_mem_nhds_isClosed_subset xu
  let V := (Prod.snd : I × X → X) ⁻¹' v
  have Vc : IsClosed V := cv.preimage continuous_snd

  refine ⟨interior V, interior_mem_nhds.mpr (continuous_snd.continuousAt xv), ?_⟩
  rintro ⟨p, pc, pb, ps⟩
  have good : L.SectionOn g V := hg.mono (preimage_mono vu)
  let r := p.sectionFun / g
  have hr : ContinuousOn r (p.domain ∩ V) :=
    (p.isSection.mono inter_subset_left).continuous (good.mono inter_subset_right)
  let c := r ∘ fun z : I × X => (0, z.2)
  have hc : ContinuousOn c V :=
    hr.comp (by fun_prop) (fun z hz => ⟨pb _, hz⟩)
  obtain ⟨a, ha, e⟩ := log_time (w := p.domain ∩ V)
    (fun t z hz => ⟨ps t hz.1, hz.2⟩)
    (hr.div' (hc.mono inter_subset_right))
    (by intro y _; exact div_self' _)
  obtain ⟨b, hb, eb⟩ := extend_cont (pc.inter Vc) ha
  let d := (Circle.exp ∘ b) * c
  have hd : ContinuousOn d V :=
    (Circle.exp.continuous.comp hb).continuousOn.mul hc
  let q : PartialSection L := ⟨V, d * g,
    by simpa only [one_mul] using (on_one.mpr hd).mul good⟩
  have eq : Set.EqOn p.sectionFun q.sectionFun (p.domain ∩ V) := by
    intro y hy
    change p.sectionFun y = (Circle.exp ∘ b) y * c y * _
    rw [comp_apply, eb hy, show Circle.exp (a y) = _ from e hy]
    simp [r]

  obtain ⟨j, hp, hq, ej⟩ := PartialSection.glue pc (show IsClosed q.domain from Vc) eq
  refine ⟨⟨j, ?_⟩, hp, inter_subset_left.trans (interior_mono hq.1)⟩
  rw [ej]
  exact ⟨pc.union Vc, fun y => Or.inl (pb y),
    fun t z h => h.imp (fun h => ps t h) (fun h => h)⟩

/-- Any two raw lines glue (the line over the union is determined). -/
theorem EqOn.glue (e : L.EqOn M (s ∩ t)) :
    ∃ N : Line X, N.EqOn L s ∧ N.EqOn M t := by
  classical
  suffices ∀ x, ∃ f, (x ∈ s → L.SectionWithinAt f s x) ∧ (x ∈ t → M.SectionWithinAt f t x) by
    choose f hf hf' using this
    exact ⟨model f, fun x hx => hf x hx, fun x hx => hf' x hx⟩
  intro x
  by_cases xs : x ∈ s
  swap
  · exact ⟨_, fun h => (xs h).elim, fun _ => M.within_repr _ _⟩
  let f := L.repr x
  let c := f x / M.repr x x
  let g := (fun _ => c) * M.repr x
  have gm : M.SectionAt g x := by
    simpa only [one_mul] using (at_one.mpr (continuousAt_const (y := c))).mul (M.at_repr x)
  let a := s.piecewise f g
  have al : L.SectionWithinAt a s x := (L.within_repr s x).congr' xs <|
    mem_of_superset self_mem_nhdsWithin (fun _ h => ite_eq_left h)
  refine ⟨a, fun _ => al, fun xt => ?_⟩
  have mm := (al.mono inter_subset_left).matched e ⟨xs, xt⟩
  have mn : M.SectionWithinAt a sᶜ x :=
    (gm.within sᶜ).congr (mem_of_superset self_mem_nhdsWithin (fun _ h => ite_eq_right h))
      (by simp [a, xs, g, c])
  exact (mm.union mn).mono (fun _ h => if h' : _ then Or.inl ⟨h', h⟩ else Or.inr h')

theorem LocallyTrivialOn.local_closed [RegularSpace X]
    (h : L.LocallyTrivialOn s) (hs : IsClosed s) (x : X) :
    ∃ t f, t ∈ 𝓝[s] x ∧ IsClosed t ∧ L.SectionOn f t := by
  by_cases hx : x ∈ s
  · obtain ⟨f, u, ux, hf⟩ := h x hx
    obtain ⟨v, xv, vu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ux
    obtain ⟨w, xw, wc, wv⟩ := exists_mem_nhds_isClosed_subset xv
    refine ⟨s ∩ w, f, inter_mem_nhdsWithin s xw, hs.inter wc, hf.mono ?_⟩
    exact fun _ h => vu ⟨wv h.2, h.1⟩
  · exact ⟨∅, 1,
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨sᶜ, hs.isOpen_compl.mem_nhds hx, by simp⟩,
      isClosed_empty, fun _ h => h.elim⟩

/-- Local triviality glues along closed sets. -/
theorem LocallyTrivialOn.union [T4Space X]
    (h : L.LocallyTrivialOn s) (h' : L.LocallyTrivialOn t)
    (hs : IsClosed s) (ht : IsClosed t) : L.LocallyTrivialOn (s ∪ t) := by
  intro x hx
  by_cases xs : x ∈ s
  swap
  · obtain ⟨g, v, vx, hg⟩ := h' x (hx.resolve_left xs)
    refine ⟨g, v, ?_, hg⟩
    rw [nhdsWithin_union]
    exact mem_sup.mpr ⟨mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨sᶜ,hs.isOpen_compl.mem_nhds xs, by simp⟩,vx⟩

  by_cases xt : x ∈ t
  swap
  · obtain ⟨f, u, ux, hf⟩ := h x xs
    refine ⟨f, u, ?_, hf⟩
    rw [nhdsWithin_union]
    exact mem_sup.mpr ⟨ux, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨tᶜ,ht.isOpen_compl.mem_nhds xt, by simp⟩⟩
  obtain ⟨u, f, ux, uc, hf⟩ := h.local_closed hs x
  obtain ⟨v, g, vx, vc, hg⟩ := h'.local_closed ht x
  obtain ⟨w, b, wc, hcov, hb, eb⟩ := circle_ext (uc.inter vc)
    ((hf.mono inter_subset_left).continuous (hg.mono inter_subset_right))
  let p : PartialSection L := ⟨u, f, hf⟩
  let q : PartialSection L := ⟨v ∩ w, b * g,
    by simpa only [one_mul] using
      ((on_one.mpr hb).mono inter_subset_right).mul (hg.mono inter_subset_left)⟩
  obtain ⟨r, hr, hr', _⟩ := PartialSection.glue (a := p) (b := q) uc (vc.inter wc) (fun y hy =>
    (div_mul_cancel (f y) (g y)).symm.trans
      (congrArg (· * g y) (eb ⟨hy.1, hy.2.1⟩).symm))
  refine ⟨_, _, ?_, r.isSection⟩
  rw [nhdsWithin_union]
  exact mem_sup.mpr ⟨mem_of_superset ux hr.1, mem_of_superset
    (inter_mem vx (mem_nhdsWithin_of_mem_nhds <|
      mem_interior_iff_mem_nhds.mp (hcov
        ⟨mem_of_mem_nhdsWithin xs ux, mem_of_mem_nhdsWithin xt vx⟩))) hr'.1⟩

end Line

end

end OAI.Topology.HermitianLine
