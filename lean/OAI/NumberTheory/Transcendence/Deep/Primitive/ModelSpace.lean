module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.Model
import OAI.NumberTheory.Transcendence.Deep.Primitive.HCover
import OAI.NumberTheory.Transcendence.Deep.Primitive.RZDomain
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Params

/-!
# The space over an h-point

Topology and approximation for the Riemann-Zariski space `w.Space ι`.
Over each model there are two centers: the right center of V, and the
left center of the join W·V.

* Opens for the right center, varying the model, give a basis.
* At V, any Zariski neighborhood of the left center contains a right-center
  neighborhood after further modeling, in a strong sense: the preimage on
  the left side of the later model, of a Zariski neighborhood of the right
  center, maps into the given neighborhood.

Proof ingredients: continuity of join of two valuations (same field);
realizing elements on models via graphs; testing opens on all valuations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence

namespace RZ

variable {K : Type} [Field K]

def join (v w : RZ K) : RZ K := ⟨v.ring ⊔ w.ring⟩

lemma join_self (v : RZ K) : join v v = v := RZ.ext (sup_idem _)

open Filter Topology

theorem continuous_join : Continuous (Function.uncurry (join (K := K))) := by
  refine continuous_iff.mpr fun x => isOpen_iff_mem_nhds.mpr fun p hp =>
    eventually_mem_set.mp ?_
  let A := p.1.ring.toSubring
  let B := p.2.ring.toSubring
  change x ∈ A ⊔ B at hp
  rw [show A ⊔ B = Subring.closure ((A : Set K) ∪ B) by simp [Subring.closure_union]] at hp
  simp only [Set.mem_preimage, Function.uncurry, mem_basic]
  induction hp using Subring.closure_induction with
  | zero => exact .of_forall (fun _ => zero_mem _)
  | one => exact .of_forall (fun _ => one_mem _)
  | add _ _ _ _ ha hb => exact (ha.and hb).mono fun _ h => add_mem h.1 h.2
  | mul _ _ _ _ ha hb => exact (ha.and hb).mono fun _ h => mul_mem h.1 h.2
  | neg _ _ ha => exact ha.mono fun _ h => neg_mem h
  | mem z hz =>
    rcases hz with h|h
    · filter_upwards [(continuous_fst.tendsto p).eventually ((isOpen_basic z).eventually_mem h)]
      exact fun q h => (le_sup_left : q.1.ring ≤ (join q.1 q.2).ring) h
    · filter_upwards [(continuous_snd.tendsto p).eventually ((isOpen_basic z).eventually_mem h)]
      exact fun q h => (le_sup_right : q.2.ring ≤ (join q.1 q.2).ring) h

variable {X : Scheme.{0}} [X.IsSeparated] {B : Type} [CommRing B]

private lemma open_support (f : X ⟶ Sp B) [LocallyOfFiniteType f] (x : X.pt K)
    (U : X.Opens) (v : RZ K) (y : X.pt v.ring) (e : y.map v.ring.subtype = x)
    (hy : y.support ∈ U) :
    ∃ T, IsOpen T ∧ v ∈ T ∧
      ∀ v' ∈ T, ∀ z : X.pt v'.ring, z.map v'.ring.subtype = x → z.support ∈ U := by
  obtain ⟨y, rfl⟩ := (y.mem_range_pt_iff U.ι).mpr (by simpa)
  subst x
  rw [← Scheme.pt.pt_map]
  let η := y.map v.ring.subtype
  obtain ⟨T, hT, d⟩ := dom_ft (U.ι ≫ f) η
  refine ⟨T, hT, ((Set.ext_iff.mp d v).mp ⟨y, rfl⟩).2, ?_⟩
  intro v' hv' z ez
  have hv : v' ∈ dom η := by
    rw [d, Scheme.pt.pt_comp, ← ez, Scheme.pt.pt_map]
    exact ⟨⟨_, rfl⟩, hv'⟩
  obtain ⟨w, hw⟩ := hv
  have : z = U.ι.pt w := RegularCenter.map_injective _ Subtype.val_injective
    (ez.trans ((congrArg _ hw.symm).trans (Scheme.pt.pt_map ..)))
  subst z
  exact w.support.property

end RZ

namespace Deep.ArPair.Model

open Filter Topology

variable {B k : Type} [CommRing B] [Field k] {ι : B →+* k} {w : ArPt k}

variable (a : Model ι w) (v : w.Space ι)

theorem continuous_center : Continuous a.center := by
  refine continuous_def.mpr fun U hU => isOpen_iff_mem_nhds.mpr fun v hv => ?_
  have := a.obj.hc.sep
  obtain ⟨T, hT, ht, p⟩ := RZ.open_support a.obj.Y.π _ ⟨U, hU⟩ _ _ (a.rightPt_generic v) hv
  exact mem_of_superset ((continuous_subtype_val.tendsto v) (hT.mem_nhds ht))
    (fun _ hx => p _ hx _ (a.rightPt_generic _))

private lemma over_of_lift (r : RZ w.Ω) (z : a.obj.Y.X.pt r.ring)
    (e : z.map r.ring.subtype = a.genericY) :
    ∃ v : w.Space ι, v.val = r ∧ a.center v = z.support := by
  have hr : r ∈ RZ.dom (a.obj.Y.π.pt a.genericY) := RZ.dom_pt_subset _ _ ⟨z, e⟩
  rw [a.base_genericY, RZ.dom_sp, Sp.toRingHom_pt] at hr
  exact ⟨⟨r, hr⟩, rfl, congrArg Scheme.pt.support
    (ArPt.Space.eq_centerPt ⟨r, hr⟩ a.obj a.x z e).symm⟩

lemma surjective_center : Function.Surjective a.center := by
  intro y
  obtain ⟨r, z, e, rfl⟩ := RZ.of_dominant a.genericY y
  obtain ⟨v, -, eq⟩ := a.over_of_lift r z e
  exact ⟨v, eq⟩

lemma realize_X {I : Type} [Finite I] (t : I → w.W) :
    ∃ b : Model ι w, a ≤ b ∧ ∀ i, ∃ s : b.obj.X.X.Raw, b.obj.X.X.RegOn Set.univ s ∧
      b.x.val.eval s = t i := by
  let P := SFT.Params I k
  let p : w.on P := SFT.Params.mkPt _ t
  obtain ⟨b, f, h, e⟩ := a.refine_over (trivial ι P) p
  let g : _ ⟶ P.X := f.left.hom
  have eq : g.pt b.x.val = p.val := congrArg Subtype.val e
  refine ⟨b, h, fun i => ⟨g.rawMap (SFT.Params.x k i), fun x _ =>
    Scheme.RegAt.map g x (SFT.Params.reg_x k i _ (Set.mem_univ _)), ?_⟩⟩
  rw [← Scheme.pt.eval_pt, eq, SFT.Params.eval_x]
  exact congrFun (SFT.Params.coord_mkPt _ t) i

private lemma basis_X {T : Set (RZ w.Ω)} (h : T ∈ 𝓝 (⟨w.W⟩ : RZ w.Ω)) :
    ∃ b : Model ι w, a ≤ b ∧ RZ.dom b.genericX ⊆ T := by
  obtain ⟨I, ⟨hI, hw⟩, hi⟩ := (RZ.hasBasis_nhds _).mem_iff.mp h
  have : Finite I := hI
  obtain ⟨b, hab, hb⟩ := a.realize_X (fun i : I => ⟨i, hw i.prop⟩)
  refine ⟨b, hab, ?_⟩
  rintro r ⟨z, e⟩
  refine hi (fun i hii => ?_)
  obtain ⟨s, hs, hv⟩ := hb ⟨i, hii⟩
  have : r.ring.subtype (z.eval s) = i := by
    rw [← z.eval_map_of_reg _ _ (hs _ (Set.mem_univ _)), e, genericX,
      ArPt.generic, Scheme.pt.eval_map_of_reg _ _ _ (hs _ (Set.mem_univ _)), hv]
    rfl
  rw [← this]
  exact (z.eval s).2

private lemma model_right {Y : Scheme} (p : Y ⟶ Sp B) [IsProper p] (y : Y.pt v.V)
    (e : p.pt y = Sp.pt v.emb) :
    ∃ (b : Model ι w) (g : b.obj.Y.X ⟶ Y), a ≤ b ∧ g.pt (b.rightPt v) = y := by
  obtain ⟨z, hz, hz'⟩ := RegularCenter.lift_pt_of_proper p
    (Sp.pt (w.emb.comp ι)) (y.map v.V.subtype)
    (by rw [Scheme.pt.pt_map, e, Sp.pt_map, Sp.pt_map];rfl)
  let X := pullback p (Sp.map ι)
  let j := pullback.fst p (Sp.map ι)
  let q := pullback.snd p (Sp.map ι)
  have : IsSFT p := {}
  have : IsSFT q := {}
  have : IsProper ((⟨_, p⟩ : SchFT B).π) := inferInstanceAs (IsProper p)
  let P : ArPair ι := ⟨⟨X, q⟩, ⟨Y, p⟩, j, pullback.condition⟩
  have c : z.hom ≫ p = Sp.map w.emb ≫ Sp.map ι :=
    (congrArg Scheme.pt.hom hz').trans (Sp.map_comp _ _)
  let x : w.on P.X := ⟨⟨pullback.lift _ _ c⟩, Scheme.pt.ext (pullback.lift_snd ..)⟩
  have ex : j.pt x.val = z := Scheme.pt.ext (pullback.lift_fst ..)
  obtain ⟨b, f, h, hf⟩ := a.refine_over P x
  refine ⟨b, f.right.hom, h, ?_⟩
  rw [rightPt, v.pt_centerPt, hf]
  exact (v.eq_centerPt P x y
    (((Scheme.pt.pt_map ..).trans ((congrArg (fun t : Y.pt w.W => t.map w.W.subtype) ex).trans hz)).symm)).symm

private lemma evalOs_range {X Y Z : Scheme} (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f]
    {A : Type} [CommRing A] [IsLocalRing A] (x : X.pt A) (y : Y.pt A) (e : g.pt y = f.pt x) :
    Set.range x.evalOs ⊆ Set.range y.evalOs := by
  calc
    _ ⊆ Set.range (f.pt x).evalOs := by
      rintro _ ⟨a, rfl⟩
      have : _ ∈ Set.range f.pt := (Scheme.pt.mem_range_pt_iff _ (Z.ptOs (f x.support))).mpr
        (by rw [Scheme.pt.support_ptOs]; exact Set.mem_range_self _)
      obtain ⟨b, rfl⟩ := (f.mapOs_bijective _ this).surjective a
      rw [Scheme.pt.evalOs_pt]
      exact ⟨b, rfl⟩
    _ ⊆ _ := by
      rw [← e, Scheme.pt.evalOs_pt]
      rintro _ ⟨a, rfl⟩
      exact ⟨_, rfl⟩

theorem realize_Y {I : Type} [Finite I] (t : I → v.V) :
    ∃ b : Model ι w, a ≤ b ∧ ∀ i, t i ∈ Set.range (b.rightPt v).evalOs := by
  let P := SFT.Params I B
  have := IsQuasiProjective.of_affine P.π
  obtain ⟨Y, j, p, _, _, e⟩ := HCover.compactify P.π
  have := IsProjective.isProper p
  let x : P.pt (Sp.pt v.emb) := SFT.Params.mkPt _ t
  obtain ⟨b, g, h, eq⟩ := a.model_right v p (j.pt x.val)
    (by rw [← Scheme.pt.pt_comp, e, x.prop])
  refine ⟨b, h, fun i => evalOs_range j g _ _ eq ?_⟩
  exact ⟨_, (SFT.Params.eval_x x i).trans (congrFun (SFT.Params.coord_mkPt _ t) i)⟩

theorem basis_center {T : Set (w.Space ι)} (h : T ∈ 𝓝 v) :
    ∃ (b : Model ι w) (U : b.obj.Y.X.Opens),
      a ≤ b ∧ b.center v ∈ U ∧ b.center ⁻¹' (U : Set _) ⊆ T := by
  obtain ⟨I, ⟨hI, hv⟩, hi⟩ := (RZ.hasBasis_nhds_sub v).mem_iff.mp h
  have : Finite I := hI
  obtain ⟨b, hab, hb⟩ := a.realize_Y v (fun i : I => ⟨i, hv i.prop⟩)
  choose r hr using hb
  choose s hs e using fun i => (b.obj.Y.X.exists_regAt (r i))
  have ev : ∀ᶠ y in 𝓝 (b.center v), ∀ i, b.obj.Y.X.RegAt y (s i) :=
    eventually_all.mpr fun i => (hs i).eventually
  obtain ⟨U, hsub, hU, hu⟩ := mem_nhds_iff.mp ev
  refine ⟨b, ⟨U, hU⟩, hab, hu, fun v' hv' => hi (fun x hx => ?_)⟩
  let i : I := ⟨x, hx⟩
  have reg : b.obj.Y.X.RegAt (b.rightPt v').support (s i) := hsub hv' i
  have : v'.V.subtype ((b.rightPt v').eval (s i)) = x := by
    rw [← Scheme.pt.eval_map_of_reg _ _ _ reg, rightPt_generic, ← b.rightPt_generic v,
      Scheme.pt.eval_map_of_reg _ _ _ (hs i), Scheme.pt.eval_def, e, hr]
    rfl
  exact this ▸ ((b.rightPt v').eval (s i)).2

theorem shrink_left (T : a.obj.X.X.Opens) (ht : (a.leftPt v).support ∈ T) :
    ∃ (b : Model ι w) (h : a ≤ b) (U : b.obj.Y.X.Opens),
      b.center v ∈ U ∧ ∀ x, b.obj.j x ∈ U → (map h).left.hom x ∈ T := by
  obtain ⟨S, hS, hj, p⟩ := RZ.open_support a.obj.X.π _ T (v.val.join ⟨w.W⟩) _
    (a.leftPt_generic v) ht
  obtain ⟨V, hV, W, hW, hsub⟩ := mem_nhds_prod_iff.mp
    ((RZ.continuous_join.tendsto (v.val, ⟨w.W⟩)) (hS.mem_nhds hj))
  obtain ⟨c, hac, hc⟩ := a.basis_X hW
  obtain ⟨b, U, hcb, hU, hb⟩ := c.basis_center v (continuous_subtype_val.tendsto v hV)
  refine ⟨b, hac.trans hcb, U, hU, fun x hx => ?_⟩
  obtain ⟨r, z, e, rfl⟩ := RZ.of_dominant b.genericX x
  have gen {d : Model ι w} (h : d ≤ b) :
      ((map h).left.hom.pt z).map r.ring.subtype = d.genericX := by
    rw [← Scheme.pt.pt_map, e, map_genericX]
  have rw' : r ∈ W := hc ⟨_, gen hcb⟩
  have rv : r ∈ V := by
    obtain ⟨v', hv', he⟩ := b.over_of_lift r (b.obj.j.pt z) (by rw [← Scheme.pt.pt_map, e];rfl)
    rw [← hv']
    exact hb (Set.mem_preimage.mpr (he.symm ▸ hx))
  exact p r (by
    rw [← r.join_self]
    simpa only [Set.mem_preimage, Function.uncurry] using
      hsub (show (r, r) ∈ V ×ˢ W from ⟨rv, rw'⟩)) _ (gen (hac.trans hcb))

private lemma of_dense_specMap {A C : CommRingCat.{0}} (f : A ⟶ C)
    [IsSchemeTheoreticallyDominant (Spec.map f)] : Function.Injective f := by
  have h : Function.Injective (Spec.map f).appTop := (Spec.map f).app_injective ⊤
  intro x y e
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).2 x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).2 y
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality,
    CommRingCat.comp_apply, CommRingCat.comp_apply] at e
  rw [h ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).1 e)]

lemma evalOs_injective_of_dense {X : Scheme} {A : Type} [CommRing A] [IsLocalRing A]
    (x : X.pt A) [IsSchemeTheoreticallyDominant x.hom] [QuasiCompact x.hom] :
    Function.Injective x.evalOs := by
  let j := (X.ptOs x.support).hom
  have : Mono j := inferInstanceAs (Mono (X.fromSpecStalk x.support))
  have : Flat j := inferInstanceAs (Flat (X.fromSpecStalk x.support))
  have p : IsPullback (Sp.map x.evalOs) (𝟙 _) j x.hom :=
    .of_vert_isIso_mono ⟨(congrArg Scheme.pt.hom x.ptOs_map_evalOs).trans (Category.id_comp _).symm⟩
  exact @of_dense_specMap _ _ (CommRingCat.ofHom x.evalOs)
    (IsSchemeTheoreticallyDominant.of_isPullback p.flip)

lemma rightPt_dense : IsSchemeTheoreticallyDominant (a.rightPt v).hom := by
  have : IsSchemeTheoreticallyDominant (Sp.map v.V.subtype ≫ (a.rightPt v).hom) :=
    show IsSchemeTheoreticallyDominant ((a.rightPt v).map v.V.subtype).hom by
      rw [rightPt_generic]; infer_instance
  exact .of_comp (Sp.map v.V.subtype) _

lemma evalOs_rightPt_injective : Function.Injective (a.rightPt v).evalOs :=
  have := a.rightPt_dense v
  have : QuasiCompact (a.rightPt v).hom := .of_comp _ a.obj.Y.π
  evalOs_injective_of_dense _

/-! ## Compactifying valuation charts -/

variable {T : PairScheme}

abbrev space := (arSpace ι).obj a.obj.X

lemma compactify_chart [IsAffine T.left] [IsAffine T.right]
    (f : T ⟶ a.space) (hf : pairLFP f) :
    ∃ (P : ArPair ι) (i : T.left ⟶ P.X.X) (j : T.right ⟶ P.Y.X) (p : P.X ⟶ a.obj.X),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ IsProper p.hom ∧
      i ≫ P.j = T.hom ≫ j ∧ i ≫ p.hom = f.left ∧ j ≫ P.Y.π = f.right := by
  let l : T.left ⟶ a.obj.X.X := f.left
  let r : T.right ⟶ Sp B := f.right
  let g : a.obj.X.X ⟶ Sp B := a.space.hom
  have : LocallyOfFinitePresentation l := hf.left
  have : LocallyOfFinitePresentation r := hf.right
  have := IsQuasiProjective.of_affine r
  obtain ⟨Y, j, q, oj, _, ej⟩ := HCover.compactify r
  have := IsProjective.isProper q
  have e : l ≫ g = (T.hom ≫ j) ≫ q := by rw [Category.assoc, ej]; exact Arrow.w f
  let k' := pullback.lift _ _ e
  have : IsQuasiProjective (k' ≫ pullback.fst g q) := by
    rw [pullback.lift_fst]
    exact .of_affine _
  have := IsQuasiProjective.of_comp k' (pullback.fst g q)
  obtain ⟨X, i, m, oi, _, em⟩ := HCover.compactify k'
  have := IsProjective.isProper m
  let p := m ≫ pullback.fst g q
  have hp : IsProper p := by unfold p; infer_instance
  have : IsSFT p := {}
  have : IsSFT q := {}
  have : IsProper (⟨Y, q⟩ : SchFT B).π := inferInstanceAs (IsProper q)
  let P : ArPair ι :=
    ⟨⟨X, p ≫ a.obj.X.π⟩, ⟨Y, q⟩, m ≫ pullback.snd g q, by
      change _ ≫ q = (p ≫ _) ≫ _
      rw [Category.assoc, Category.assoc, ← pullback.condition]
      exact (Category.assoc m _ g).symm⟩
  refine ⟨P, i, j, ⟨p, rfl⟩, oi, oj, hp, ?_, ?_, ej⟩
  · change i ≫ m ≫ _ = _
    rw [← Category.assoc, em, pullback.lift_snd]
  · change i ≫ m ≫ _ = l
    rw [← Category.assoc, em, pullback.lift_fst]

lemma track_chart (P : ArPair ι) (p : P.X ⟶ a.obj.X) [IsProper p.hom]
    (u : P.X.X.pt v.join) (t : P.Y.X.pt v.V)
    (e : p.hom.pt u = a.leftPt v) (e' : P.j.pt u = t.map v.pair.incl) :
    ∃ (b : Model ι w) (h : a ≤ b) (g : b.obj ⟶ P),
      g.left ≫ p = (map h).left ∧ g.left.hom.pt (b.leftPt v) = u ∧
      g.right.hom.pt (b.rightPt v) = t := by
  obtain ⟨z, hz, ep⟩ := RegularCenter.lift_pt_of_proper' p.hom v.inclW v.join.subtype
    Subtype.val_injective rfl a.x.val u e
  have zb : P.X.π.pt z = Sp.pt w.emb := by
    rw [← p.over, Scheme.pt.pt_comp, ep, a.x.prop]
  obtain ⟨b, g, h, hg⟩ := a.refine_over P ⟨z, zb⟩
  have : g.left ≫ p = (map h).left := by
    apply SFT.Hom.ext
    apply IsSchemeTheoreticallyDominant.ext a.obj.X.π (by simp) b.x.val.hom
    exact congrArg (fun y => y.val.hom) (show (g.left ≫ p).pt b.x = (map h).left.pt b.x by
      rw [SFT.pt_comp, hg, map_pt]; exact Subtype.ext ep)
  have hl : g.left.hom.pt (b.leftPt v) = u := by rw [leftPt, v.pt_liftW, hg]; exact hz
  refine ⟨_, h, g, this, hl, ?_⟩
  have := P.hc.sep
  apply RegularCenter.map_injective v.pair.incl v.pair.incl_injective
  beta_reduce
  rw [← Scheme.pt.pt_map, rightPt_incl, ← Scheme.pt.pt_comp,
    ← g.comm, Scheme.pt.pt_comp, hl, e']

end Deep.ArPair.Model
end OAI.NumberTheory.Transcendence
