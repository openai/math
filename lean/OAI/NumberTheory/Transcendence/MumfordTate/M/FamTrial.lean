module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed
public import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Trial geometry

Given a seed we construct the family over its affine parameter space
(`Trial`). Here we show:

* Proper over the parameter space, with a polynomial good locus giving
  an SNC family of dimension r. All fibers are like this on the
  boundary at infinity.
* On U, the main affine open, the family is given by a graph.
* Thus smoothness over V (all parameters except the pencil coordinate),
  and good behavior of the boundary.

The good locus is used both here and on arbitrary curves later.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation

open Scheme.Hom SFT

abbrev V (σ : Type) := Sp (MvPolynomial σ ℚ)

namespace V

variable {σ : Type}

def π (σ : Type) : V σ ⟶ Sp ℚ := Sp.map MvPolynomial.C

instance [Finite σ] : IsSFT (π σ) := (Params σ ℚ).sft
instance [Finite σ] : Smooth (π σ) := Params.smooth

def s (j : σ) : (V σ).Raw := Sp.raw (MvPolynomial.X j)

lemma reg_s (j : σ) : (V σ).RegOn Set.univ (s j) := fun _ _ ↦ Sp.regAt_raw ..

end V

open Polynomial

abbrev Poly (σ : Type) := (MvPolynomial σ ℚ)[X]

abbrev P (σ : Type) := Sp (Poly σ)

namespace P

variable {σ : Type}

def v (σ : Type) : P σ ⟶ V σ := Sp.map C

def π (σ : Type) : P σ ⟶ Sp ℚ := v σ ≫ V.π σ

instance : IsSFT (v σ) := (aff _ _).sft

def t (σ : Type) : (P σ).Raw := Sp.raw X

def s (j : σ) : (P σ).Raw := (v σ).rawMap (V.s j)

lemma reg_t (σ : Type) : (P σ).RegOn Set.univ (t σ) := fun _ _ ↦ Sp.regAt_raw ..

lemma reg_s (j : σ) : (P σ).RegOn Set.univ (s j) :=
  fun z _ ↦ (V.reg_s j _ trivial).map _ z

lemma chart (x : P σ) : (v σ).Chart x (fun _ : Unit ↦ t σ x) :=
  Sp.chart_polynomial x

instance : Smooth (v σ) :=
  smooth_iff_forall_smoothAt.mpr fun x ↦ (chart x).smoothAt

instance [Finite σ] : IsSFT (π σ) := by unfold π; infer_instance
instance [Finite σ] : Smooth (π σ) := by unfold π; infer_instance

variable {T : Scheme.{0}}

lemma exists_map (b : T ⟶ V σ) {w : T.Raw} (hw : T.RegOn Set.univ w) :
    ∃ a : T ⟶ P σ, a ≫ v σ = b ∧ a.rawMap (t σ) = w := by
  let r := T.regOnSubring Set.univ
  let e := eval₂RingHom (b.spCoord.codRestrict r (fun p z _ ↦ b.regAt_spCoord p z)) ⟨w,hw⟩
  obtain ⟨a,ha⟩ := exists_spCoord (r.subtype.comp e) fun p ↦ (e p).property
  refine ⟨a, ext_spCoord _ _ (fun p ↦ ?_), ?_⟩
  · rw [v, spCoord_comp_map, ha]
    simp [e]
    rfl
  · change a.spCoord X = _
    rw [ha]
    simp [e]

lemma hom_ext {a d : T ⟶ P σ} (e : a ≫ v σ = d ≫ v σ)
    (h : a.rawMap (t σ) = d.rawMap (t σ)) : a = d := by
  refine ext_spCoord _ _ (RingHom.congr_fun ?_)
  refine Polynomial.ringHom_ext (fun p ↦ ?_) h
  rw [← spCoord_comp_map, ← spCoord_comp_map]
  rw [← v, e]

lemma exists_map' [Finite σ] (p : T ⟶ Sp ℚ) {u : σ → T.Raw} {w : T.Raw}
    (hu : ∀ j, T.RegOn Set.univ (u j)) (hw : T.RegOn Set.univ w) :
    ∃ a : T ⟶ P σ, (∀ j, a.rawMap (s j) = u j) ∧ a.rawMap (t σ) = w := by
  obtain ⟨a,hv,ht⟩ := exists_map (Params.lift p u hu) hw
  refine ⟨a, fun j ↦ ?_, ht⟩
  rw [s, ← RingHom.comp_apply, ← comp_rawMap, hv]
  exact Params.rawMap_lift ..

lemma exists_center (σ : Type) [Finite σ] : ∃ z, Seed.Center (s (σ := σ)) (t σ) z := by
  obtain ⟨a,hs,ht⟩ := exists_map' (σ := σ) (𝟙 (Sp ℚ))
    (fun _ ↦ (Sp ℚ).regOn_zero _) ((Sp ℚ).regOn_zero _)
  let z : Sp ℚ := IsLocalRing.closedPoint ℚ
  refine ⟨a z, fun j ↦ ?_, ?_⟩
  · rw [← isUnit_rawMap, hs, Pi.zero_apply]
    exact not_isUnit_zero
  · rw [← isUnit_rawMap, ht, Pi.zero_apply]
    exact not_isUnit_zero

end P

/-- The total space of our pencil family. -/
structure Trial (F : Farm) (σ : Type) [Fintype σ] extends Seed F σ where
  S : SchFT ℚ
  p : S.X ⟶ F.X.X
  f : S.X ⟶ P σ
  equation : (prod.lift p f).IsHypersurface
    (toSeed.equation prod.fst prod.snd P.s (P.t σ))

namespace Trial

variable {σ : Type} [Fintype σ] {F : Farm}

local instance ambient_sft :
    IsSFT (prod.snd : F.X.X ⨯ P σ ⟶ _) :=
  MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π (P.π σ)) inferInstance

lemma of_seed (R : Seed F σ) : Nonempty (Trial F σ) := by
  have reg : ((prod.fst : F.X.X ⨯ P σ ⟶ _).lineMap (bundle R.x)).Reg
      (R.equation prod.fst prod.snd P.s (P.t σ)) :=
    R.reg_eqn _ ((F.X.X ⨯ P σ).regOn_one _)
      (fun j z _ ↦ (P.reg_s j _ trivial).map _ z)
      (fun z _ ↦ (P.reg_t σ _ trivial).map _ z)
  obtain ⟨S,i,hi⟩ := (⟨_, prod.snd ≫ P.π σ⟩ : SchFT ℚ).exists_isHypersurface reg
  refine ⟨R, S, i.hom ≫ prod.fst, i.hom ≫ prod.snd, ?_⟩
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  exact hi

theorem exists_trial (F : Farm) : ∃ (σ : Type) (_ : Fintype σ), Nonempty (Trial F σ) := by
  obtain ⟨σ,_,⟨R⟩⟩ := exists_seed F
  exact ⟨σ,_,of_seed R⟩

variable (A : Trial F σ)

instance : IsClosedImmersion (prod.lift A.p A.f) := A.equation.closed

instance : IsProper A.f := by
  have : IsProper (prod.snd : F.X.X ⨯ P σ ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π (P.π σ))
      (IsProjective.isProper F.X.π)
  rw [← prod.lift_snd A.p A.f]; infer_instance

def GoodAt (x : A.S.X) : Prop :=
  A.f.SNCAt x (fun j ↦ (F.D j).comap A.p) ∧ A.f.rdim x = F.r

lemma goodAt_center (x : A.S.X)
    (hx : A.p x ∉ F.U ∨ Seed.Center P.s (P.t σ) (A.f x)) : A.GoodAt x := by
  have := LocallyOfFiniteType.isLocallyNoetherian
    ((prod.snd : F.X.X ⨯ P σ ⟶ _) ≫ P.π σ)
  simpa only [GoodAt, prod.lift_fst, prod.lift_snd] using A.toSeed.sncAt_center
    (Sp.isPullback_rat F.X.π (P.π σ)) A.equation x
    (by rw [← comp_apply, ← comp_apply, prod.lift_fst, prod.lift_snd]; exact hx)

lemma isOpen_goodAt : IsOpen {x | A.GoodAt x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨snc,dim⟩
  exact (snc.eventually.and snc.smoothAt.eventually_rdim).mono fun _ h ↦
    ⟨h.1,h.2.trans dim⟩

lemma exists_q : ∃ q : Poly σ, q ≠ 0 ∧
    ∀ x, IsUnit (Sp.raw q (A.f x)) → A.GoodAt x := by
  have op := (A.f.isClosedMap _ A.isOpen_goodAt.isClosed_compl).isOpen_compl
  obtain ⟨z,hz⟩ := P.exists_center σ
  obtain ⟨_,⟨q,rfl⟩,mem,sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := z) (by rintro ⟨x,h,rfl⟩; exact h (A.goodAt_center x (.inr hz))) op
  refine ⟨q, fun e ↦ mem (e.symm ▸ z.asIdeal.zero_mem), fun x hx ↦ ?_⟩
  by_contra bad
  exact sub ((Sp.raw_unit_iff ..).mp hx) ⟨x,bad,rfl⟩

def q : Poly σ := A.exists_q.choose

lemma q_ne : A.q ≠ 0 := A.exists_q.choose_spec.1

lemma goodAt_q (x : A.S.X) (hx : IsUnit (Sp.raw A.q (A.f x))) :
    A.GoodAt x := A.exists_q.choose_spec.2 x hx

/-! ## Graph -/

/-- Family projection, omitting the pencil coordinate. -/
def v : A.S.X ⟶ V σ := A.f ≫ P.v σ

def t : A.S.X.Raw := A.f.rawMap (P.t σ)

lemma reg_t : A.S.X.RegOn Set.univ A.t :=
  fun z _ ↦ (P.reg_t σ _ trivial).map A.f z

variable {Z : Scheme.{0}}

private lemma factors_iff {p : Z ⟶ F.X.X} (hp : ∀ z, p z ∈ F.U)
    (b : Z ⟶ P σ) :
    (∃ i, i ≫ A.p = p ∧ i ≫ A.f = b) ↔
      b.rawMap (P.t σ) =
        A.toSeed.graph p (fun j ↦ (b ≫ P.v σ).rawMap (V.s j)) := by
  have eq : (prod.lift p b).rawMap
      (A.toSeed.equation prod.fst prod.snd P.s (P.t σ)) =
      A.toSeed.eqn p 1 (fun j ↦ (b ≫ P.v σ).rawMap (V.s j)) (b.rawMap (P.t σ)) := by
    simp only [Seed.equation, Seed.rawMap_eqn, prod.lift_fst, map_one,
      ← RingHom.comp_apply, ← comp_rawMap, prod.lift_snd]
    simp only [P.s, comp_rawMap, RingHom.comp_apply]
  rw [← A.toSeed.eqn_zero_iff hp, ← eq]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    rw [← prod.comp_lift, comp_rawMap, RingHom.comp_apply, A.equation.eq_zero, map_zero]
  · intro h
    obtain ⟨i,e⟩ := A.equation.lift _ h
    exact ⟨i,
      by simpa only [Category.assoc, prod.lift_fst] using e =≫ prod.fst,
      by simpa only [Category.assoc, prod.lift_snd] using e =≫ prod.snd⟩

lemma graph_lift {p : Z ⟶ F.X.X} (hp : ∀ z, p z ∈ F.U) (v : Z ⟶ V σ) :
    ∃ i : Z ⟶ A.S.X, i ≫ A.p = p ∧ i ≫ A.v = v := by
  obtain ⟨b,hv,ht⟩ := P.exists_map v
    (A.toSeed.reg_graph hp (fun j z _ ↦ (V.reg_s j _ trivial).map v z))
  obtain ⟨i,rfl,rfl⟩ := (A.factors_iff hp b).mpr (by rw [ht,hv])
  exact ⟨i,rfl,(Category.assoc ..).symm.trans hv⟩

lemma graph_formula (i : Z ⟶ A.S.X) (hp : ∀ z, (i ≫ A.p) z ∈ F.U) :
    i.rawMap A.t = A.toSeed.graph (i ≫ A.p) (fun j ↦ (i ≫ A.v).rawMap (V.s j)) := by
  have := (A.factors_iff hp (i ≫ A.f)).mp ⟨i,rfl,rfl⟩
  rwa [Category.assoc, comp_rawMap i A.f, RingHom.comp_apply] at this

lemma graph_ext {a b : Z ⟶ A.S.X}
    (ha : ∀ z, (a ≫ A.p) z ∈ F.U)
    (hp : a ≫ A.p = b ≫ A.p) (hv : a ≫ A.v = b ≫ A.v) : a = b := by
  have hf : a ≫ A.f = b ≫ A.f := by
    refine P.hom_ext (by simpa [v] using hv) ?_
    simp only [comp_rawMap, RingHom.comp_apply]
    rw [← t]
    rw [A.graph_formula a ha, A.graph_formula b (by rwa [← hp]), hp, hv]
  rw [← cancel_mono (prod.lift A.p A.f), prod.comp_lift, prod.comp_lift, hp, hf]

/-- S as an object over X. -/
def projection : A.S ⟶ F.X := ⟨A.p, Subsingleton.elim ..⟩

/-- Cartesian graph characterization over an open. -/
lemma isPullback_open (U : F.X.X.Opens) (h : U ≤ F.U) :
    IsPullback (A.projection.openSub _ U le_rfl).hom
      ((A.S.openImm _).hom ≫ A.v)
      (F.X.openSub U).π (V.π σ) := by
  have sq : IsPullback (A.projection.openSub _ U le_rfl).hom
      (A.S.openImm _).hom _ A.p := A.projection.isPullback_openSub U
  refine .mk' (Subsingleton.elim ..) ?_ ?_
  · intro T a b ep ev
    apply sq.hom_ext ep
    apply A.graph_ext
    · rw [Category.assoc, ← sq.w]
      intro z
      exact h ((A.projection.openSub _ U le_rfl).hom (a z)).property
    · rw [Category.assoc, Category.assoc, ← sq.w, ← Category.assoc, ep, Category.assoc]
    · simpa using ev
  · intro T a b _
    obtain ⟨i,ep,ev⟩ := A.graph_lift (p := a ≫ (F.X.openImm U).hom)
      (fun z ↦ h (a z).property) b
    exact ⟨sq.lift a i ep.symm, sq.lift_fst .., (sq.lift_snd_assoc ..).trans ev⟩

/-- The open graph part and its two projections. -/
abbrev G := A.S.openSub (A.projection.hom ⁻¹ᵁ F.U)

def i : A.G ⟶ A.S := A.S.openImm _

def a : A.G ⟶ F.A := A.projection.openSub _ _ le_rfl

instance : IsOpenImmersion A.i.hom := by unfold i; infer_instance

lemma graph_square : IsPullback A.a.hom (A.i.hom ≫ A.v) F.A.π (V.π σ) :=
  A.isPullback_open _ le_rfl

lemma graph_p : A.a.hom ≫ (F.X.openImm F.U).hom = A.i.hom ≫ A.p :=
  (A.projection.isPullback_openSub F.U).w

lemma range_i (x : A.S.X) (hx : A.p x ∈ F.U) : x ∈ Set.range A.i.hom :=
  ⟨⟨x,hx⟩,rfl⟩

lemma goodAt_boundary (x : A.S.X) (hx : A.p x ∉ F.U) : A.GoodAt x :=
  A.goodAt_center x (.inl hx)

lemma snc_v : A.v.SNC (fun j ↦ (F.D j).comap A.p) := by
  refine snc_iff.mpr fun x ↦ ?_
  by_cases hx : A.p x ∈ F.U
  · obtain ⟨y,rfl⟩ := A.range_i x hx
    apply SNCAt.of_open
    have h := F.snc.precomp (F.X.openImm F.U).hom
    rw [(F.X.openImm F.U).over] at h
    simpa only [← Scheme.IdealSheafData.comap_comp, A.graph_p]
      using (h.baseChange A.graph_square).sncAt y
  · exact (A.goodAt_boundary x hx).1.postcomp ((P.v σ).smoothAt _)

instance : Smooth A.v := A.snc_v.smooth

lemma snc_total : A.S.π.SNC (fun j ↦ (F.D j).comap A.p) := by
  rw [Subsingleton.elim A.S.π (A.v ≫ V.π σ)]
  exact A.snc_v.postcomp _

lemma smooth_total : Smooth A.S.π := A.snc_total.smooth

lemma dim_v (x : A.S.X) : A.v.rdim x = F.d := by
  by_cases hx : A.p x ∈ F.U
  · obtain ⟨y,rfl⟩ := A.range_i x hx
    have : Smooth F.A.π := by rw [← (F.X.openImm F.U).over]; infer_instance
    have h := rdim_baseChange A.graph_square y
    rw [rdim_comp, rdim_of_etale, zero_add] at h
    rw [h, ← (F.X.openImm F.U).over, rdim_comp, rdim_of_etale, zero_add, F.dim]
  · have h := A.goodAt_boundary x hx
    rw [v, h.1.smoothAt.rdim_comp ((P.v σ).smoothAt _), h.2, (P.chart _).rdim]
    simp [Farm.d]

open SFT in
lemma complexGraph :
    ∃ j : ((AC F).prod (Params σ ℂ)).X ⟶ A.G.X,
      IsPullback j ((AC F).snd (Params σ ℂ)).hom
        (A.i.hom ≫ A.v) (Params.cart σ (algebraMap ℚ ℂ)).hom ∧
      j.rawMap (A.i.hom.rawMap A.t) = A.toSeed.perturbation.total := by
  let k := algebraMap ℚ ℂ
  let r := ((AC F).fst (Params σ ℂ)).hom
  let s := ((AC F).snd (Params σ ℂ)).hom
  let u : (Params σ ℂ).X ⟶ V σ := (Params.cart σ k).hom
  let c := (F.A.cart (Sp.map k)).hom
  let j := A.graph_square.lift (r ≫ c) (s ≫ u) (Subsingleton.elim ..)
  have ja : j ≫ A.a.hom = r ≫ c := A.graph_square.lift_fst ..
  have jv : j ≫ A.i.hom ≫ A.v = s ≫ u := A.graph_square.lift_snd ..
  have jp : j ≫ A.i.hom ≫ A.p = r ≫ affineMap F := by
    rw [← A.graph_p, ← Category.assoc, ja, Category.assoc]
    rfl
  refine ⟨j, .of_right ?_ jv A.graph_square, ?_⟩
  · rw [ja, Subsingleton.elim (u ≫ V.π σ) ((Params σ ℂ).π ≫ Sp.map k)]
    exact (prod_pb ..).paste_horiz (F.A.cart _).pb
  · rw [A.graph_formula A.i.hom (fun z ↦ z.property), Seed.rawMap_graph, jp]
    have es (n : σ) : j.rawMap ((A.i.hom ≫ A.v).rawMap (V.s n)) =
        s.rawMap (Params.x ℂ n) := by
      have eu : u.rawMap (V.s n) = Params.x ℂ n := Params.rawMap_cart k n
      rw [← RingHom.comp_apply, ← comp_rawMap, jv, comp_rawMap, RingHom.comp_apply, eu]
    rw [funext es, Seed.graph, comp_rawMap]
    rfl

lemma crit_iff {k : Type} [Field k] (x : A.S.X.pt k) :
    A.v.Critical x A.t ↔ ¬ A.f.SmoothAt x.support :=
  (not_iff_comm.mp (smoothAt_iff_not_critical (a := A.f)
    rfl x (A.v.smoothAt _) (P.t σ) (P.chart _)).symm).symm

lemma critical_range {k : Type} [Field k] {x : A.S.X.pt k}
    (h : A.v.Critical x A.t) : x ∈ Set.range A.i.hom.pt := by
  refine (Scheme.pt.mem_range_pt_iff ..).mpr (A.range_i _ (by_contra fun hn ↦ ?_))
  exact (A.crit_iff x).mp h (A.goodAt_boundary _ hn).1.smoothAt

/-! ## Slices -/

lemma square_prod_snd {B T : Scheme.{0}} (u : T ⟶ B) (D : Scheme.{0}) :
    IsPullback (prod.map (𝟙 D) u) prod.snd prod.snd u := by
  refine .mk' (by simp) ?_ ?_
  · intro _ _ _ e h
    exact prod.hom_ext (by simpa using e =≫ prod.fst) h
  · intro _ a b e
    exact ⟨prod.lift (a ≫ prod.fst) b,
      prod.hom_ext (by simp) (by simp [e]), prod.lift_snd ..⟩

lemma pull_eqn {T : Scheme.{0}} (u : T ⟶ P σ)
    {q : Z ⟶ T} {b : Z ⟶ A.S.X} (sq : IsPullback b q A.f u) :
    (prod.lift (b ≫ A.p) q).IsHypersurface
      (A.toSeed.equation prod.fst (prod.snd ≫ u) P.s (P.t σ)) := by
  let a : (F.X.X ⨯ T) ⟶ (F.X.X ⨯ P σ) := prod.map (𝟙 _) u
  have pb : IsPullback b (prod.lift (b ≫ A.p) q) (prod.lift A.p A.f) a := by
    refine .of_bot ?_ ?_ (square_prod_snd u F.X.X)
    · rw [prod.lift_snd,prod.lift_snd]
      exact sq
    · apply prod.hom_ext <;> simp [a, sq.w]
  have h := A.equation.pull pb
  simpa only [Seed.equation, Seed.rawMap_eqn, map_one, ← RingHom.comp_apply,
    ← comp_rawMap, a, prod.map_fst, Category.comp_id, prod.map_snd] using h

lemma pull_data {T : Scheme.{0}} {u : T ⟶ P σ} {q : Z ⟶ T} {b : Z ⟶ A.S.X}
    (sq : IsPullback b q A.f u) (hu : ∀ y, IsUnit (Sp.raw A.q (u y))) :
    q.SNC (fun j ↦ (F.D j).comap (b ≫ A.p)) ∧
    ∀ z, q.rdim z = F.r := by
  have hg (z : Z) := A.goodAt_q (b z) (by rw [← comp_apply, sq.w]; exact hu _)
  refine ⟨snc_iff.mpr (fun z ↦ ?_), fun z ↦
    ((hg z).1.smoothAt.rdim_baseChange sq).trans (hg z).2⟩
  simpa only [Scheme.IdealSheafData.comap_comp] using (hg z).1.baseChange sq

end Trial

end OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation
