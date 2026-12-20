module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
public import Mathlib.FieldTheory.KrullTopology

/-!
# Galois action: sheaves on the spectrum of a field

For corroborating Abel–Jacobi using the Hochschild–Serre edge.
We give self-contained proofs to keep this development part of the
proof-independent backing for the Atlas. The generalization to
positive characteristic isn't needed here.

We work directly with discrete continuous G-modules and equivariant
maps. In particular, without needing to construct any additional
category structures, we can convert *arbitrary* such objects to
sheaves and prove full faithfulness of the stalk.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge

open CategoryTheory AlgebraicGeometry Topology

noncomputable section

variable (k Ω : Type) [Field k] [Field Ω]

abbrev site := EtSite (Sp k)

abbrev closedPt [IsAlgClosed Ω] : (site Ω).pt := Scheme.GeomPt.of (𝟙 (Sp Ω))

variable [Algebra k Ω] [IsAlgClosed Ω]

abbrev base := EtSite.map (Sp.map (algebraMap k Ω))

abbrev pt : (site k).pt := base k Ω (closedPt Ω)

lemma pt_hom : (pt k Ω).hom = Sp.map (algebraMap k Ω) :=
  Category.id_comp _

variable {k Ω}

abbrev sp (σ : Gal(Ω/k)) : Sp Ω ⟶ Sp Ω :=
  Sp.map σ.toRingEquiv.toRingHom

omit [IsAlgClosed Ω] in
lemma sp_over (σ : Gal(Ω/k)) :
    sp σ ≫ Sp.map (algebraMap k Ω) = Sp.map (algebraMap k Ω) :=
  (Sp.map_comp ..).symm.trans (congrArg _ (RingHom.ext σ.commutes))

/-- Galois action on the geometric fibre, characterized on all
étale charts by postcomposing field embeddings. -/
def gen (σ : Gal(Ω/k)) : (site k).Gen (pt k Ω) (pt k Ω) :=
  .ofField (sp (Ω := Ω) σ) (by rw [pt_hom]; exact sp_over σ)

lemma gen_on (σ : Gal(Ω/k)) {U : (site k).Obj} (t : (site k).ptOver U (pt k Ω)) :
    ((gen σ).on t).hom = sp σ ≫ t.hom := by rw [gen, Site.Gen.ofField_on]

@[simp] lemma gen_one : gen (1 : Gal(Ω/k)) = .id _ := by
  ext
  rw [gen_on, show sp (1 : Gal(Ω/k)) = 𝟙 _ from Sp.map_id, Category.id_comp]
  rfl

lemma gen_mul (σ τ : Gal(Ω/k)) :
    gen (σ * τ) = (gen σ).comp (gen τ) := by
  ext
  rw [gen_on, show sp (σ * τ) = sp σ ≫ sp τ from
      Sp.map_comp σ.toRingEquiv.toRingHom τ.toRingEquiv.toRingHom,
    Category.assoc, Site.Gen.comp_on, gen_on, gen_on]

/-! ### Field charts -/

abbrev chart (k L : Type) [Field k] [Field L] [CharZero k]
    [Algebra k L] [FiniteDimensional k L] : (site k).Obj :=
  ⟨Sp L, Sp.map (algebraMap k L), by
    refine (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_
    change (algebraMap k L).Etale
    rw [RingHom.etale_algebraMap]
    exact ⟨.of_isSeparable .., Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩⟩

variable [CharZero k]

lemma chart_refine {U : (site k).Obj} {p : (site k).pt} (u : (site k).ptOver U p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (v : (site k).ptOver (chart k L) p) (i : chart k L ⟶ U),
      (site k).map i p v = u := by
  have := lqf_unramified U.hom
  have : T1Space U.left := t1Space_iff_specializes_imp_eq.mpr
    fun _ _ h => eq_of_specializes_lqf U.hom h (Subsingleton.elim ..)
  let x := u.hom (IsLocalRing.closedPoint p.Ω)
  let L := U.left.residueField x
  let f : Sp L ⟶ U.left := U.left.fromSpecResidueField x
  have : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp isClosed_singleton
  let := (Sp.pre (f ≫ U.hom)).toAlgebra

  have e : Sp.map (algebraMap k L) = f ≫ U.hom := Sp.map_pre _
  have : FiniteDimensional k L := by
    refine RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff
      (CommRingCat.ofHom (algebraMap k L))).mp ?_)
    change IsFinite (Sp.map _)
    rw [e, isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨v, hv⟩ : ∃ v, v ≫ f = u.hom :=
    ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ..⟩
  have w : v ≫ Sp.map (algebraMap k L) = p.hom := by
    rw [e, ← Category.assoc, hv, u.fac]
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    ⟨v,w⟩, ⟨f,e.symm⟩, OverPoint.Lift.ext hv⟩

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]

def mark (a : L →ₐ[k] Ω) : (site k).ptOver (chart k L) (pt k Ω) :=
  ⟨Sp.map a.toRingHom, by
    change _ ≫ Sp.map (algebraMap k L) = _
    rw [pt_hom, ← Sp.map_comp]
    exact congrArg _ (RingHom.ext a.commutes)⟩

lemma gen_mark (σ : Gal(Ω/k)) (a : L →ₐ[k] Ω) :
    (gen σ).on (mark a) = mark (σ.toAlgHom.comp a) := by
  ext
  rw [gen_on]
  exact (Sp.map_comp σ.toRingEquiv.toRingHom a.toRingHom).symm

lemma sp_inj {A B : Type} [CommRing A] [CommRing B] {a b : A →+* B}
    (h : Sp.map a = Sp.map b) : a = b := by
  simpa using congrArg Sp.pre h

lemma mark_injective : Function.Injective (mark (k := k) (L := L) (Ω := Ω)) := by
  intro a b h
  have e : a.toRingHom = b.toRingHom := sp_inj (congrArg (·.hom) h)
  exact AlgHom.ext fun x => by exact DFunLike.congr_fun (F := L →+* Ω) e x

lemma mark_surjective : Function.Surjective (mark (k := k) (L := L) (Ω := Ω)) := by
  intro t
  let a : L →+* Ω := Sp.pre t.hom
  have e : a.comp (algebraMap k L) = algebraMap k Ω := sp_inj (by
    rw [Sp.map_comp, show Sp.map a = t.hom from Sp.map_pre _, ← pt_hom k Ω]
    exact t.fac)
  exact ⟨{ a with commutes' := DFunLike.congr_fun e }, OverPoint.Lift.ext (Sp.map_pre _)⟩

variable [Algebra.IsAlgebraic k Ω]

lemma transitive (u v : (site k).ptOver (chart k L) (pt k Ω)) :
    ∃ σ : Gal(Ω/k), (gen σ).on u = v := by
  obtain ⟨a,rfl⟩ := mark_surjective u
  obtain ⟨b,rfl⟩ := mark_surjective v
  let := a.toRingHom.toAlgebra
  have : IsScalarTower k L Ω := .of_algebraMap_eq fun x => (a.commutes x).symm
  have : IsAlgClosure k Ω := ⟨inferInstance, inferInstance⟩
  refine ⟨AlgEquiv.ofBijective (b.liftNormal Ω) (AlgHom.normal_bijective ..), ?_⟩
  rw [gen_mark]
  exact congrArg _ (AlgHom.ext (b.liftNormal_commutes Ω))

variable {U V : (site k).Obj} {A : (site k).pt → Type*}

omit [Algebra.IsAlgebraic k Ω] in
lemma lc_on (u : (site k).ptOver U (pt k Ω)) :
    IsLocallyConstant (fun σ : Gal(Ω/k) => (gen σ).on u) := by
  obtain ⟨F,_,_,_,v,i,rfl⟩ := chart_refine u
  obtain ⟨a,rfl⟩ := mark_surjective v
  have : FiniteDimensional k a.fieldRange :=
    Module.Finite.equiv a.equivFieldRange.toLinearEquiv
  refine (IsLocallyConstant.iff_exists_open _).mpr fun σ =>
    ⟨_, a.fieldRange.fixingSubgroup_isOpen.preimage
      (continuous_const (y := σ⁻¹) |>.mul continuous_id), ?_, fun τ hτ => ?_⟩
  · change _ * σ ∈ a.fieldRange.fixingSubgroup
    simp
  · rw [Site.Gen.nat, Site.Gen.nat, gen_mark, gen_mark]
    refine congrArg _ (congrArg _ (AlgHom.ext fun x => ?_))
    change τ (a x) = σ (a x)
    exact (σ.symm_apply_eq).mp ((a.fieldRange.mem_fixingSubgroup_iff (σ⁻¹ * τ)).mp hτ
      (a x) ⟨x,rfl⟩)

omit [Algebra.IsAlgebraic k Ω] in
theorem lc (a : Sheets A) (x : A (pt k Ω)) :
    IsLocallyConstant (fun σ : Gal(Ω/k) => (gen σ).act a x) := by
  obtain ⟨Z,u,s,hs,rfl⟩ := a.exists_good x
  simp_rw [Site.Gen.act_good _ hs]
  exact (lc_on u).comp _

/-! ### Coordinates and tuple criterion

In addition to Galois action at the chosen point, sections must
transport to every other geometric point. To impose this we choose
arbitrary generizations (automatically invertible) from the chosen
point to all the other points.
-/

section
omit [CharZero k]
omit [Algebra.IsAlgebraic k Ω]

lemma all_iso {p q : (site k).pt} (g : (site k).Gen p q) : g.IsIso :=
  g.isIso_iff_center.mpr (Subsingleton.elim ..)

variable (Ω) in
def path (p : (site k).pt) : (site k).Gen (pt k Ω) p := by
  classical
  exact if h : pt k Ω = p then .ofEq h
    else ((Site.Gen.nonempty_et _ _).mpr (by
      rw [show p.center = (pt k Ω).center from Subsingleton.elim ..])).some

@[simp] lemma path_self : path Ω (pt k Ω) = .id _ := by simp [path]

lemma path_surj {p : (site k).pt} (u : (site k).ptOver U p) :
    ∃ v, (path Ω p).on v = u :=
  (all_iso _ U).surjective u

/-- Compatibility with transport by Galois elements, and also
from the chosen point to all the other geometric points. -/
structure Tuple (ρ : Gal(Ω/k) → A (pt k Ω) → A (pt k Ω))
    (e : ∀ p, A (pt k Ω) ≃ A p) (s : (site k).Fam A U) : Prop where
  moves (σ u) : s _ ((gen σ).on u) = ρ σ (s _ u)
  along (p u) : s _ ((path Ω p).on u) = e p (s _ u)

variable {ρ : Gal(Ω/k) → A (pt k Ω) → A (pt k Ω)} {e : ∀ p, A (pt k Ω) ≃ A p}

lemma Tuple.res {s : (site k).Fam A U} (hs : Tuple ρ e s) (i : V ⟶ U) :
    Tuple ρ e (U := V) (fun p v => s p ((site k).map i p v)) where
  moves σ u := by rw [← Site.Gen.nat, hs.moves]
  along p u := by rw [← Site.Gen.nat, hs.along]

lemma Tuple.locality {s : (site k).Fam A U}
    (h : ∀ p (u : (site k).ptOver U p), ∃ (V : (site k).Obj)
      (v : (site k).ptOver V p) (i : V ⟶ U), (site k).map i p v = u ∧
      Tuple ρ e (U := V) (fun q w => s q ((site k).map i q w))) :
    Tuple ρ e s where
  moves σ u := by
    obtain ⟨V,v,i,rfl,hs⟩ := h _ u
    rw [Site.Gen.nat]
    exact hs.moves σ v
  along p u := by
    obtain ⟨V,v,i,rfl,hs⟩ := h _ u
    rw [Site.Gen.nat]
    exact hs.along p v

variable (Ω) in
def coord (a : Sheets A) (p) : A (pt k Ω) ≃ A p :=
  Equiv.ofBijective _ ((all_iso (path Ω p)).act_bijective a)

@[simp] lemma coord_self (a : Sheets A) : coord Ω a (pt k Ω) = Equiv.refl _ := by
  ext v
  change (path Ω (pt k Ω)).act a v = v
  rw [path_self, Site.Gen.id_act]

variable (Ω) in
lemma tuple_good (a : Sheets A) {s : (site k).Fam A U} (hs : a.Good s) :
    Tuple (fun σ => (gen σ).act a) (coord Ω a) s where
  moves σ u := ((gen σ).act_good hs u).symm
  along p u := ((path Ω p).act_good hs u).symm

end

variable {ρ : Gal(Ω/k) → A (pt k Ω) → A (pt k Ω)} {e : ∀ p, A (pt k Ω) ≃ A p}

lemma Tuple.all_eq {s t : (site k).Fam A (chart k L)} (hs : Tuple ρ e s)
    (ht : Tuple ρ e t) {p} (u) (h : s p u = t p u) (q v) : s q v = t q v := by
  obtain ⟨u,rfl⟩ := path_surj (Ω := Ω) u
  obtain ⟨v,rfl⟩ := path_surj (Ω := Ω) v
  obtain ⟨σ,rfl⟩ := transitive u v
  rw [hs.along, ht.along] at h
  rw [hs.along, ht.along, hs.moves, ht.moves, (e p).injective h]

lemma Tuple.local_eq {s t : (site k).Fam A U} (hs : Tuple ρ e s) (ht : Tuple ρ e t)
    {p} (u) (h : s p u = t p u) :
    ∃ (V : (site k).Obj) (v : (site k).ptOver V p) (i : V ⟶ U),
      (site k).map i p v = u ∧
      ∀ q w, s q ((site k).map i q w) = t q ((site k).map i q w) := by
  obtain ⟨F,_,_,_,v,i,rfl⟩ := chart_refine u
  exact ⟨_, v, i, rfl, (hs.res i).all_eq (ht.res i) v h⟩

variable (Ω) in
/-- The tuples are precisely the sections. -/
theorem good_iff (a : Sheets A) (s : (site k).Fam A U) :
    a.Good s ↔ Tuple (fun σ => (gen σ).act a) (coord Ω a) s := by
  refine ⟨tuple_good Ω _, fun hs => a.locality fun p u => ?_⟩
  obtain ⟨V,v,t,ht,h⟩ := a.exists_good (s p u)
  obtain ⟨W,w,i,j,rfl,rfl⟩ := (site k).refine_pair u v
  obtain ⟨Z,z,l,rfl,hl⟩ := ((tuple_good Ω _ ht).res j).local_eq (hs.res i) w h
  exact ⟨Z,z,l ≫ i, (site k).map_comp ..,
    (a.res l (a.res j ht)).congr fun q x => by rw [Site.map_comp]; exact hl q x⟩

/-! ### Sections and Hom -/

theorem sections (a : Sheets A) (x : A (pt k Ω)) :
    (∀ σ, (gen σ).act a x = x) ↔ ∃! s : a.Sections, s (pt k Ω) () = x := by
  constructor
  · intro hx
    let s := fun p => coord Ω a p x
    have val : s (pt k Ω) = x := congrArg (fun u : _ ≃ _ => u x) (coord_self a)
    have hs : a.Global s := fun _ => (good_iff Ω _ _).mpr
      ⟨fun σ _ => by rw [val, hx], fun p _ => by rw [val]⟩
    refine ⟨a.mkGlobal _ hs, val, fun t ht => ?_⟩
    ext p
    change _ = coord Ω a p x
    change t _ () = x at ht
    rw [← ht]
    exact ((path Ω p).act_global t.isGlobal).symm
  · rintro ⟨s, h, -⟩ σ
    change _ = x at h
    subst x
    exact (gen σ).act_global s.isGlobal

section

omit [CharZero k] [Algebra.IsAlgebraic k Ω]

variable {B : (site k).pt → Type*} (a : Sheets A) (b : Sheets B)

lemma coord_natural {f} (hf : a.Map b f) (p) (x : A (pt k Ω)) :
    coord Ω b p (f _ x) = f _ (coord Ω a p x) :=
  (path Ω p).act_map hf x

lemma eq {f g} (hf : a.Map b f) (hg : a.Map b g)
    (h : f (pt k Ω) = g (pt k Ω)) (p y) : f p y = g p y := by
  obtain ⟨x,rfl⟩ := (coord Ω a p).surjective y
  rw [← coord_natural a b hf, ← coord_natural a b hg, h]

lemma bijective {f} (hf : a.Map b f) (h : Function.Bijective (f (pt k Ω))) (p) :
    Function.Bijective (f p) := by
  refine (Function.Bijective.of_comp_iff _ (coord Ω a p).bijective).mp ?_
  rw [← show coord Ω b p ∘ f (pt k Ω) = f p ∘ coord Ω a p from
    funext (coord_natural a b hf p)]
  exact (coord Ω b p).bijective.comp h

variable (Ω) in
def pathAdd (M : AbSh (site k)) (p) :
    M.stalk (pt k Ω) ≃+ M.stalk p :=
  AddEquiv.ofBijective ((path Ω p).actAdd M.sheets) (coord Ω M.sheets p).bijective

end

theorem hom (M : AbSh (site k)) (N : AbSh (site k))
    (f : M.stalk (pt k Ω) →+ N.stalk (pt k Ω)) :
    (∀ σ x, f ((gen σ).act M.sheets x) = (gen σ).act N.sheets (f x)) ↔
      ∃! u : M.Hom N, u.app (pt k Ω) = f := by
  constructor
  · intro hf
    let g := fun p => (pathAdd Ω N p).toAddMonoidHom.comp
      (f.comp (pathAdd Ω M p).symm.toAddMonoidHom)
    have nat (p x) : g p (coord Ω M.sheets p x) = coord Ω N.sheets p (f x) := by
      change (pathAdd Ω N p) (f ((pathAdd Ω M p).symm ((pathAdd Ω M p) x))) = _
      rw [AddEquiv.symm_apply_apply]; rfl
    have val : g (pt k Ω) = f := AddMonoidHom.ext fun x => by
      have := nat (pt k Ω) x
      rw [coord_self, coord_self] at this
      exact this

    have good : M.sheets.Map N.sheets (fun p => g p) := by
      intro U s hs
      rw [good_iff Ω] at hs ⊢
      exact ⟨fun σ x => by beta_reduce; rw [hs.moves, val, hf],
        fun p x => by beta_reduce; rw [hs.along, val, nat]⟩
    exact ⟨⟨g,good⟩, val, fun v hv => AbSh.Hom.ext (funext fun p =>
      AddMonoidHom.ext (eq (Ω := Ω) _ _ v.map good (congrArg _ (hv.trans val.symm)) p))⟩
  · rintro ⟨u,h,-⟩ σ x
    change _ = f at h
    subst f
    exact ((gen σ).act_map u.map x).symm

/-! ### Constructing a sheaf from a discrete continuous module -/

omit [Algebra.IsAlgebraic k Ω] in
lemma krull_chart {T : Set Gal(Ω/k)} (h : T ∈ 𝓝 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (u : (site k).ptOver (chart k L) (pt k Ω)),
      ∀ σ, (gen σ).on u = u → σ ∈ T := by
  obtain ⟨E,_,hE⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  refine ⟨E, inferInstance, inferInstance, inferInstance, mark E.val, fun σ e =>
    hE ((E.mem_fixingSubgroup_iff σ).mpr fun x hx => ?_)⟩
  rw [gen_mark] at e
  exact (DFunLike.congr_fun (mark_injective e) (⟨x,hx⟩ : E))

universe v
variable {D : Type v} [AddCommGroup D] (act : Gal(Ω/k) →* AddMonoid.End D)

lemma exists_tuple (h : ∀ x, IsLocallyConstant (fun σ => act σ x))
    (p : (site k).pt) (x : D) :
    ∃ (U : (site k).Obj) (u : (site k).ptOver U p) (s : (site k).Fam (fun _ => D) U),
      Tuple (fun σ => act σ) (fun _ => .refl _) s ∧ s p u = x := by
  obtain ⟨T,o,m,hT⟩ := (IsLocallyConstant.iff_exists_open _).mp (h x) 1
  obtain ⟨F,_,_,_,u,hfix⟩ := krull_chart (o.mem_nhds m)
  have heq (σ τ : Gal(Ω/k)) (e : (gen σ).on u = (gen τ).on u) :
      act σ x = act τ x := by

    have hm := hT _ (hfix (τ⁻¹ * σ) (by
      rw [gen_mul, Site.Gen.comp_on, e, ← Site.Gen.comp_on, ← gen_mul,
        inv_mul_cancel, gen_one, Site.Gen.id_on]))
    rw [← mul_inv_cancel_left τ σ, map_mul]
    change act τ (act _ _) = _
    rw [hm, map_one]
    rfl
  let U := chart k F
  have ex (q) (v : (site k).ptOver U q) :
      ∃ σ : Gal(Ω/k), (path Ω q).on ((gen σ).on u) = v := by
    obtain ⟨w,rfl⟩ := path_surj (Ω := Ω) v
    obtain ⟨σ,rfl⟩ := transitive u w
    exact ⟨σ,rfl⟩
  let s := fun q v => act (ex q v).choose x
  have along (q σ) : s q ((path Ω q).on ((gen σ).on u)) = act σ x :=
    heq _ _ ((all_iso (path Ω q) U).injective (ex q _).choose_spec)
  have self (σ) : s (pt k Ω) ((gen σ).on u) = act σ x := by
    have := along (pt k Ω) σ
    rw [path_self, Site.Gen.id_on] at this
    exact this
  refine ⟨U, (path Ω p).on ((gen 1).on u), s, ⟨?_,?_⟩, (along p 1).trans (by rw [map_one]; rfl)⟩
  · intro σ v
    obtain ⟨τ,rfl⟩ := transitive u v
    rw [← Site.Gen.comp_on, ← gen_mul, self, self, map_mul]
    rfl
  · intro q v
    obtain ⟨σ,rfl⟩ := transitive u v
    rw [along, self]
    rfl

/-- Essential surjectivity. -/
theorem realize (h : ∀ x, IsLocallyConstant (fun σ => act σ x)) :
    ∃ (M : AbSh.{1,v} (site k)) (e : M.stalk (pt k Ω) ≃+ D),
      ∀ σ x, e ((gen σ).act M.sheets x) = act σ (e x) := by
  let a : Sheets (S := site k) (fun _ => D) := {
    Good := Tuple (fun σ => act σ) (fun _ => .refl _)
    res i _ hs := hs.res i
    locality := Tuple.locality
    exists_good := exists_tuple act h _
    local_eq := Tuple.local_eq
  }
  have ha : a.Additive := by
    refine ⟨fun _ => ⟨fun _ _ => (map_zero _).symm, fun _ _ => rfl⟩,
      fun _ _ _ hs ht => ⟨?_,?_⟩, fun _ _ hs => ⟨?_,?_⟩⟩
    · exact fun σ _ => by rw [Tuple.moves hs, Tuple.moves ht, map_add]
    · exact fun _ _ => by rw [Tuple.along hs, Tuple.along ht]; rfl
    · exact fun σ _ => by rw [Tuple.moves hs, map_neg]
    · exact fun _ _ => by rw [Tuple.along hs]; rfl
  let M : AbSh (site k) := ⟨fun _ => .of D, a, ha⟩
  refine ⟨M, .refl _, fun σ x => ?_⟩
  change (gen σ).act a x = act σ x
  obtain ⟨U,u,s,hs,e⟩ := a.exists_good (p := pt k Ω) x
  subst x
  exact ((gen σ).act_good hs u).trans (Tuple.moves hs σ u)

/-! ### Descent squares for cochains

Suppose we have an arrow α from a complex of sheaves on Spec k
to one on Spec Ω; and an arrow β on the latter complex over σ.
Giving actual descent compatibility (β α = α) is precisely the
commutation square on the fibre at Ω. In this square, the action
of β on the fibre is β evaluated there precomposed with transport.
-/

omit [CharZero k] [Algebra.IsAlgebraic k Ω]

omit [Algebra k Ω] [IsAlgClosed Ω] in
lemma eq_arrow_iff {M : CxSh (site k)} {N : CxSh (site Ω)}
    (u v : M.Arrow N) (b : u.base = v.base)
    (p : (site Ω).pt) {r}
    (g : (site k).Gen r (u.base p)) (g' : (site k).Gen r (v.base p))
    (eq : g.cast rfl (congrArg (fun f => f.pt p) b) = g') :
    u = v ↔ (u.app p).comp (g.actCx M) = (v.app p).comp (g'.actCx M) := by
  obtain ⟨u,f,hf⟩ := u
  obtain ⟨v,j,hj⟩ := v
  change u = v at b
  subst v g'
  change _ ↔ (f p).comp (g.actCx M) = (j p).comp (g.actCx M)
  constructor
  · rintro ⟨⟩; rfl
  · intro h
    have e (i x) : (f p).f i x = (j p).f i x := by
      obtain ⟨x,rfl⟩ := ((all_iso g).act_bijective (M.sheets i)).surjective x
      exact congrArg (fun v : M.stalk r ⟶ₖ N.stalk p => v.f i x) h

    have ee : f = j := by
      funext q
      refine Cx.Hom.ext fun i x => ?_
      obtain ⟨t⟩ : Nonempty ((site Ω).Gen p q) :=
        (Site.Gen.nonempty_et _ _).mpr (by
          rw [show p.center = q.center from Subsingleton.elim ..])
      obtain ⟨x,rfl⟩ := ((all_iso t).act_bijective
        (u.pullSheets (M.sheets i))).surjective x
      exact (t.act_map (hf i) x).symm.trans ((congrArg _ (e i x)).trans
        (t.act_map (hj i) x))
    subst j; rfl

variable (σ : Gal(Ω/k))

abbrev shift := EtSite.map (sp σ)

omit [IsAlgClosed Ω] in
lemma base_shift : (base k Ω).comp (shift σ) = base k Ω :=
  (EtSite.map_comp ..).symm.trans (congrArg _ (sp_over σ))

def move : (site Ω).Gen (closedPt Ω) (shift σ (closedPt Ω)) :=
  .ofField (sp (Ω := Ω) σ) ((Category.comp_id _).trans (Category.id_comp _).symm)

lemma cast_push_move :
    ((move σ).push (base k Ω)).cast rfl
      (congrArg (fun f => f.pt (closedPt Ω)) (base_shift σ)) = gen σ := by
  have aux (g : Sp Ω ⟶ Sp k)
      (e : sp σ ≫ (pt k Ω).hom = g)
      (h : g = (pt k Ω).hom) :
      (Site.Gen.ofField (x := pt k Ω) (y := Scheme.GeomPt.of g) (sp σ) e).cast
        rfl (congrArg Scheme.GeomPt.of h) = gen σ := by
    subst h; rfl
  unfold move base
  rw [Site.Gen.ofField_push]
  exact aux _ _ (show (𝟙 _ ≫ sp σ) ≫ Sp.map (algebraMap k Ω) = _
    from (Category.assoc ..).trans (congrArg _ (sp_over σ)))

/-- Descent compatibility tested at the geometric point. -/
lemma compat_iff {M : CxSh (site k)} {N : CxSh (site Ω)}
    (α : ((base k Ω).pullCx M).Hom N) (β : ((shift σ).pullCx N).Hom N) :
    (CxSh.Arrow.ofHom _ β).comp (.ofHom _ α) = .ofHom _ α ↔
      (β.app (closedPt Ω)).comp (((move σ).actCx N).comp (α.app (closedPt Ω))) =
        (α.app (closedPt Ω)).comp ((gen σ).actCx M) := by
  rw [eq_arrow_iff _ _ (base_shift σ) _ _ _ (cast_push_move σ)]
  have h := congrArg (fun v : M.stalk (pt k Ω) ⟶ₖ N.stalk (shift σ (closedPt Ω)) =>
      (β.app (closedPt Ω)).comp v)
    ((move σ).actCx_arrow (.ofHom (base k Ω) α))
  exact ⟨fun e => h.trans e, fun e => h.symm.trans e⟩

/-! ### Trivialization over the algebraic closure -/

def pathClosed (p q : (site Ω).pt) : (site Ω).Gen p q :=
  .strict p q (isStrictCenter_field _)

lemma pathClosed_id (p : (site Ω).pt) : pathClosed p p = .id _ :=
  (Site.Gen.subsingleton_of_strict (isStrictCenter_field _)).allEq ..

lemma to_const_map {F : (site Ω).pt → Type*} (a : Sheets F)
    {Y : Type*} (p : (site Ω).pt) (f : F p → Y) :
    a.Map (Sheets.const _ Y) (fun q x => f ((pathClosed q p).act a x)) := by
  intro U s hs
  refine (Sheets.const _ Y).locality fun q u => ?_
  obtain ⟨t,h⟩ := (EtSite.eval_bijective_of_strict a
    (isStrictCenter_field q.center)).surjective (s q u)
  obtain ⟨V,v,i,e,w⟩ := a.local_eq (t.isGlobal U) hs u h
  refine ⟨V,v,i,e, (Sheets.global_const _ (f (t p ())) V).congr fun r z => ?_⟩
  exact congrArg _ (((pathClosed r p).act_global t.isGlobal).symm.trans
    (congrArg _ (w r z)))

def toConst {M : CxSh (site Ω)} {K : Cx} (p : (site Ω).pt)
    (f : M.stalk p ⟶ₖ K) : M.Hom (.const _ K) where
  app q := f.comp ((pathClosed q p).actCx M)
  map i := to_const_map (M.sheets i) p (f.f i)

lemma toConst_self {M : CxSh (site Ω)} {K : Cx} (p : (site Ω).pt)
    (f : M.stalk p ⟶ₖ K) :
    ((toConst p f).app p : M.stalk p ⟶ₖ K) = f := by
  change f.comp ((pathClosed p p).actCx M) = f
  rw [pathClosed_id, Site.Gen.id_actCx, Cx.Hom.comp_id]

lemma toConst_bijective {M : CxSh (site Ω)} {K : Cx} (p : (site Ω).pt)
    (f : M.stalk p ⟶ₖ K) (q : (site Ω).pt) (i)
    (hf : Function.Bijective (f.f i)) :
    Function.Bijective (((toConst p f).app q).f i) :=
  hf.comp ((all_iso (pathClosed q p)).act_bijective (M.sheets i))

end

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge
