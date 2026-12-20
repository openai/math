module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Et.Chart
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Edge

/-!
# The sheaf complex behind sections with support

We will use a local calculation to prove purity. To this end, on X
with closed S, we construct `complex R S` on X's étale site: the
supported subcomplex of Godement(R). Its sections on each étale U
are termwise acyclic to compute hypercohomology; and they are
isomorphic to exactly `EtaleSupport.cochain R` for the pullback support on
U. We also prove excision using this identification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}}

namespace Sheaf

abbrev Slice (X : Scheme.{0}) := Sh.{_,0} (EtSite X)

section

variable (A : AbSh.{_,1} (EtSite X)) (S : Set X)

def supported (p : X.GeomPt) : AddSubgroup (A.stalk p) where
  carrier := {x | ∃ (U : Slice X) (s : A.SectionsOn U)
    (_ : ∀ q : X.GeomPt, q.center ∉ S → ∀ u, s q u = 0) (u : U p), s p u = x}
  zero_mem' := ⟨.const _ Unit, 0, fun _ _ _ => rfl, (), rfl⟩
  add_mem' := by
    rintro _ _ ⟨U,s,hs,u,rfl⟩ ⟨V,t,ht,v,rfl⟩
    let W : Slice X := ⟨_,U.sheets.prod V.sheets⟩
    let i : W.Hom U := ⟨_,U.sheets.map_fst _⟩
    let j : W.Hom V := ⟨_,U.sheets.map_snd _⟩
    refine ⟨W, A.res i s + A.res j t, fun q h w => ?_, (u,v), rfl⟩
    change s q w.1 + t q w.2 = 0
    rw [hs q h, ht q h, add_zero]
  neg_mem' := by
    rintro _ ⟨U,s,hs,u,rfl⟩
    refine ⟨U,-s,fun q h v => ?_,u,rfl⟩
    change -(s q v) = 0
    rw [hs q h, neg_zero]

lemma isOpenSub : A.IsOpenSub (supported A S) :=
  Sheets.open_exists fun _ => Sheets.open_exists fun s =>
    Sheets.open_exists fun _ => s.map.open_range

lemma outside (p : X.GeomPt) (hp : p.center ∉ S) {x} (hx : x ∈ supported A S p) :
    x = 0 := by
  obtain ⟨U,s,hs,u,rfl⟩ := hx
  exact hs p hp u

lemma map {B} (f : A.Hom B) (p) {x} (hx : x ∈ supported A S p) :
    f.app p x ∈ supported B S p := by
  obtain ⟨U,s,hs,u,rfl⟩ := hx
  exact ⟨U, f.onSection U s, fun q h w => show f.app q (s q w) = 0 from
    (congrArg _ (hs q h w)).trans (map_zero _), u, rfl⟩

abbrev sub := A.sub _ (isOpenSub A S)

lemma subsingleton (p : X.GeomPt) (hp : p.center ∉ S) :
    Subsingleton ((sub A S).stalk p) :=
  ⟨fun x y => Subtype.ext ((outside A S p hp x.2).trans (outside A S p hp y.2).symm)⟩

lemma extend (p : X.GeomPt) (x : A.stalk p) :
    ∃ (U : Slice X) (s : A.SectionsOn U) (u : U p), s p u = x := by
  obtain ⟨U,u,s,hs,h⟩ := A.sheets.exists_good x
  exact ⟨(EtSite X).yon U, ⟨s, hs.map⟩, u, h⟩

lemma sky_subsingleton (p : X.GeomPt) (V : Slice X) (v : V p)
    (h : ∀ q, V q → Subsingleton (A.stalk q)) :
    Subsingleton (A.sky.stalk p) := by
  have zero (x : A.sky.stalk p) : x = 0 := by
    obtain ⟨U,s,u,rfl⟩ := extend _ p x
    let W : Slice X := ⟨_,U.sheets.prod V.sheets⟩
    let i : W.Hom U := ⟨_,U.sheets.map_fst _⟩
    have e : A.sky.res i s = 0 :=
      (A.extractSky_bijective W).1 (funext fun q => funext fun w => (h q w.2).elim _ _)
    exact congrArg (fun t => t p (u,v)) e
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

lemma sky_sub (hS : IsClosed S) (p : X.GeomPt) (hp : p.center ∉ S) :
    Subsingleton ((sub A S).sky.stalk p) := by
  let V : X.Opens := ⟨Sᶜ,hS.isOpen_compl⟩
  have r : Set.range V.ι = Sᶜ := by rw [Scheme.Opens.range_ι]; rfl
  apply sky_subsingleton _ p ((EtSite X).yon (Scheme.EtChart.of V.ι))
    ((p.nonempty_lift_iff _).mpr (r.ge hp)).some
  intro q y
  exact subsingleton A S q (r.le ((q.nonempty_lift_iff _).mp ⟨y⟩))

lemma skySplit (hS : IsClosed S) (ha : A.SkySplit) :
    (sub A S).SkySplit := by
  obtain ⟨r,hr⟩ := ha
  let i := A.subtype _ (isOpenSub A S)
  let f := r.comp i.sky
  have e : f.comp (sub A S).coact = i := by
    unfold f; rw [AbSh.Hom.comp_assoc, ← i.coact, ← AbSh.Hom.comp_assoc, hr]; rfl
  have h (p x) : f.app p x ∈ supported A S p := by
    apply map _ _ f
    obtain ⟨U,t,u,rfl⟩ := extend _ p x
    exact ⟨U,t,fun q h _ => (sky_sub A S hS q h).elim _ _,u,rfl⟩
  refine ⟨f.liftSub _ h, ?_⟩
  ext p x
  exact Subtype.ext (congrArg (fun t => t.app p x) e)

end

section

variable (A : CxSh.{_,1} (EtSite X)) (S : Set X)

def supportedCx : A.Subcomplex where
  stalk p := {
    obj i := supported (A.term i) S p
    d_mem h _ := map _ _ (A.d h) _ }
  isOpen _ := isOpenSub _ _

variable (U : Slice X) (i : ℤ)

lemma inj : Function.Injective (((supportedCx A S).ι.onSection U).f i) :=
  fun _ _ h => CxSh.section_ext fun p u =>
    Subtype.ext (congrArg (fun x => (A.sectionEval U p u).f i x) h)

lemma image (x : (A.sectionCx U).E i) :
    x ∈ Set.range (((supportedCx A S).ι.onSection U).f i) ↔
      ∀ p : X.GeomPt, p.center ∉ S → ∀ u, (A.sectionEval U p u).f i x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ p hp u
    exact outside _ S p hp (((supportedCx A S).cx.sectionEval U p u).f i y).2
  · intro h
    change (A.term i).SectionsOn U at x
    let y (p : X.GeomPt) (u : U p) : (sub (A.term i) S).stalk p :=
      ⟨x p u, U, x, h, u, rfl⟩
    have m : U.sheets.Map (sub (A.term i) S).sheets y :=
      fun _ _ hs => (AbSh.sub_good _ _ _).mpr (x.map hs)
    exact ⟨⟨y,m⟩,rfl⟩

end

end Sheaf

open Function (Injective Surjective Bijective)

variable (R : Type) [CommRing R] (S : Set X)

abbrev ambient := (Et.coeff R X).god

def subcomplex : (ambient (X := X) R).Subcomplex :=
  Sheaf.supportedCx (ambient R) S

/-- The supported subcomplex of the Godement resolution, on the étale
site. -/
abbrev complex := (subcomplex R S).cx

lemma bounded : (complex R S).BoundedBelow :=
  (subcomplex R S).boundedBelow_cx (Et.coeff_isGE _ _).boundedBelow.god

lemma skySplit (hS : IsClosed S) (i : ℤ) : ((complex R S).term i).SkySplit :=
  Sheaf.skySplit _ S hS ((Et.coeff R X).skySplit_god i)

lemma outside (p : X.GeomPt) (hp : p.center ∉ S) (i) :
    Subsingleton (((complex R S).stalk p).E i) :=
  Sheaf.subsingleton ((ambient R).term i) S p hp

def toGlobal : (complex R S).globalCx ⟶ₖ cochain R S :=
  (obj _ _).lift ((subcomplex R S).ι.onSection _) fun i x p hp =>
    (Sheaf.image _ _ (.const _ Unit) i _).mp ⟨x,rfl⟩ p hp ()

lemma bij_toGlobal (i) : Bijective ((toGlobal R S).f i) := by
  refine ⟨fun x y h => Sheaf.inj _ _ (.const _ Unit) i
    (congrArg (obj _ _).val h), fun x => ?_⟩
  obtain ⟨y,hy⟩ := (Sheaf.image (ambient R) S (.const _ Unit) i x.val).mpr
    (fun p hp _ => x.2 p hp)
  exact ⟨y,Subtype.ext hy⟩

section

variable (f : Y ⟶ X) [Etale f]

abbrev dom := (EtSite X).yon (Scheme.EtChart.of f)

abbrev arrow : (Et.coeff R X).Arrow (Et.coeff R Y) :=
  .const (EtSite.map f) (.id _)

def baseRead : (ambient R).sectionCx (dom f) ⟶ₖ Et.cochain R Y :=
  Et.Chart.asChart R (.of f)

lemma bij_baseRead (i) : Bijective ((baseRead R f).f i) :=
  CxSh.Arrow.IsPull.onCochains_of_slice (u := arrow R f)
    (fun _ _ => Function.bijective_id) (EtSite.isSlice_tautPiece f) i

lemma supported_baseRead (i) (x : ((ambient R).sectionCx (dom f)).E i) :
    (baseRead R f).f i x ∈ obj R (f ⁻¹' S) i ↔
      x ∈ Set.range (((subcomplex R S).ι.onSection (dom f)).f i) := by
  refine Iff.trans ?_ (Sheaf.image (ambient R) S (dom f) i x).symm
  have loc (q : Y.GeomPt) :
      (((Et.coeff R Y).god.constCounit.app q).f i ((baseRead R f).f i x) = 0) ↔
        ((ambient R).sectionEval (dom f) ((EtSite.map f) q)
          ((EtSite.tautPiece f).app q ())).f i x = 0 := by
    have a : (arrow R f).IsPull := fun _ _ => Function.bijective_id
    exact map_eq_zero_iff (((arrow R f).god.app q).f i) (a.god_etale f rfl q i).1
  refine ⟨?_,fun h q hp => (loc q).mpr (h ((EtSite.map f) q) hp _)⟩
  intro h p hp u
  obtain ⟨⟨q,⟨⟩⟩,hq⟩ := (EtSite.isSlice_tautPiece f).bijective.2 ⟨p,u⟩
  change (⟨_,_⟩ : Σ p, dom f p) = _ at hq
  cases hq
  exact (loc q).mp (h q hp)

variable {T : Set Y}

def read (h : f ⁻¹' S ⊆ T) : (complex R S).sectionCx (dom f) ⟶ₖ cochain R T :=
  (obj _ _).lift ((baseRead R f).comp ((subcomplex R S).ι.onSection (dom f)))
    fun i x p hp => (supported_baseRead R S f i _).mpr ⟨x,rfl⟩ p (fun e => hp (h e))

lemma bij_read (h : f ⁻¹' S = T) (i) :
    Bijective ((read R S f h.le).f i) := by
  subst T
  constructor
  · exact fun x y e => Sheaf.inj _ S (dom f) i ((bij_baseRead R f i).1
      (congrArg (obj _ _).val e))
  · intro x
    obtain ⟨y,hy⟩ := (bij_baseRead R f i).2 x.val
    obtain ⟨z,rfl⟩ := (supported_baseRead R S f i y).mp (hy.symm ▸ x.2)
    exact ⟨z,Subtype.ext hy⟩

lemma read_global (h : f ⁻¹' S ⊆ T) :
    (read R S f h).comp ((complex R S).res (dom f).toUnit) =
      (pullCx R f h).comp (toGlobal R S) :=
  rfl

end

lemma read_res {U V : X.EtChart} (g : U ⟶ V)
    {TU : Set U.left} {TV : Set V.left} (hu : U.hom ⁻¹' S ⊆ TU)
    (hv : V.hom ⁻¹' S ⊆ TV) (hg : g.left ⁻¹' TV ⊆ TU) :
    (read R S U.hom hu).comp ((complex R S).res ((EtSite X).yonMap g)) =
      (pullCx R g.left hg).comp (read R S V.hom hv) :=
  (obj _ _).ι_cancel (congrArg (fun h =>
    h.comp ((subcomplex R S).ι.onSection (dom V.hom))) (Et.Chart.res_eq R g))

/-! ### Excision, partitions and localization -/

private lemma simultaneous_surj (A : AbSh.{_,1} (EtSite X)) (ha : A.SkySplit)
    {ι : Type} (U : ι → Sheaf.Slice X)
    (h : ∀ p, Subsingleton (A.stalk p) ∨ Subsingleton (Σ i, U i p)) :
    Surjective (fun x => fun i => A.res (U i).toUnit x) := by
  classical
  intro y
  have (p : X.GeomPt) : ∃ z : A.stalk p, ∀ i u, z = y i p u := by
    rcases h p with h₀ | h₁
    · exact ⟨0, fun _ _ => h₀.elim _ _⟩
    · let b (s : Σ i, U i p) := y s.1 p s.2
      by_cases e : Nonempty (Σ i, U i p)
      · obtain ⟨s⟩ := e
        exact ⟨b s, fun i u => congrArg b (h₁.elim s ⟨i,u⟩)⟩
      · exact ⟨0, fun i u => (e ⟨⟨i,u⟩⟩).elim⟩
  choose z hz using this
  obtain ⟨r,hr⟩ := ha
  obtain ⟨w,hw⟩ := A.extract_bijective.2 z
  refine ⟨r.onSection _ w, funext fun i => ?_⟩
  have e : A.sky.res (U i).toUnit w = A.coact.onSection _ (y i) := by
    apply (A.extractSky_bijective _).1
    rw [A.extractSky_coact]
    exact funext fun p => funext fun u => (congrFun hw p).trans (hz p i u)
  change r.onSection _ (A.sky.res (U i).toUnit w) = _
  rw [e, ← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_onSection, hr]
  rfl

section

variable {ι : Type} {U : ι → Scheme.{0}} (f : ∀ a, U a ⟶ X) [∀ a, Etale (f a)]
  {T : ∀ a, Set (U a)} (hT : ∀ a, (f a) ⁻¹' S = T a)
  (uniq : ∀ p : X.GeomPt, p.center ∈ S → Subsingleton (Σ a, p.Lift (f a)))
include uniq

lemma surjective_restrict (hS : IsClosed S) (i) :
    Surjective (fun x => fun a => (pullCx R (f a) (hT a).le).f i x) := by
  intro x
  choose y hy using fun a => (bij_read R S (f a) (hT a) i).2 (x a)
  have h : ∀ p : X.GeomPt,
      Subsingleton (((complex R S).term i).stalk p) ∨ Subsingleton (Σ a, dom (f a) p) := by
    intro p
    by_cases hp : p.center ∈ S
    · exact Or.inr (uniq p hp)
    · exact Or.inl (outside R S p hp i)
  obtain ⟨z,hz⟩ := simultaneous_surj _ (skySplit R S hS i) (fun a => dom (f a)) h y
  refine ⟨(toGlobal R S).f i z, funext fun a => ?_⟩
  exact (congrArg ((read R S (f a) (hT a).le).f i) (congrFun hz a)).trans (hy a)

lemma partition (hS : IsClosed S) (cov : ∀ x ∈ S, ∃ a, x ∈ Set.range (f a)) (i) :
    Bijective (fun x : H R S i => fun a => pull (f a) (hT a).le x) := by
  let g := fun a => pullCx R (f a) (hT a).le
  have q : (Cx.pi.lift g).Qiso := by
    refine Cx.Hom.qiso_of_bijective _ fun j =>
      ⟨?_,surjective_restrict R S f hT uniq hS j⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (obj _ _).val_injective
    rw [map_zero]
    refine CxSh.section_ext fun p _ => ?_
    rw [map_zero]
    change ((ambient R).constCounit.app p).f _ x.val = _
    by_cases hp : (show X.GeomPt from p).center ∈ S
    · obtain ⟨a, ha⟩ := cov _ hp
      have z : (Et.pull R (f a)).f j x.val = 0 :=
        congrArg (fun y => (obj R (T a)).val (Cx.pi.eval a y)) hx
      exact CxSh.vanishes_etale_rg (f a) (arrow R (f a)) rfl
        (fun _ _ => Function.bijective_id) z p ha
    · exact x.2 p hp
  have w : _ = _ := funext fun (x : H R S i) => funext fun a =>
    (Cx.pi.HEquiv_apply ((Cx.pi.lift g).H i x) a).trans (Cx.pi.π_lift_H ..)
  exact w ▸ (Cx.pi.HEquiv _ _).bijective.comp (q i)

end

section

variable (f : Y ⟶ X) [Etale f] {T : Set Y}
  (hS : IsClosed S)
  (uniq : ∀ p : X.GeomPt, p.center ∈ S → Subsingleton (p.Lift f))
include hS uniq

omit hS [Etale f] in
private lemma uniq_unit (p : X.GeomPt) (hp : p.center ∈ S) :
    Subsingleton (Σ _ : Unit, p.Lift f) := by
  constructor
  rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩
  rw [(uniq p hp).elim x y]

lemma excise (cov : S ⊆ Set.range f) (h : f ⁻¹' S = T) (i : ℤ) :
    Bijective (fun x : H R S i => pull f h.le x) := by
  have b := partition R S (fun _ : Unit => f) (fun _ => h)
    (uniq_unit S f uniq) hS (fun _ hx => ⟨(),cov hx⟩) i
  constructor
  · exact fun _ _ e => b.1 (funext fun _ => e)
  · intro y
    obtain ⟨x,hx⟩ := b.2 (fun _ => y)
    exact ⟨x,congrFun hx ()⟩

variable {D : Set X}

lemma localization (d : D ⊆ S) (dd : S \ Set.range f = D) (h : f ⁻¹' S = T) :
    Cx.ShortExact (pullCx R (𝟙 X) (T := D) d) (pullCx R f h.le) where
  inj i := by
    intro x y e
    have t : (Et.pull R (𝟙 X)).f i x.val = (Et.pull R (𝟙 X)).f i y.val :=
      congrArg (obj R S).val e
    rw [Et.pull_id] at t
    exact Subtype.ext t
  exact i x := by
    constructor
    · intro e
      have v := CxSh.vanishes_etale_rg f (arrow R f) rfl
        (fun _ _ => Function.bijective_id)
        (show (Et.pull R f).f i x.val = 0 from congrArg (obj R T).val e)
      have m : x.val ∈ obj R D i := by
        intro p hp
        by_cases hs : p.center ∈ S
        · exact v p (by_contradiction (fun nh => hp (dd.le ⟨hs,nh⟩)))
        · exact x.2 p hs
      refine ⟨⟨_,m⟩,Subtype.ext ?_⟩
      change (Et.pull R (𝟙 X)).f i x.val = _
      rw [Et.pull_id]; rfl
    · rintro ⟨y,rfl⟩
      apply Subtype.ext
      change (Et.pull R f).f i ((Et.pull R (𝟙 X)).f i y.val) = 0
      rw [Et.pull_id, Cx.Hom.id_f, AddMonoidHom.id_apply]
      exact pull_zero_of_mem R f (fun _ hx hd => (dd.ge hd).2 hx) y.2
  surj i y := by
    obtain ⟨x,e⟩ := surjective_restrict R S (fun _ : Unit => f)
      (fun _ => h) (uniq_unit S f uniq) hS i (fun _ => y)
    exact ⟨x,congrFun e ()⟩

end

/-! ### Cohomology sheaf -/

variable (i : ℤ)

/-- The cohomology sheaf with support. -/
abbrev localSheaf := (complex R S).H i

def globalEquiv : (complex R S).globalCx.H i ≃+ H R S i :=
  AddEquiv.ofBijective _ ((toGlobal R S).qiso_of_bijective (bij_toGlobal R S) i)

def chartEquiv (f : Y ⟶ X) [Etale f] {T : Set Y} (h : f ⁻¹' S = T) :
    ((complex R S).sectionCx (dom f)).H i ≃+ H R T i :=
  AddEquiv.ofBijective _ ((read R S f h.le).qiso_of_bijective (bij_read R S f h) i)

def edge : H R S i →+ (localSheaf R S i).Sections :=
  ((complex R S).toH _ i).comp (globalEquiv R S i).symm.toAddMonoidHom

def edgeOn (f : Y ⟶ X) [Etale f] {T : Set Y} (h : f ⁻¹' S = T) :
    H R T i →+ (localSheaf R S i).SectionsOn (dom f) :=
  ((complex R S).toH _ i).comp (chartEquiv R S i f h).symm.toAddMonoidHom

section

variable {R S i}

lemma edge_globalEquiv (x : (complex R S).globalCx.H i) :
    edge R S i (globalEquiv R S i x) = (complex R S).toH _ i x := by
  exact congrArg ((complex R S).toH _ i) ((globalEquiv R S i).symm_apply_apply x)

lemma edgeOn_chartEquiv (f : Y ⟶ X) [Etale f] {T : Set Y} (h : f ⁻¹' S = T)
    (x : ((complex R S).sectionCx (dom f)).H i) :
    edgeOn R S i f h (chartEquiv R S i f h x) = (complex R S).toH _ i x := by
  simp [edgeOn]

private lemma square {A B C D : Cx.{1}} (f : A ⟶ₖ B) (g : C ⟶ₖ D)
    (p : A ⟶ₖ C) (q : B ⟶ₖ D)
    (h : g.comp p = q.comp f) (x : A.H i) :
    q.H i (f.H i x) = g.H i (p.H i x) := by
  simpa [Cx.Hom.comp_H] using congrArg (fun a => a.H i x) h.symm

lemma edge_pull (f : Y ⟶ X) [Etale f] {T : Set Y} (h : f ⁻¹' S = T)
    (x : H R S i) :
    edgeOn R S i f h (pull f h.le x) =
      (localSheaf R S i).res (dom f).toUnit (edge R S i x) := by
  obtain ⟨x,rfl⟩ := (globalEquiv R S i).surjective x
  have e : pull f h.le (globalEquiv R S i x) =
      chartEquiv R S i f h (((complex R S).res (dom f).toUnit).H i x) :=
    square _ _ _ _ (read_global R S f h.le) _
  rw [e, edgeOn_chartEquiv, edge_globalEquiv]
  exact CxSh.toH_res ..

section

variable {U V : X.EtChart} (g : U ⟶ V)
  {TU : Set U.left} {TV : Set V.left} (hu : U.hom ⁻¹' S = TU) (hv : V.hom ⁻¹' S = TV)
  (hg : g.left ⁻¹' TV ⊆ TU)

lemma chartEquiv_pull (x : ((complex R S).sectionCx (dom V.hom)).H i) :
    pull g.left hg (chartEquiv R S i V.hom hv x) =
      chartEquiv R S i U.hom hu (((complex R S).res ((EtSite X).yonMap g)).H i x) :=
  square _ _ _ _ (read_res R S g hu.le hv.le hg) x

lemma edgeOn_pull (x : H R TV i) :
    edgeOn R S i U.hom hu (pull g.left hg x) =
      (localSheaf R S i).res ((EtSite X).yonMap g) (edgeOn R S i V.hom hv x) := by
  obtain ⟨x,rfl⟩ := (chartEquiv R S i _ hv).surjective x
  rw [chartEquiv_pull g hu hv, edgeOn_chartEquiv, edgeOn_chartEquiv]
  exact CxSh.toH_res ..

end

lemma edgeOn_surj (p : X.GeomPt) (a : (localSheaf R S i).stalk p) :
    ∃ (U : X.EtChart) (u : p.Lift U.hom) (x : H R (U.hom ⁻¹' S) i),
      edgeOn R S i U.hom rfl x p u = a := by
  obtain ⟨U,u,x,e⟩ := (complex R S).chartEval_H_surj i a
  exact ⟨U,u,chartEquiv _ _ _ _ _ x,by rw [edgeOn_chartEquiv]; exact e⟩

lemma chart_sub {U V : X.EtChart} (g : V ⟶ U) {T : Set U.left}
    (h : U.hom ⁻¹' S = T) :
    g.left ⁻¹' T ⊆ V.hom ⁻¹' S := by
  rw [← h, ← g.w]; exact .rfl

lemma edgeOn_eq {U : X.EtChart} (p : X.GeomPt) (u : p.Lift U.hom)
    {T : Set U.left} (h : U.hom ⁻¹' S = T) (x y : H R T i)
    (e : edgeOn R S i U.hom h x p u = edgeOn R S i U.hom h y p u) :
    ∃ (V : X.EtChart) (v : p.Lift V.hom) (g : V ⟶ U),
      (EtSite X).yonMap g p v = u ∧
      pull g.left (chart_sub g h) x = pull g.left (chart_sub g h) y := by
  obtain ⟨x,rfl⟩ := (chartEquiv R S i _ h).surjective x
  obtain ⟨y,rfl⟩ := (chartEquiv R S i _ h).surjective y
  rw [edgeOn_chartEquiv, edgeOn_chartEquiv] at e
  obtain ⟨V,v,g,hg,t⟩ := ((complex R S).chartEval_H_eq (U := U) u i x y).mp e
  refine ⟨V,v,g,hg,?_⟩
  rw [chartEquiv_pull g rfl, chartEquiv_pull g rfl]
  exact congrArg _ t

lemma intoCochains_qiso (hS : IsClosed S) (U : Sheaf.Slice X) :
    ((complex R S).intoCochains U).Qiso :=
  (complex R S).intoCochains_qiso (bounded _ _) _ (fun j => (skySplit _ _ hS j).exactOn _)

private lemma toH_bijective (hS : IsClosed S) (hb : (complex R S).IsHGE i)
    (U : Sheaf.Slice X) :
    Bijective ((complex R S).toH U i) := by
  have h := (hb.bijective_edgeOn U).comp (intoCochains_qiso hS U i)
  have e : _ = _ := funext ((complex R S).edgeOn_into U (i := i))
  exact e ▸ h

lemma edge_bijective (hS : IsClosed S) (hb : (complex R S).IsHGE i) :
    Bijective (edge R S i) :=
  (toH_bijective hS hb _).comp (globalEquiv R S i).symm.bijective

lemma edgeOn_bijective (hS : IsClosed S) (hb : (complex R S).IsHGE i)
    (f : Y ⟶ X) [Etale f] {T : Set Y} (h : f ⁻¹' S = T) :
    Bijective (edgeOn R S i f h) :=
  (toH_bijective hS hb _).comp (chartEquiv R S i _ h).symm.bijective

end

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
