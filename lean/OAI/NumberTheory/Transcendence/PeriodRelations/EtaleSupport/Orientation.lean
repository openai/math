module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.TubularNeighborhood
public import OAI.NumberTheory.Transcendence.Geo.PD.Equations
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-!
# Orientation of smooth pairs

Supported sheaf calculation with a smooth closed locus.
We get concentration in one degree and a stalkwise basis
defined as a global section (orientation). Thus also a
global supported cohomology class. Its characterization
by expressions in equations works locally.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

variable {X Y Z : Scheme.{0}} {k : Type} [Field k] {d n : ℕ}

section Geometry

/-- Closed subscheme locally defined by `d` smooth parameters. -/
def Regular (d : ℕ) (π : X ⟶ Sp k) (I : X.IdealSheafData) : Prop :=
  ∀ x ∈ I.support, ∃ t : Fin d → X.Os x,
    π.Coord x t ∧ I.stalk x = Ideal.span (Set.range t)

namespace Regular

variable {π : X ⟶ Sp k} {I : X.IdealSheafData}

lemma ker [Smooth π] (i : Z ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ π)]
    (hc : ∀ z, π.rdim (i z) = (i ≫ π).rdim z + d) :
    Regular d π i.ker := by
  intro x hx
  obtain ⟨z,rfl⟩ := (i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq).le hx
  have h := ((i ≫ π).smoothAt z).exists_coord_closed (π.smoothAt (i z))
  rwa [hc, Nat.add_sub_cancel_left] at h

lemma of_smooth [Smooth π] [Smooth (I.subschemeι ≫ π)]
    (hc : ∀ z, π.rdim (I.subschemeι z) = (I.subschemeι ≫ π).rdim z + d) :
    Regular d π I :=
  I.ker_subschemeι ▸ ker I.subschemeι hc

lemma comap (h : Regular d π I) (j : Y ⟶ X) [Smooth j] :
    Regular d (j ≫ π) (I.comap j) := by
  intro y hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  obtain ⟨t,ht,c⟩ := h (j y) hy
  refine ⟨_, ht.precomp (j.smoothAt y), ?_⟩
  rw [I.stalk_comap, c, Ideal.map_span, ← Set.range_comp]

lemma coord (h : Regular d π I) {x : X} (hx : x ∈ I.support)
    {f : Fin d → Γ(X, ⊤)} (hf : Cuts f I) :
    π.Coord x (fun i => X.germOs ⊤ x trivial (f i)) := by
  obtain ⟨t,ht,c⟩ := h x hx
  exact ht.of_same_span (c ▸ I.mem_support_iff_stalk_ne_top.mp hx)
    ((hf.stalk x).symm.trans c) le_rfl

lemma equations [LocallyOfFiniteType π] (h : Regular d π I) {x : X}
    (hx : x ∈ I.support) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ f : Fin d → Γ(U.toScheme, ⊤), Cuts f (I.comap U.ι) := by
  obtain ⟨t,_,ht⟩ := h x hx
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨z,U,hxU,_,hc⟩ := Scheme.IdealSheafData.exists_cutsOn t (I.qcAt_stalk x).fgAt ht
  have hc' := (hc.comap U.ι).mono
    (show (⊤ : U.toScheme.Opens).carrier ⊆ _ from fun y _ => y.2)
  refine ⟨U, hxU, fun i => (hc'.reg i).sectionOf, cuts_iff.mpr fun y => ?_⟩
  erw [funext fun i => (hc'.reg i).germOs_sectionOf y trivial]
  exact hc'.cuts y trivial

end Regular

lemma support_pull (I : X.IdealSheafData) (j : Y ⟶ X) :
    ((I.comap j).support : Set Y) = j ⁻¹' I.support := by
  rw [I.support_comap]; rfl

end Geometry

variable {U V : X.EtChart} {S : Set X} {T : Set Y}

section Germ

variable {R : Type} [CommRing R] {i : ℤ} {p : X.GeomPt}

/-- Reading off the germ of a supported cohomology class. -/
def germ (U : X.EtChart) (u : p.Lift U.hom) :
    H R (U.hom ⁻¹' S) i →+ (localSheaf R S i).stalk p where
  toFun x := edgeOn R S i U.hom rfl x p u
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

def value (p : X.GeomPt) :
    H R S i →+ (localSheaf R S i).stalk p where
  toFun x := edge R S i x p ()
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

lemma germ_pull (U : X.EtChart) (u : p.Lift U.hom) (x : H R S i) :
    germ U u (pull U.hom .rfl x) = value p x := by
  change edgeOn _ _ _ _ _ _ _ _ = _
  rw [edge_pull]
  rfl

lemma germ_res (j : V ⟶ U) (v : p.Lift V.hom) (x : H R (U.hom ⁻¹' S) i) :
    germ V v (pull j.left (chart_sub j rfl) x) = germ U ((EtSite X).map j p v) x := by
  change edgeOn _ _ _ _ _ _ _ _ = _
  rw [edgeOn_pull j _ rfl]
  rfl

lemma germ_eq_of_pull (U : X.EtChart) (u : p.Lift U.hom) (j : Y ⟶ U.left) [Etale j]
    (h : u.up.center ∈ Set.range j) {x y : H R (U.hom ⁻¹' S) i}
    (e : pull j .rfl x = pull j .rfl y) :
    germ U u x = germ U u y := by
  obtain ⟨t⟩ := (u.up.nonempty_lift_iff j).mpr h
  let V := Scheme.EtChart.of (j ≫ U.hom)
  let g : V ⟶ U := ⟨j,rfl⟩
  let v : p.Lift V.hom :=
    ⟨t.hom, show t.hom ≫ j ≫ U.hom = _ from (by rw [← Category.assoc, t.fac]; exact u.fac)⟩
  have eq : (EtSite X).map g p v = u := OverPoint.Lift.ext t.fac
  rw [← eq, ← germ_res, ← germ_res]
  exact congrArg (germ V v) e

lemma germ_outside (p : X.GeomPt) (hp : p.center ∉ S) (i : ℤ) :
    Subsingleton ((localSheaf R S i).stalk p) := by
  constructor
  intro x y
  obtain ⟨x,_,rfl⟩ := Cx.cl_surj x
  obtain ⟨y,_,rfl⟩ := Cx.cl_surj y
  have := outside R S p hp i
  rw [Subsingleton.elim x y]

end Germ

namespace Orientation

variable (z : KummerRoot n k)
  {π : X ⟶ Sp k} {I : X.IdealSheafData}
  (h : Regular d π I) (hs : (I.support : Set X) = S)
  {p : X.GeomPt}

local notation "R" => ZMod n

include hs in
lemma cuts_locus {f : Fin d → Γ(Y, ⊤)} {j : Y ⟶ X}
    (hf : Cuts f (I.comap j)) :
    locus f = j ⁻¹' S := by rw [hf.locus_eq, support_pull, hs]

def test (π : X ⟶ Sp k) (U : X.EtChart) {f : Fin d → Γ(U.left, ⊤)}
    (hf : Cuts f (I.comap U.hom)) (r : R) :
    H R (U.hom ⁻¹' S) (2*d) :=
  r • symbol (z.sp.pull (U.hom ≫ π)) f (cuts_locus hs hf).le

lemma cuts_res (j : V ⟶ U) {f : Fin d → Γ(U.left, ⊤)}
    (hf : Cuts f (I.comap U.hom)) :
    Cuts (fun i => j.left.appTop (f i)) (I.comap V.hom) := by
  rw [← j.w, Scheme.IdealSheafData.comap_comp]
  exact hf.map j.left

lemma test_res (π : X ⟶ Sp k) (j : V ⟶ U) {f : Fin d → Γ(U.left, ⊤)}
    (hf : Cuts f (I.comap U.hom)) (r : R) :
    pull j.left (chart_sub j rfl) (test z hs π U hf r) =
      test z hs π V (cuts_res j hf) r := by
  rw [test, map_smul, pull_symbol, ← KummerRoot.pull_comp, ← Category.assoc, j.w]
  rfl

def frame (d : ℕ) (π : X ⟶ Sp k) (p : X.GeomPt) (r : R) :
    (localSheaf R S (2*d)).stalk p :=
  Classical.epsilon fun a =>
    ∀ (U : X.EtChart) (u : p.Lift U.hom) (f : Fin d → Γ(U.left, ⊤))
      (hf : Cuts f (I.comap U.hom)), germ U u (test z hs π U hf r) = a

include hs h in
lemma test_exists [LocallyOfFiniteType π] (hp : p.center ∈ S) :
    ∃ (U : X.EtChart) (_ : IsOpenImmersion U.hom) (_ : p.Lift U.hom)
      (f : Fin d → Γ(U.left, ⊤)), Cuts f (I.comap U.hom) := by
  obtain ⟨V,hV,f,hf⟩ := h.equations (hs.ge hp)
  exact ⟨Scheme.EtChart.of V.ι, inferInstanceAs (IsOpenImmersion V.ι),
    ((p.nonempty_lift_open V).mpr hV).some, f, hf⟩

variable [CycleClass.EtaleBundleFormula] [EtHomotopy] [IsAlgClosed k] [LocallyOfFiniteType π]

lemma germ_same (U : X.EtChart) (u : p.Lift U.hom) {f g : Fin d → Γ(U.left, ⊤)}
    (hf : Cuts f (I.comap U.hom)) (hg : Cuts g (I.comap U.hom)) (r : R) :
    germ U u (test z hs π U hf r) = germ U u (test z hs π U hg r) := by
  obtain ⟨T,j,_,hj,e⟩ := symbol_local z (U.hom ≫ π) u.up.center hf hg
    (cuts_locus hs hf).le (cuts_locus hs hg).le
  apply germ_eq_of_pull U u j hj
  rw [test, test, map_smul, map_smul, e]

lemma germ_test (U : X.EtChart) (u : p.Lift U.hom) {f : Fin d → Γ(U.left, ⊤)}
    (hf : Cuts f (I.comap U.hom)) (r : R) :
    germ U u (test z hs π U hf r) = frame z hs d π p r := by
  unfold frame
  suffices hh : ∃ a, ∀ (V : X.EtChart) (v : p.Lift V.hom) (g : Fin d → Γ(V.left, ⊤))
      (hg : Cuts g (I.comap V.hom)), germ V v (test z hs π V hg r) = a from
    Classical.epsilon_spec hh U u f hf
  refine ⟨germ U u (test z hs π U hf r), fun V v g hg => ?_⟩
  obtain ⟨W,w,a,b,rfl,rfl⟩ := (EtSite X).refine_pair (U := U) (V := V) u v
  rw [← germ_res, ← germ_res, test_res, test_res]
  exact germ_same ..

include h

lemma global (r : R) :
    (localSheaf R S (2*d)).sheets.Global (fun p => frame z hs d π p r) := by
  have hg (p : X.GeomPt) :
      ∃ (U : X.EtChart) (_ : p.Lift U.hom),
        (localSheaf R S (2*d)).sheets.Good
          (U := U) (fun q _ => frame z hs d π q r) := by
    by_cases hp : p.center ∈ S
    · obtain ⟨U,_,u,f,hf⟩ := test_exists h hs hp
      refine ⟨U,u,?_⟩
      have good := (edgeOn _ _ _ _ rfl (test z hs π U hf r)).good
      exact (funext (fun _ => funext (fun v => germ_test z hs (π := π) U v hf r))) ▸ good
    · let V : X.Opens := ⟨Sᶜ, by rw [← hs]; exact I.support.isClosed.isOpen_compl⟩
      let U := Scheme.EtChart.of V.ι
      refine ⟨U, ((p.nonempty_lift_open V).mpr hp).some, ?_⟩
      convert (localSheaf R S (2*d)).sheets.good_zero U using 1
      exact funext fun q => funext fun v =>
        (germ_outside q ((q.nonempty_lift_open V).mp ⟨v⟩) _).elim _ _
  intro W
  apply Sheets.locality
  intro p w
  obtain ⟨U,u,good⟩ := hg p
  obtain ⟨V,v,a,b,e,_⟩ := (EtSite X).refine_pair (V := U) w u
  exact ⟨V,v,a,e,(localSheaf R S (2*d)).sheets.res b good⟩

omit h [CycleClass.EtaleBundleFormula] [EtHomotopy] [IsAlgClosed k] [LocallyOfFiniteType π] in
lemma up_mem (hp : p.center ∈ S) (U : X.EtChart) (u : p.Lift U.hom) :
    u.up.center ∈ U.hom ⁻¹' S := by
  simpa only [Set.mem_preimage, u.apply_center_up]

omit [CycleClass.EtaleBundleFormula] [EtHomotopy] [IsAlgClosed k] [LocallyOfFiniteType π] in
lemma test_coord (hp : p.center ∈ S) (U : X.EtChart) (u : p.Lift U.hom)
    {f : Fin d → Γ(U.left, ⊤)} (hf : Cuts f (I.comap U.hom))
    (hs : (I.support : Set X) = S) :
    (U.hom ≫ π).Coord u.up.center (fun i => U.left.germOs ⊤ _ trivial (f i)) :=
  (h.comap U.hom).coord
    (show u.up.center ∈ ((I.comap U.hom).support : Set _) by
      rw [support_pull, hs]; exact up_mem hp U u) hf

include hs

omit [CycleClass.EtaleBundleFormula] [EtHomotopy] [IsAlgClosed k] in
lemma represent (hp : p.center ∈ S) (i) (t : (localSheaf (ZMod n) S i).stalk p) :
    ∃ (W : X.EtChart) (w : p.Lift W.hom) (f : Fin d → Γ(W.left, ⊤))
      (_ : Cuts f (I.comap W.hom)) (y : H (ZMod n) (W.hom ⁻¹' S) i), germ W w y = t := by
  obtain ⟨U,_,u,f,hf⟩ := test_exists h hs hp
  obtain ⟨V,v,x,rfl⟩ := edgeOn_surj p t
  obtain ⟨W,w,a,b,-,rfl⟩ := (EtSite X).refine_pair (U := U) (V := V) u v
  exact ⟨W,w,_,cuts_res a hf,_,germ_res b w x⟩

include z

lemma concentrated (i : ℤ) (hi : i ≠ 2*(d : ℤ)) (p : X.GeomPt) :
    Subsingleton ((localSheaf R S i).stalk p) := by
  by_cases hp : p.center ∈ S
  · have hz (x : (localSheaf R S i).stalk p) : x = 0 := by
      obtain ⟨U,u,f,hf,y,rfl⟩ := represent h hs hp _ x
      obtain ⟨T,j,_,hj,e⟩ := Tube.locally_zero z _ _ _ (test_coord h hp U u hf hs)
        (cuts_locus hs hf) (up_mem hp U u) hi y
      rw [← map_zero (germ U u)]
      exact germ_eq_of_pull U u j hj (by rw [e,map_zero])
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · exact germ_outside p hp i

lemma bounded : (complex R S).IsHGE (2*d) :=
  fun p _ hi => concentrated z h hs _ hi.ne p

lemma frame_bijective (hp : p.center ∈ S) :
    Function.Bijective (frame z hs d π p) := by
  constructor
  · obtain ⟨U,_,u,f,hf⟩ := test_exists h hs hp
    intro a b hab
    rw [← germ_test z hs U u hf a, ← germ_test z hs U u hf b] at hab
    obtain ⟨V,v,j,_,e⟩ := edgeOn_eq p u rfl _ _ hab
    rw [test_res, test_res] at e
    exact Tube.symbol_injective z _ _ _ (test_coord h hp V v (cuts_res j hf) hs)
      (cuts_locus hs (cuts_res j hf)) (up_mem hp V v) e
  · intro t
    obtain ⟨U,u,f,hf,y,rfl⟩ := represent h hs hp _ t
    obtain ⟨T,j,_,hj,r,e⟩ := Tube.locally_symbol z _ _ _ (test_coord h hp U u hf hs)
      (cuts_locus hs hf) (up_mem hp U u) y
    refine ⟨r,?_⟩
    rw [← germ_test z hs U u hf]
    exact germ_eq_of_pull U u j hj e.symm

end Orientation

/-! ### Orientation class -/

/-- Fundamental class with support for a regular pair.
(Junk otherwise.) -/
def fundamental (z : KummerRoot n k) (π : X ⟶ Sp k) (d : ℕ)
    {I : X.IdealSheafData} (hs : (I.support : Set X) = S) :
    H (ZMod n) S (2*d) :=
  Classical.epsilon fun y => ∀ p, value p y = Orientation.frame z hs d π p 1

namespace Regular

open EtaleSupport.Orientation

variable [CycleClass.EtaleBundleFormula] [EtHomotopy] [IsAlgClosed k]
variable (z : KummerRoot n k)
  {π : X ⟶ Sp k} [LocallyOfFiniteType π] {I : X.IdealSheafData}
  (h : Regular d π I) (hs : (I.support : Set X) = S)

include z h hs

lemma edge_iso : Function.Bijective (edge (ZMod n) S (2*d)) :=
  edge_bijective (hs ▸ I.support.isClosed) (Orientation.bounded z h hs)

lemma value_fundamental (p : X.GeomPt) :
    value p (fundamental z π d hs) = frame z hs d π p 1 := by
  obtain ⟨y,hy⟩ := (edge_iso z h hs).2
    (Sheets.mkGlobal _ _ (Orientation.global z h hs 1))
  have ex : ∃ y, ∀ p, value p y = frame z hs d π p 1 :=
    ⟨y, fun p => congrArg (fun a => a.app p ()) hy⟩
  exact Classical.epsilon_spec ex p

lemma pull_fundamental_eq_symbol (j : Y ⟶ X) [Etale j]
    (f : Fin d → Γ(Y, ⊤)) (hf : Cuts f (I.comap j)) :
    pull j (.refl (j ⁻¹' S)) (fundamental z π d hs) =
      symbol (z.sp.pull (j ≫ π)) f (cuts_locus hs hf).le := by
  apply (edgeOn_bijective (hs ▸ I.support.isClosed)
    (Orientation.bounded z h hs) j rfl).1
  apply Sheets.Hom.ext
  funext p u
  change germ (Scheme.EtChart.of j) u _ = germ (Scheme.EtChart.of j) u _
  erw [germ_pull (Scheme.EtChart.of j)]
  rw [value_fundamental z h, ← germ_test z hs (Scheme.EtChart.of j) u hf 1,
    test, one_smul]

lemma value_smul_fundamental (p : X.GeomPt) (r : ZMod n) :
    value p (r • fundamental z π d hs) = frame z hs d π p r := by
  by_cases hp : p.center ∈ S
  · obtain ⟨U,_,u,f,hf⟩ := test_exists h hs hp
    rw [← germ_pull U u, map_smul, pull_fundamental_eq_symbol z h hs _ f hf,
      ← germ_test z hs U u hf r]
    rfl
  exact (germ_outside p hp _).elim _ _

lemma ext {a b : H (ZMod n) S (2*d)}
    (e : ∀ x ∈ S, ∃ (Y : Scheme.{0}) (j : Y ⟶ X) (_ : Etale j)
      (_ : x ∈ Set.range j), pull j .rfl a = pull j .rfl b) :
    a = b := by
  apply (edge_iso z h hs).1
  apply Sheets.Hom.ext
  funext p _
  change value (p : X.GeomPt) a = value p b
  by_cases hp : (p : X.GeomPt).center ∈ S
  · obtain ⟨Y,j,_,hj,he⟩ := e _ hp
    obtain ⟨u⟩ := ((p : X.GeomPt).nonempty_lift_iff _).mpr hj
    rw [← germ_pull (Scheme.EtChart.of j) u, ← germ_pull (Scheme.EtChart.of j) u]
    exact congrArg _ he
  exact (germ_outside p hp _).elim _ _

lemma eq_fundamental (a : H (ZMod n) S (2*d))
    (e : ∀ x ∈ S, ∃ (Y : Scheme.{0}) (j : Y ⟶ X) (_ : Etale j)
      (_ : x ∈ Set.range j) (f : Fin d → Γ(Y, ⊤)) (hf : Cuts f (I.comap j)),
      pull j (.refl (j ⁻¹' S)) a = symbol (z.sp.pull (j ≫ π)) f (cuts_locus hs hf).le) :
    a = fundamental z π d hs := by
  apply h.ext z hs
  intro x hx
  obtain ⟨Y,j,_,hj,f,hf,he⟩ := e x hx
  exact ⟨Y,j,inferInstance,hj,he.trans (h.pull_fundamental_eq_symbol z hs _ f hf).symm⟩

lemma pull_fundamental (g : Y ⟶ X) {q : Y ⟶ Sp k} [LocallyOfFiniteType q]
    (w : g ≫ π = q)
    {J : Y.IdealSheafData} (w' : I.comap g = J)
    (hr : Regular d q J) (ht : (J.support : Set Y) = T)
    (e : g ⁻¹' S ⊆ T) :
    pull g e (fundamental z π d hs) = fundamental z q d ht := by
  subst q J
  apply hr.eq_fundamental z ht
  intro y hy
  rw [← ht, support_pull] at hy
  obtain ⟨U,hU,f,hf⟩ := h.equations (x := g y) hy
  let j := pullback.fst g U.ι
  let p := pullback.snd g U.ι
  have w : j ≫ g = p ≫ U.ι := pullback.condition
  have hc : Cuts (fun i => p.appTop (f i)) ((I.comap g).comap j) := by
    rw [← I.comap_comp, w, I.comap_comp]
    exact hf.map p
  have hyj : y ∈ Set.range j := by
    rw [Scheme.Pullback.range_fst, U.range_ι]
    exact hU
  have ep : p ⁻¹' (U.ι ⁻¹' S) ⊆ j ⁻¹' T := by
    change (p ≫ U.ι) ⁻¹' S ⊆ _
    rw [← w]
    exact fun _ hx => e hx
  refine ⟨_,j,inferInstance,hyj,_,hc,?_⟩
  simp only [pull_pull, w]
  rw [← pull_pull p U.ι ep .rfl, h.pull_fundamental_eq_symbol z hs _ f hf,
    pull_symbol, ← KummerRoot.pull_comp, ← Category.assoc, ← w, Category.assoc]

lemma fundamental_eq_symbol {f : Fin d → Γ(X, ⊤)} (hf : Cuts f I) :
    fundamental z π d hs =
      symbol (z.sp.pull π) f (hf.locus_eq.trans hs).le := by
  have hf' : Cuts f (I.comap (𝟙 X)) := by simpa
  have e := h.pull_fundamental_eq_symbol z hs (𝟙 X) f hf'
  erw [pull_id, Category.id_comp] at e
  exact e

end Regular

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
