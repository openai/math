module

public import OAI.NumberTheory.Transcendence.Geo.QC.AffineExact
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision

/-!
# Acyclicity and bounds for quasi-coherent modules

* `QC.AffineModel.acyclic` for sheaves of the explicit affine form.
* `ModSh.QC.acyclic`, `acyclicOn` on a scheme.
* `CxSh.intoCochains_qiso_affine` for termwise quasi-coherent complexes.
* Compatibility with direct image along affine morphisms.
* Tools for vanishing on open covers; cohomological dimension bounds
  for quasi-coherent modules on qcqs schemes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open AlgebraicGeometry CategoryTheory

section
variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A] {D : Type*} [AddCommGroup D] [Module A D]
variable {p : X ≃ₜ PrimeSpectrum A}
variable {F : AbSh (TopSite X)} [∀ x, Module A (F.stalk x)]
variable {i : ∀ x, D →ₗ[A] F.stalk x}

namespace QC.AffineModel

lemma acyclicOn_basic (h : AffineModel p F.sheets i) (a : A) :
    F.AcyclicOn ((TopSite X).yon (basic p a)) :=
  AbSh.ExactOn.acyclicOn fun n => Primitive.exact_affine h n a

lemma acyclic (h : AffineModel p F.sheets i) :
    F.Acyclic := by
  rw [← F.acyclicOn_top_iff, ← basic_one p]
  exact h.acyclicOn_basic 1

end QC.AffineModel

variable {R : RingSh (TopSite X)} {M : ModSh R} {U : Opens X}

lemma ModSh.SecModels.acyclicOn (h : M.SecModels U) (w : R.AffineData U) :
    M.AcyclicOn ((TopSite X).yon U) := by
  apply ((Map.pull (TopSite.subtype U) M).acyclicOn_iff_open
    U.isOpen.isOpenEmbedding_subtypeVal Subtype.range_val (fun _ => bijective_id)).mpr
  let G := ((TopSite.subtype U).pullMod M).ab
  let : ∀ x, Module (R.Sec U) (G.stalk x) := M.germModule U
  exact OAI.NumberTheory.Transcendence.QC.AffineModel.acyclic
    (F := G) (i := M.germLinear U) (Models.affineModel h w)

end

/-! ### Schemes -/

section
variable {X Y : Scheme.{0}} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {U : X.Opens}

lemma ModSh.acyclicOn_affine (hU : IsAffineOpen U) (h : ∀ x ∈ U, M.QCAt x) :
    M.AcyclicOn ((TopSite X).yon U) :=
  ((secModels_iff_qcAt hU).mpr h).acyclicOn hU.affineData

lemma ModSh.QC.acyclicOn (h : M.QC) (hU : IsAffineOpen U) :
    M.AcyclicOn ((TopSite X).yon U) :=
  acyclicOn_affine hU fun x _ => h x

lemma ModSh.QC.acyclic [IsAffine X] (h : M.QC) :
    M.Acyclic :=
  M.ab.acyclicOn_top_iff.mp (h.acyclicOn (isAffineOpen_top X))

variable (A : CxSh (TopSite X))

lemma CxSh.intoCochains_qiso_affine (hb : A.BoundedBelow)
    (h : ∀ i, ∃ a : (A.term i).Action X.𝒪, a.modSh.QC) (hU : IsAffineOpen U) :
    (A.intoCochains ((TopSite X).yon U)).Qiso := by
  refine A.intoCochains_qiso_of_acyclicOn hb _ ?_
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ha.acyclicOn hU

lemma CxSh.intoRsections_qiso_affine [IsAffine X] (hb : A.BoundedBelow)
    (h : ∀ i, ∃ a : (A.term i).Action X.𝒪, a.modSh.QC) :
    A.intoRsections.Qiso := by
  refine A.intoRsections_qiso_of_acyclic hb ?_
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ha.acyclic

lemma TopSite.oftenChart_affine (x : X) :
    Site.OftenChart (S := TopSite X) x IsAffineOpen := by
  intro U hx
  obtain ⟨V,hV,hxV,hle⟩ := exists_isAffineOpen_mem_and_subset (X := X) hx.down
  exact ⟨V, ⟨hxV⟩, homOfLE hle, rfl, hV⟩

variable {f : X ⟶ Y} [IsAffineHom f]

lemma ModSh.QC.acyclicOn_overSh (h : M.QC) {V : Y.Opens} (hV : IsAffineOpen V) :
    M.AcyclicOn ((TopSite.map f.cts).overSh V) :=
  (M.ab.acyclicOn_overSh_iff ..).mpr (h.acyclicOn (hV.preimage f))

lemma ModSh.QC.acyclicFor_affine (h : M.QC) (f : X ⟶ Y) [IsAffineHom f] :
    M.AcyclicFor (TopSite.map f.cts) :=
  AbSh.acyclicFor_of_often fun y =>
    (TopSite.oftenChart_affine y).mono fun _ => h.acyclicOn_overSh

lemma ModSh.Map.IsPush.bijective_H_affine {u : Map f.map𝒪 N M} (hu : u.IsPush)
    (h : M.QC) (i : ℤ) : Bijective (u.H i) :=
  hu.bijective_H (h.acyclicFor_affine f) i

lemma CxSh.pushToR_qiso_affine (f : X ⟶ Y) [IsAffineHom f]
    (hb : A.BoundedBelow) (h : ∀ i, ∃ a : (A.term i).Action X.𝒪, a.modSh.QC) :
    ((TopSite.map f.cts).pushToR A).Qiso := by
  apply Geom.pushToR_qiso_of_often
  intro y
  refine (TopSite.oftenChart_affine y).mono fun V hV => ?_
  refine A.intoCochains_qiso_of_acyclicOn hb _ fun i => ?_
  obtain ⟨a,ha⟩ := h i
  exact ha.acyclicOn_overSh hV

end

/-! ### Mayer–Vietoris tools on opens of spaces -/

namespace CxSh

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (A : CxSh (TopSite X)) {B : CxSh (TopSite Y)} {C : CxSh (TopSite Z)}
variable {U U' U'' : Opens X} {V V' : Opens Y} {W : Opens Z}
variable {R T : Type*} [Ring R] [Ring T]

/-- Derived sections over an open. -/
abbrev openCx (U : Opens X) := A.cochains ((TopSite X).yon U)

def resOpen (i : U' ≤ U) : A.openCx U ⟶ₖ A.openCx U' :=
  A.god.res ((TopSite X).yonMap i.hom)

lemma linear_resOpen [A.Scalar R] (i : U' ≤ U) : (A.resOpen i).Linear R :=
  A.god.res_linear _

lemma resOpen_comp (i : U' ≤ U) (j : U'' ≤ U') :
    A.resOpen (j.trans i) = (A.resOpen j).comp (A.resOpen i) := rfl

@[simp] lemma resOpen_refl (U : Opens X) : A.resOpen (le_refl U) = .id _ :=
  res_id

def topRes (U : Opens X) : A.Rsections ⟶ₖ A.openCx U :=
  A.god.res ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩

lemma linear_topRes [A.Scalar R] (U : Opens X) : (A.topRes U).Linear R :=
  A.god.res_linear _

lemma resOpen_topRes (i : U' ≤ U) : (A.resOpen i).comp (A.topRes U) = A.topRes U' := rfl

lemma topRes_qiso : (A.topRes ⊤).Qiso :=
  A.god.res_qiso _ (fun _ => ⟨fun x y _ => by cases x; cases y; rfl,
    fun _ => ⟨⟨trivial⟩, rfl⟩⟩)

namespace Arrow

variable {A}

/-- Map on derived sections over opens. -/
def onOpen (u : A.Arrow B) (h : V ≤ u.base.invOpen U) : A.openCx U ⟶ₖ B.openCx V :=
  u.onCochains (u.base.pieceLE h)

lemma Semilinear.onOpen {σ : R →+* T} [A.Scalar R] [B.Scalar T] {u : A.Arrow B}
    (hu : u.Semilinear σ) (h : V ≤ u.base.invOpen U) : (u.onOpen h).Semilinear σ :=
  hu.onCochains _

lemma Linear.onOpen [A.Scalar R] [B.Scalar R] {u : A.Arrow B}
    (hu : u.Linear R) (h : V ≤ u.base.invOpen U) : (u.onOpen h).Linear R :=
  hu.onCochains _

lemma onOpen_comp (v : B.Arrow C) (u : A.Arrow B)
    (h : V ≤ u.base.invOpen U) (k : W ≤ v.base.invOpen V) :
    (v.comp u).onOpen (fun _ hx => h (k hx)) = (v.onOpen k).comp (u.onOpen h) :=
  v.onCochains_comp u _ _

lemma onOpen_id (i : U' ≤ U) :
    (id A).onOpen (U := U) i = A.resOpen i :=
  id_onCochains_ofHom _

lemma onOpen_res (u : A.Arrow B)
    (h : V ≤ u.base.invOpen U) (h' : V' ≤ u.base.invOpen U')
    (i : U' ≤ U) (j : V' ≤ V) :
    (u.onOpen h').comp (A.resOpen i) = (B.resOpen j).comp (u.onOpen h) := rfl

lemma onOpen_topRes (u : A.Arrow B) (h : V ≤ u.base.invOpen U) :
    (u.onOpen h).comp (A.topRes _) = (B.topRes _).comp u.rg := rfl

end Arrow

private lemma pt_sub {x : X} (a b : ((TopSite X).yon U) x) : a = b := by
  cases a; cases b; rfl

lemma shortExact_opens {D P Q I : Opens X}
    (l : P ≤ D) (r : Q ≤ D) (a : I ≤ P) (b : I ≤ Q) (c : D ≤ P ⊔ Q) (d : P ⊓ Q ≤ I) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen l) (A.resOpen r))
      (Cx.MV.diff (A.resOpen a) (A.resOpen b)) := by
  apply A.shortExact_excision
  intro x
  exact {
    comm _ := pt_sub _ _
    mono _ _ _ := pt_sub _ _
    mono' _ _ _ := pt_sub _ _
    pull hp hq _ := ⟨⟨d ⟨hp.down,hq.down⟩⟩, pt_sub _ _, pt_sub _ _⟩
    lifts hx h := by
      rcases c hx.down with hp|hq
      · exact (h ⟨⟨hp⟩, pt_sub _ _⟩).elim
      · exact ⟨⟨hq⟩, pt_sub _ _, fun _ _ => pt_sub _ _⟩ }

lemma shortExact_sup (P Q : Opens X) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right))
      (Cx.MV.diff (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right)) :=
  A.shortExact_opens _ _ _ _ le_rfl le_rfl

lemma cart_sup (P Q : Opens X) :
    Cx.IsCart (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right)
      (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right) :=
  .of_shortExact (A.shortExact_sup P Q)

lemma vanishes_sup (P Q : Opens X) (i : ℤ)
    (hP : Subsingleton ((A.openCx P).H i))
    (hQ : Subsingleton ((A.openCx Q).H i))
    (hi : Subsingleton ((A.openCx (P ⊓ Q)).H (i-1))) :
    Subsingleton ((A.openCx (P ⊔ Q)).H i) :=
  Cx.zero_of_exact_zero ((A.shortExact_sup P Q).les.left (sub_add_cancel i 1)) hi
    (Cx.prod.HEquiv _ _ _).injective.subsingleton

lemma subsingleton_open_bot (i : ℤ) : Subsingleton ((A.openCx ⊥).E i) :=
  ⟨fun _ _ => section_ext fun _ hx => hx.down.elim⟩

lemma vanishes_bot (i : ℤ) : Subsingleton ((A.openCx ⊥).H i) := by
  have := A.subsingleton_open_bot i
  infer_instance

variable {ι : Type*}

/-- A finite cover by `n` opens, whose nonempty intersections have cohomology
bounded above by `b`, gives vanishing from degree `b+n` onwards. -/
lemma vanishes_finset_sup (P : ι → Opens X) (b : ℤ)
    (h : ∀ t : Finset ι, t.Nonempty → ∀ i > b, Subsingleton ((A.openCx (t.inf P)).H i))
    (s : Finset ι) (i : ℤ) (hi : b + s.card ≤ i) :
    Subsingleton ((A.openCx (s.sup P)).H i) := by
  classical
  induction s using Finset.induction_on generalizing P i with
  | empty => rw [Finset.sup_empty]; exact A.vanishes_bot i
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hi
    rw [Finset.sup_insert]
    refine A.vanishes_sup _ _ _ ?_ (ih P h i (by omega)) ?_
    · simpa using h {j} (by simp) i (by omega)
    rw [Finset.sup_inf_distrib_left]
    refine ih _ (fun t ht k hk => ?_) _ (by omega)
    change Subsingleton ((A.openCx (t.inf ((fun _ => P j) ⊓ P))).H k)
    rw [Finset.inf_inf, Finset.inf_const ht, ← Finset.inf_insert]
    exact h _ (Finset.insert_nonempty ..) _ hk

lemma vanishes_cover [Finite ι] (P : ι → Opens X) (hc : (⨆ j, P j) = ⊤) (b : ℤ)
    (h : ∀ t : Finset ι, t.Nonempty → ∀ i > b, Subsingleton ((A.openCx (t.inf P)).H i))
    (i : ℤ) (hi : b + Nat.card ι ≤ i) :
    Subsingleton (A.Rsections.H i) := by
  let := Fintype.ofFinite ι
  have := A.vanishes_finset_sup P b h Finset.univ i (by simpa [Nat.card_eq_fintype_card] using hi)
  rw [show Finset.univ.sup P = ⊤ by simpa [Finset.sup_eq_iSup] using hc] at this
  exact (A.topRes_qiso i).1.subsingleton

end CxSh

lemma AbSh.vanishes_cover {X : Type} [TopologicalSpace X] (F : AbSh (TopSite X))
    {ι : Type*} [Finite ι] (P : ι → Opens X) (hc : (⨆ j, P j) = ⊤)
    (h : ∀ t : Finset ι, t.Nonempty → F.AcyclicOn ((TopSite X).yon (t.inf P)))
    (i : ℤ) (hi : (Nat.card ι : ℤ) ≤ i) :
    Subsingleton (F.H i) :=
  (F.single 0).vanishes_cover P hc 0 h i (by simpa using hi)

/-! ### A uniform dimension bound for qcqs schemes -/

namespace QC

variable {X : Scheme.{0}}

/-- A certificate that binary gluing gives a cohomological dimension
bound for quasi-coherent modules. This certificate makes the (not
optimal) bound independent of module universe. -/
inductive DimBound : X.Opens → ℕ → Prop
  | affine {U} : IsAffineOpen U → DimBound U 0
  | glue {U V a b c} : DimBound U a → DimBound V b → DimBound (U ⊓ V) c →
      DimBound (U ⊔ V) (max (max a b) (c+1))

lemma exists_dimBound {U : X.Opens} (hc : IsCompact (U : Set X))
    (hs : IsQuasiSeparated (U : Set X)) : ∃ d, DimBound U d := by
  refine mv_binary (fun U => ∃ d, DimBound U d) hc hs (fun _ _ ha => ⟨0,.affine ha⟩) ?_
  rintro V W ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  exact ⟨_,.glue ha hb hc⟩

lemma DimBound.vanishes {U : X.Opens} {d : ℕ} (hd : DimBound U d)
    (A : CxSh (TopSite X)) (m : ℤ)
    (h : ∀ V ≤ U, IsAffineOpen V → ∀ i > m, Subsingleton ((A.openCx V).H i))
    (i : ℤ) (hi : m + d < i) : Subsingleton ((A.openCx U).H i) := by
  induction hd generalizing i with
  | affine ha => exact h _ le_rfl ha _ (by simpa using hi)
  | glue _ _ _ ih₁ ih₂ ih₃ =>
    refine A.vanishes_sup _ _ _
      (ih₁ (fun _ e => h _ (e.trans le_sup_left)) i (by omega))
      (ih₂ (fun _ e => h _ (e.trans le_sup_right)) i (by omega))
      (ih₃ (fun _ e => h _ (e.trans (inf_le_left.trans le_sup_left))) _ (by omega))

variable (X) [CompactSpace X] [QuasiSeparatedSpace X]

lemma exists_dimBound_top : ∃ d, DimBound (⊤ : X.Opens) d :=
  exists_dimBound isCompact_univ isQuasiSeparated_univ

def dimBound : ℕ := (exists_dimBound_top X).choose

lemma dimBound_spec : DimBound (⊤ : X.Opens) (dimBound X) :=
  (exists_dimBound_top X).choose_spec

end QC

section

variable {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]

lemma CxSh.vanishes_dimBound (A : CxSh (TopSite X)) (m : ℤ)
    (h : ∀ V, IsAffineOpen V → ∀ i > m, Subsingleton ((A.openCx V).H i))
    (i : ℤ) (hi : m + QC.dimBound X < i) : Subsingleton (A.Rsections.H i) := by
  have := (QC.dimBound_spec X).vanishes A m (fun V _ => h V) i hi
  exact (A.topRes_qiso i).1.subsingleton

lemma ModSh.QC.vanishes {M : ModSh X.𝒪} (h : M.QC) (i : ℤ)
    (hi : (OAI.NumberTheory.Transcendence.QC.dimBound X : ℤ) < i) :
    Subsingleton (M.H i) :=
  (M.ab.single 0).vanishes_dimBound 0 (fun _ => h.acyclicOn) i (by simpa using hi)

end

end OAI.NumberTheory.Transcendence
