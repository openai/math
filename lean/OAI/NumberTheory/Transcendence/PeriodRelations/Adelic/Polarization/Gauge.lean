module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Pure
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GenericReduction
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.Geo.Spread.CellExamples
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
public import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# Colored gauge systems
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate RSys

variable {k l : Type} [Field k] [Field l] {s : k →+* ℂ} {t : l →+* ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

section

variable [ArchTateTheory] [HodgePolar] [Marked.GenericSources]

lemma polar_nori [CharZero k] {Y : GSys s n} (hy : IsNori s Y)
    {w : ℤ} (p : Y.PureWeight (hodgeGauge s) w) :
    Y.Polarizable (hodgeGauge s weilParam) ((GSys.tate s).linePow (-w)) := by
  obtain ⟨U,d,i,a,sm,pr,_,_,e,m,_,_,b,f,hf,hi⟩ := (Marked.GenericSources.has Y hy).pure w p
  have pol := ((HodgePolar.polarizes s).polarizable U i b).tateTwist gauge_tateAction.weil a
  rw [← e]
  exact pol.of_mono hf hi

lemma dyed_nori [CharZero k] {Y : GSys s n} (hy : IsNori s Y) (w : ℤ) :
    ∃ L, Dyed Y (hodgeGauge s) (GSys.tate s) w L :=
  exists_dyed (Marked.GenericSources.has Y hy).weights gauge_tateAction w
    fun _ _ sub ↦ polar_nori ((tensorClosed_isNori s).subquotient hy sub)

end

variable {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i : ℤ} {K : IntermediateField ℚ ℂ}

/-- Framed cohomology with a Tate twist. -/
abbrev sky (r : X.Frames s i n) (a : ℤ) : Sky n :=
  (r.arch ⊤).tateTwist (archTate ⊤) a

section

variable [ArchTateTheory]

lemma sky_mhs (r : X.Frames s i n) (a : ℤ) : (sky r a).IsMHS id :=
  (tensorClosed_isMHS _ id).tateTwist (r.arch_hasMHS .top).isMHS
    ((geometric_archTate _).isMHS) a

lemma sky_valid [CharZero k] [HodgePolar] [Marked.GenericSources]
    (r : X.Frames s i n) (hs : LandsIn s K) (a w : ℤ) :
    ∃ D, DefinedOver K (SetLike.coe D) ∧ Valid w (sky r a) D := by
  let G := (X.gsys s i r.b).tateTwist (GSys.tate s) a
  have hy : IsNori s G :=
    (tensorClosed_isNori s).tateTwist (isNori_gsys ..) (GSys.isNori_tate s) a
  obtain ⟨L,d⟩ := dyed_nori hy w
  refine ⟨prism w (sky r a) L, ?_, valid_prism.mpr ?_⟩
  · have := d.descend ((r.reads_arch hs).tateTwist (reads_archTate hs) a) (reads_archTate hs)
    rw [gl1_archTate_P] at this
    exact this
  · have eq (z : HT) : (sky r a).T z = G.T (hodgeGauge s z) := by
      unfold sky G
      rw [tateTwist_T, tateTwist_T, gl1_archTate_T, gauge_tateAction,
        Frames.arch_T, gsys_T, Frames.gl_hodgeGauge]
    unfold RSys.W RSys.hodgePiece
    rw [funext eq]
    exact d.toPaint

lemma Valid.along {r : X.Frames s i n} {a w : ℤ} {D}
    (v : Valid w (sky r a) D) {u : k →+* l}
    (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (sur : Function.Surjective (f.pullB ℚ i (Geo.hol_pt_comp h)))
    (b : Y.Frames t i m) :
    Valid w (sky b a) (push ((f.pullDMat r.d b.d).map t) D) := by
  have hf : (sky r a).IsHom (sky b a) (f.pullMat h r.b b.b) :=
    ((archRule_natural ⊤).along .top f h r b).tateTwist _ _
  have eq : (sky r a).dR (sky b a) (f.pullMat h r.b b.b) = (f.pullDMat r.d b.d).map t :=
    (tateTwist_dR ..).trans ((archRule _).dR_along f h r b)
  rw [← eq]
  exact v.send hf ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr sur) (sky_mhs r a).exhausts

lemma Valid.cart {r : X.Frames s i n} {a w : ℤ} {D}
    (v : Valid w (sky r a) D) {u : k →+* l}
    {f : Along Y X (Sp.map u)} (hf : f.IsCart) (h : t.comp u = s)
    (b : Y.Frames t i n) (e : ∀ j, f.pullD i (r.d j) = b.d j) :
    Valid w (sky b a) D := by
  have := v.along f h (hf.bijective_pullB ..).surjective b
  rwa [Along.pullDMat, funext e, Module.Basis.toMatrix_self,
    Matrix.map_one _ (map_zero t) (map_one t), push_one] at this

end

/-! ## Forgetting the field

Variant of `Cell.ForgetToQ`.
-/

-- Same elementary argument as MumfordTate.Spec.Field
lemma discrete [Algebra k l] [FiniteDimensional k l] :
    DiscreteTopology ((Sp.map (algebraMap k l)).fiberPt (Sp.pt s)) := by
  let := s.toAlgebra
  let F (x : (Sp.map (algebraMap k l)).fiberPt (Sp.pt s)) : l →ₐ[k] ℂ :=
    { Sp.ptEquiv x.val with
      commutes' := by
        have h := x.property
        rw [Sp.map_pt] at h
        exact RingHom.congr_fun (Sp.ptEquiv.symm.injective h) }
  have := Finite.of_injective F (by
    intro x y e
    exact Subtype.ext (Sp.ptEquiv.injective (congrArg AlgHom.toRingHom e)))
  infer_instance

variable [Algebra k l] [Algebra.IsAlgebraic k l] [Spread.BasicFacts.{0}]

lemma forget (Y : Cell (SchFT l)) :
    ∃ (X : Cell (SchFT k)) (f : Along Y X (Sp.map (algebraMap k l))),
      ∀ (s : k →+* ℂ) (t : l →+* ℂ) (h : t.comp (algebraMap k l) = s) (i),
        Function.Surjective (f.pullB ℚ i (Geo.hol_pt_comp h)) := by
  obtain ⟨c,Z,_,⟨e⟩⟩ := (Spread.cell_descends_alg k Y @IsSeparated (fun _ => inferInstance)).exists
  let L := IntermediateField.adjoin k (c : Set l)
  let a := L.val.toRingHom
  let b := algebraMap k L
  have eq : a.comp b = algebraMap k l := RingHom.ext fun _ ↦ rfl
  have : FiniteDimensional k L := Spread.RingTower.finite_alg k l c
  let g : Along Y Z (Sp.map a) := (Z.bc _).lcomp e.hom
  have hg : g.IsCart := (Z.isCart_bc _).lcomp _
  have : IsSFT (Sp.map b) := by
    have : IsFinite (Sp.map b) := (IsFinite.SpecMap_iff _).mpr
      (RingHom.finite_algebraMap.mpr inferInstance)
    constructor
  refine ⟨Z.post (Sp.map b), g.comp' (Z.toPost _) _ (by rw [← Sp.map_comp, eq]), ?_⟩
  intro s t h i x
  have : DiscreteTopology ((Sp.map b).fiberPt (Sp.pt s)) := discrete
  have p : t.comp a = t.comp a := rfl
  have q : (t.comp a).comp b = s := by rwa [RingHom.comp_assoc, eq]
  obtain ⟨z,rfl⟩ := (hg.bijective_pullB ℚ i (Geo.hol_pt_comp p)).2 x
  obtain ⟨y,rfl⟩ := Z.surjective_pullB_toPost (Sp.map b) ℚ i (Geo.hol_pt_comp q) z
  exact ⟨y, Along.pullB_comp' ..⟩

variable [ArchTateTheory] [HodgePolar] [Marked.GenericSources]

/-- Polarizing relations on cohomology,
rational on dR side over L, valid at all embeddings over K. -/
lemma simultaneous {L : IntermediateField ℚ ℂ} [Algebra K L] [Algebra.IsAlgebraic K L]
    [IsScalarTower K L ℂ]
    {Z : Cell (SchFT L)} (d : Module.Basis n L (Z.HD i))
    (a w : ℤ) :
    ∃ D : Lag n, DefinedOver L (SetLike.coe D) ∧
      ∀ σ : GalC, Fixes σ K →
        ∀ b : Z.Frames (σ.toRingHom.comp (algebraMap L ℂ)) i n, b.d = d →
          Valid w (sky b a) (twistSub σ D) := by
  obtain ⟨X,f,sur⟩ := forget (k := K) Z
  obtain ⟨m,⟨r⟩⟩ := Frames.Existence.fin X (algebraMap K ℂ) i
  obtain ⟨D,hD,v⟩ := sky_valid (K := K) r (fun x ↦ x.property) a w
  refine ⟨push ((f.pullDMat r.d d).map (algebraMap L ℂ)) D,
    push_defined (hD.mono L) (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩), ?_⟩
  intro σ hs b e
  rw [twistSub_push, hD.twistSub_eq hs, ← e]
  have h : (σ.toRingHom.comp (algebraMap L ℂ)).comp (algebraMap K L) = algebraMap K ℂ := by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    exact RingHom.ext fun x ↦ hs x
  exact v.along f h (sur _ _ h i) b

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
