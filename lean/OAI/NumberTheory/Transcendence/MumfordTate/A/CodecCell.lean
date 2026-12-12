module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecData
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeAPI

/-!
# Geometry codecs: schemes, Cells, Betti and de Rham
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open CategoryTheory AlgebraicGeometry

/-! ### Geometry -/

scoped macro "ERINGFMT " R:ident ppSpace cf:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R] ($cf:ident : $R → Format),
    semiringOps $R ⟶ₑ (ALL x, codec ($cf x) (getE x)) ⟶ₑ $t)

@[effect] lemma codec_clause :
    Can (ERINGFMT R cf, ALL (ι : Type) [ERep ι], INPUT l : Label ι,
      ALL c, codec (.clause cf l c) (getE c)) := by
  eff_intro R _ _ cf _ _ ι _ l c
  eff_change codec (.clause cf l c) (getE c.1 ∧ₑ getE c.2)
  unfold Format.clause
  eff_apply codec_pair_dependent <;> eff

@[effect] lemma codec_pp :
    Can (ERINGFMT R cf, ALL (ι : Type) [ERep ι], INPUT l : Label ι,
      ALL p, codec (.pp cf l p) (epp p)) := by
  unfold Format.pp epp
  eff

@[effect] lemma codec_morphism :
    Can (ERINGFMT R cf, ALL (X Y : SchFT R) [AGFrame X] [AGFrame Y],
      getE (AGFrame.arity X) ⟶ₑ getE (AGFrame.arity Y) ⟶ₑ
      ALL f : X ⟶ Y, codec (.morphism cf f) (getE f)) := by
  eff_intro R _ _ cf _ _ X Y _ _ _ _ f
  eff_apply codec_pp R cf
  all_goals eff

@[effect] lemma codec_regular :
    Can (ERINGFMT R cf, ALL (X : SchFT R) [AGFrame X],
      getE (AGFrame.arity X) ⟶ₑ
      ALL f : Γ(X.X, ⊤), codec (.regular cf f) (getE f)) := by
  eff_intro R _ _ cf _ _ X _ _ f
  eff_apply codec_pp R cf
  all_goals eff

@[effect] lemma codec_scheme :
    Can (ERINGFMT R cf, ALL (X : SchFT R) [AGFrame X],
      codec (.scheme cf X) (schemeData X)) := by
  eff_intro R _ _ cf _ _ X _
  eff_change codec (.scheme cf X) (getE (AGFrame.arity X) ∧ₑ getE (𝟙 X))
  unfold Format.scheme
  eff_apply codec_pair_dependent <;> eff

@[effect] lemma codec_sparse :
    Can (ALL (R ι : Type*) [AddCommMonoid R] [ERep ι] [ERep R]
      (index : ι → Format) (cf : R → Format),
      (ALL i, codec (index i) (getE i)) ⟶ₑ (ALL x, codec (cf x) (getE x)) ⟶ₑ
      ALL v, codec (.sparse index cf v) (getE v)) := by
  eff_intro R ι _ _ _ index cf _ _ v
  eff_change codec (.sparse index cf v) (FIND xs, sparseSum xs = v)
  unfold Format.sparse
  eff

@[effect] lemma codec_free :
    Can (ALL (ι : Type*) [ERep ι] (index : ι → Format),
      (ALL i, codec (index i) (getE i)) ⟶ₑ
      ALL v, codec (.free index v) (getE v)) := by
  eff_intro ι _ index _ v
  eff_apply codec_sparse <;> eff

/-! ### Cells

Coding at any given vertex numbering, if already available in the internal
representation. For canonical index representation we can bootstrap from
the size at start of cell code. -/

scoped macro "LCELL " R:ident ppSpace A:ident ppSpace l:ident ", " t:term : term =>
  `(ALL ($A:ident : Cell (SchFT $R)) [CellRep $A], INPUT $l:ident : Label ($A).ι, $t)

@[effect] lemma codec_arrows :
    Can (ERINGFMT R cf, LCELL R A l, LCELL R B m,
      (INPUT i, schemeData (A.X i)) ⟶ₑ (INPUT j, schemeData (B.X j)) ⟶ₑ
      ALL d, codec (.arrows cf l m d) (getE d)) := by
  unfold Format.arrows
  eff

@[effect] lemma codec_map :
    Can (ERINGFMT R cf, LCELL R A l, LCELL R B m,
      (INPUT i, schemeData (A.X i)) ⟶ₑ (INPUT j, schemeData (B.X j)) ⟶ₑ
      ALL f, codec (.map cf l m f) (getE f)) := by
  eff_intro R _ _ cf _ _ A _ l B _ m _ _ f
  eff_apply codec_arrows R cf A l B m <;> eff

@[effect] lemma codec_cell :
    Can (ERINGFMT R cf, LCELL R A l, codec (.cell cf l) (cellData A)) := by
  unfold Format.cell cellData
  eff_intro R _ _ cf _ _ A _ l
  eff_apply codec_pair
  · eff_apply codec_intro
    · eff_intro _
      eff_apply can_label_finData _ l
      eff
    · eff
  · eff_apply codec_pair_dependent <;> eff

@[implicit_reducible]
def Label.cellRep {R : Type} [CommRing R] {A : Cell (SchFT R)} [∀ i, AGFrame (A.X i)]
    (l : Label A.ι) : CellRep A where
  toIndexRep := l.rep
  frame := inferInstance

/-- Size is given in the cell code. -/
lemma decode_label :
    Can (ALL (R : Type) [CommRing R] (cf : R → Format)
      (A : Cell (SchFT R)) [∀ i, AGFrame (A.X i)] (l : Label A.ι), letI := l.cellRep
      (Format.cell cf l).task ⟶ₑ getE l) := by
  eff_intro R _ cf A _ l h
  let := l.cellRep
  eff_apply Label.can_from_size
  rw [← task_nat]
  eff_apply can_unpair _ ((table l fun i => .scheme cf (A.X i)) ∧ₙ
    .vec l .int A.deg ∧ₙ .arrows cf l l A.d) eff_fst
  eff_apply h

lemma decode_cell :
    Can (ERINGFMT R cf, ALL (A : Cell (SchFT R)) [∀ i, AGFrame (A.X i)] (l : Label A.ι),
      letI := l.cellRep
      (Format.cell cf l).task ⟶ₑ getE l ∧ₑ cellData A) := by
  eff_intro R _ _ cf _ _ A _ l _
  let := l.cellRep
  eff_have : getE l
  · eff_apply decode_label R cf A l
    eff
  eff_split
  · eff
  eff_apply decode (.cell cf l)
  · eff
  · eff

/-! ### Betti -/

@[effect] lemma codec_dnf :
    Can (ALL (V : Type) [ERep V], INPUT l : Label V,
      ALL p, codec (.dnf l p) (getE p)) := by
  unfold Format.dnf
  eff

section
open BasisFormat

@[effect] lemma codec_singular :
    Can (ALL (R : Type) [CommRing R] (s : (Sp R).pt ℂ)
      (X : SchFT R) [AGFrame X], getE (AGFrame.arity X) ⟶ₑ INPUT q,
      ALL σ, codec (.singular (X := X) (s := s) (q := q) σ) (simplexFormula (X := X) (s := s) σ)) := by
  unfold Format.singular Format.simplexLabel simplexFormula
  eff

@[effect] lemma codec_atom :
    Can (ALL (R : Type) [CommRing R] [ERep R] (s : (Sp R).pt ℂ) (n : ℤ), LCELL R A l,
      cellData A ⟶ₑ ALL g : (frame A s).gen n, codec (.atom l g) (atom g)) := by
  eff_intro R _ _ s n A _ l _ g
  unfold Format.atom atom
  eff_apply codec_pair_dependent
  · eff
  eff_intro _
  eff_apply codec_pair_dependent
  · eff
  · eff_intro' +_
    eff_apply codec_singular
    all_goals eff

@[effect] lemma codec_coordinate :
    Can (ALL (R : Type) [CommRing R] [ERep R] (s : (Sp R).pt ℂ) (n : ℤ), LCELL R A l,
      cellData A ⟶ₑ ALL f : A.HB s ℚ n →ₗ[ℚ] ℚ, codec (.coordinate l f) (coordinate f)) := by
  unfold Format.coordinate Format.sparse Format.list Format.pairs coordinate chain
  eff

end

/-! ### de Rham -/

open Geo Opposite

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

scoped macro "EFIELDFMT " K:ident ppSpace cf:ident ", " t:term : term =>
  `(ALL ($K:ident : Type) [Field $K] [ERep $K] ($cf:ident : $K → Format),
    semiringOps $K ⟶ₑ (ALL x, codec ($cf x) (getE x)) ⟶ₑ $t)

@[effect] lemma codec_form :
    Can (EFIELDFMT K cf, ALL (X : SchFT K) [AGFrame X] (n : ℤ),
      schemeData X ⟶ₑ ALL x : ((NΓ K).obj (op X)).E n, codec (.form cf x) (getE x)) := by
  eff_intro K _ _ cf _ _ X _ n _ x
  eff_change codec (.form cf x)
    (FIND l : DWords Γ(X.X, ⊤), l.Deg n ∧ NForms.eval X l = NForms.value X x)
  unfold Format.form
  eff

variable {K : Type} [Field K] {A : Cell (SchFT K)} [CellRep A] {n : ℤ}

def Format.roofRest (cf : K → Format) (l : Label A.ι)
    (r : DRRoof A n) (m : Label r.A.obj.ι) : Format :=
  .map cf m l r.f ∧ₙ table m fun i => .form cf (r.terms i)

@[effect] lemma codec_roofRest :
    Can (EFIELDFMT K cf, LCELL K A l, cellData A ⟶ₑ ALL (n : ℤ) (r : DRRoof A n),
      cellData r.A.obj ⟶ₑ INPUT m, codec (.roofRest cf l r m) (getE r.f ∧ₑ getE r.terms)) := by
  unfold Format.roofRest
  eff

omit [CellRep A] in
lemma roof_iff (x : A.HD n) (r : DRRoof A n) :
    Format.Roof x r.f r.z ↔ r.val = x := by
  let e := LinearEquiv.ofBijective _ r.bijective
  constructor
  · intro h
    exact e.symm_apply_eq.mpr h.2.2.2.2.symm
  · intro h
    exact ⟨r.smooth, r.affine, r.bijective, r.cycle, (e.symm_apply_eq.mp h).symm⟩

lemma encode_dR :
    Can (EFIELDFMT K cf, LCELL K A l, cellData A ⟶ₑ ALL n,
      INPUT x : A.HD n, (Format.dR cf l x).task) := by
  eff_intro K _ _ cf _ _ A _ l _ n (x,h)
  eff_obtain r hr (k) := h
  eff_change cellData r.A.obj ∧ₑ getE r.f ∧ₑ getE r.terms at k
  eff_obtain m := can_make_label r.A.obj.ι
  · eff
  simp only [Format.dR, task_provide, task_require]
  eff_use r.A.obj
  eff_use m
  eff_use (inferInstance : ∀ i, AGFrame (r.A.obj.X i))
  eff_use r.f
  eff_use r.z
  eff_split
  · eff_apply can_pair
    · eff_apply encode (cellData r.A.obj)
      · eff
      · eff
    · eff_apply encode (getE r.f ∧ₑ getE r.terms) (.roofRest cf l r m)
      · eff
      · eff
  · exact (roof_iff x r).mpr hr

@[effect] lemma codec_dR :
    Can (EFIELDFMT K cf, LCELL K A l, cellData A ⟶ₑ ALL (n : ℤ) (x : A.HD n),
      codec (.dR cf l x) (getE x)) := by
  eff_intro K _ _ cf _ _ A _ l _ n x
  eff_apply codec_intro
  · simp only [Format.dR, task_provide, task_require]
    eff_intro h
    eff_obtain B m d f z hr (k) := h
    let := m.cellRep
    let r : DRRoof A n := {
      A := { obj := B, simple := ⟨_, m.equiv, rfl⟩ }
      smooth := hr.1
      affine := hr.2.1
      f := f
      bijective := hr.2.2.1
      z := z
      cycle := hr.2.2.2.1 }
    let m' : Label r.A.obj.ι := m
    eff_have both := can_unpair (.cell cf m) (.roofRest cf l r m')
    · eff_apply k
    eff_have : getE m' ∧ₑ cellData r.A.obj
    · eff_apply decode_cell K cf B m <;> eff
    eff_change FIND r : DRRoof A n, r.val = x
    eff_use r
    · eff_change cellData r.A.obj ∧ₑ getE r.f ∧ₑ getE r.terms
      eff_split
      · eff
      · eff_apply decode (.roofRest cf l r m') <;> eff
    · exact (roof_iff x r).mp hr
  · eff_apply encode_dR K cf A l n x eff_stop
    all_goals eff

lemma codec_bases :
    Can (EFIELDFMT K cf, LCELL K A l, cellData A ⟶ₑ ALL (ι : Type) [ERep ι] (s : K →+* ℂ)
      (n : ℤ) (r : A.Frames s n ι),
      INPUT k : Label ι, codec (.bases cf l k r) (bettiBasis r.b ∧ₑ INPUT i, getE (r.d i))) := by
  unfold Format.bases bettiBasis
  eff

@[implicit_reducible] def Object.rep (A : Object K) : CellRep A.cell := A.label.cellRep

-- Local so as not to interfere globally with AGFrame projections.
attribute [local instance] Object.rep

def Object.data [ERep K] (A : Object K) : ETask :=
  (getE A.label ∧ₑ cellData A.cell) ∧ₑ getE A.degree

@[effect] lemma codec_object :
    Can (EFIELDFMT K cf, ALL A, codec (.object cf A) A.data) := by
  eff_intro K _ _ cf _ _ A
  unfold Format.object Object.data
  eff_apply codec_pair
  · eff_apply codec_intro
    · eff_apply decode_cell K cf A.cell A.label eff_stop
      all_goals eff
    · eff_intro _
      eff_apply encode (cellData A.cell) <;> eff
  · eff

end OAI.NumberTheory.Transcendence.Effective.Codec
