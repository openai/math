module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineGeometry
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Working with charts and specializations of the measuring line

We normally pull back **directly** from the line, to simplify comparisons.
Cartesian arrows for comparing the different pullbacks are provided.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {k R A B : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
variable {S : Scheme.{0}} {s : S ⟶ Sp R} {D : S.IdealSheafData}
variable {J ι : Type} [SmallCategory J] [Fintype ι]

namespace MeasuringChart

variable (c : MeasuringChart s D)

/-- A point in a chart. -/
def place (f : R →+* A) (t : A) : Sp A ⟶ S :=
  Sp.map (eval₂RingHom f t) ≫ c.inc

@[reassoc (attr := simp)]
lemma place_over (f : R →+* A) (t : A) :
    c.place f t ≫ s = Sp.map f := by
  rw [place, Category.assoc, c.over, ← Sp.map_comp]
  congr
  ext
  simp

@[reassoc]
lemma map_place (f : R →+* A) (t : A) (g : A →+* B) :
    Sp.map g ≫ c.place f t = c.place (g.comp f) (g t) := by
  rw [place, ← Category.assoc, ← Sp.map_comp, place]
  congr 2
  ext <;> simp

open Scheme.IdealSheafData

lemma comap_place (f : R →+* A) (t : A) :
    D.comap (c.place f t) = Sp.ideal (Ideal.span {c.d.eval₂ f t}) := by
  rw [place, comap_comp, c.divisor, Sp.comap_ideal, Ideal.map_span, Set.image_singleton]
  rfl

lemma place_mem_support (f : R →+* A) (t : A) (x : Sp A) :
    c.place f t x ∈ D.support ↔ c.d.eval₂ f t ∈ x.asIdeal := by
  have e : c.place f t x ∈ D.support ↔ x ∈ (D.comap (c.place f t)).support := by
    rw [support_comap]
    rfl
  rw [e, comap_place, Sp.mem_support_ideal, Ideal.span_singleton_le_iff_mem]

lemma place_regular (f : R →+* A) (t : A) (ht : IsUnit (c.d.eval₂ f t))
    (x : Sp A) : c.place f t x ∉ D.support := by
  rw [place_mem_support]
  exact fun h => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ht)

variable {R' : Type} [CommRing R'] {S' : Scheme.{0}} {s' : S' ⟶ Sp R'}
  {D' : S'.IdealSheafData} {c' : MeasuringChart s' D'} {h : S' ⟶ S} {g : R →+* R'}

variable {c} in
@[reassoc]
lemma Cast.place (hh : c'.Cast g h c) (f : R' →+* A) (t : A) :
    c'.place f t ≫ h = c.place (f.comp g) t := by
  rw [MeasuringChart.place, MeasuringChart.place, Category.assoc, ← hh.over,
    ← Category.assoc, ← Sp.map_comp]
  congr 2
  ext <;> simp

end MeasuringChart

namespace LineGeometry

lemma transition_place (L : LineGeometry R) (f : R →+* A) (t : Aˣ) :
    L.aff.place f t = L.inv.place f ↑(t⁻¹) :=
  L.transition f t

instance s_sft (L : LineGeometry R) : IsSFT L.s :=
  have : IsProper L.s := IsProjective.isProper _
  {}

variable (L : LineGeometry k)

/-- The punctured line in the finite chart. -/
def ord : Sp L.line.R ⟶ L.S :=
  Sp.map (algebraMap k[X] _) ≫ L.aff.inc

-- Guide typeclass inference through the projection in `L.line.d`.
instance localization : IsLocalization.Away L.d L.line.R :=
  (show ∀ M : Curves.Line k, IsLocalization.Away M.d M.R from fun _ => inferInstance) L.line

instance ord_openImm : IsOpenImmersion L.ord := by
  have : IsOpenImmersion (Sp.map (algebraMap k[X] L.line.R)) :=
    IsOpenImmersion.of_isLocalization L.line.d
  unfold ord
  infer_instance

@[reassoc (attr := simp)]
lemma ord_over : L.ord ≫ L.s = Sp.map (algebraMap k _) := by
  rw [ord, Category.assoc, L.aff.over, ← Sp.map_comp,
    IsScalarTower.algebraMap_eq k k[X] L.line.R]
  rfl

lemma ord_eq_place :
    L.ord = L.aff.place (algebraMap k _) L.line.t := by
  unfold ord MeasuringChart.place
  congr 2
  ext
  · rw [IsScalarTower.algebraMap_eq k k[X] L.line.R]
    simp
  · simp [Curves.Line.t]

lemma ord_regular (x : Sp L.line.R) : L.ord x ∉ L.D.support := by
  rw [ord_eq_place]
  refine L.aff.place_regular _ _ ?_ _
  rw [← coe_eval₂RingHom]
  have : eval₂RingHom (algebraMap k L.line.R) L.line.t = algebraMap k[X] _ := by
    ext
    · rw [IsScalarTower.algebraMap_eq k k[X] L.line.R]
      simp
    · simp [Curves.Line.t]
  rw [this]
  exact L.line.d_unit

@[reassoc]
lemma map_ord {f : k →+* A} (p : Sol f L.line.R) :
    Sp.map p.toRingHom ≫ L.ord = L.aff.place f (p L.line.t) := by
  rw [ord, ← Category.assoc, ← Sp.map_comp, MeasuringChart.place]
  congr 2
  exact DFunLike.ext _ _ (L.line.sol_poly p)

@[reassoc (attr := simp)]
lemma eval_ord (f : k →+* A) (t : A) (h : IsUnit (L.d.eval₂ f t)) :
    Sp.map (L.line.eval f t h).toRingHom ≫ L.ord = L.aff.place f t := by
  rw [map_ord, Curves.Line.eval_t]

end LineGeometry

end OAI.NumberTheory.Transcendence.MumfordTate.M

/-! ### Factorization of cartesian arrows -/

namespace AlgebraicGeometry.SFT

universe u v w
variable {J : Type u} [Category.{v} J]
variable {S T U : Scheme.{w}} {u : S ⟶ U} {v : T ⟶ U}

namespace Cart

variable {A A' : SFT S} {B B' : SFT T} {C C' : SFT U}
variable (a : Cart u A C) (b : Cart v B C) (w : S ⟶ T)

/-- Factor one cartesian arrow through another with the same target. -/
def factor (e : w ≫ v = u) : Cart w A B where
  hom := b.pb.lift a.hom (A.π ≫ w) (by rw [a.over, Category.assoc, e])
  pb := by
    refine IsPullback.of_right ?_ (b.pb.lift_snd ..) b.pb
    rw [b.pb.lift_fst, e]
    exact a.pb

@[reassoc (attr := simp)]
lemma factor_hom (e : w ≫ v = u) : (a.factor b w e).hom ≫ b.hom = a.hom :=
  b.pb.lift_fst ..

lemma ext_factor (c d : Cart w A B) (h : c.hom ≫ b.hom = d.hom ≫ b.hom) : c = d :=
  Cart.ext (b.pb.hom_ext h (by simp))

@[simp]
lemma factor_comp (e : w ≫ v = u) :
    (a.factor b w e).comp b = a.cast e.symm :=
  Cart.ext (factor_hom ..)

variable {a b}
variable {a' : Cart u A' C'} {b' : Cart v B' C'} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}

lemma Comm.factor (ha : a.Comm a' f h) (hb : b.Comm b' g h) (e : w ≫ v = u) :
    (a.factor b w e).Comm (a'.factor b' w e) f g := by
  unfold Comm
  apply b'.pb.hom_ext
  · simp [hb.eq, ha.eq]
  · simp

end Cart

namespace CartNat

variable {A : J ⥤ SFT S} {B : J ⥤ SFT T} {C : J ⥤ SFT U}
variable (a : CartNat u A C) (b : CartNat v B C) (w : S ⟶ T)

def factor (e : w ≫ v = u) : CartNat w A B where
  app j := (a.app j).factor (b.app j) w e
  comm h := Cart.Comm.factor _ (a.comm h) (b.comm h) e

@[simp] lemma factor_app (e : w ≫ v = u) (j : J) :
    (a.factor b w e).app j = (a.app j).factor (b.app j) w e := rfl

@[reassoc]
lemma factor_hom (e : w ≫ v = u) (j : J) :
    ((a.factor b w e).app j).hom ≫ (b.app j).hom = (a.app j).hom :=
  Cart.factor_hom _ _ _ e

@[simp]
lemma factor_comp (e : w ≫ v = u) :
    (a.factor b w e).comp b = a.cast e.symm := by
  apply CartNat.ext
  funext j
  exact Cart.factor_comp _ _ _ e

lemma ext_factor (c d : CartNat w A B)
    (h : ∀ j, (c.app j).hom ≫ (b.app j).hom = (d.app j).hom ≫ (b.app j).hom) :
    c = d := by
  apply CartNat.ext
  funext j
  exact Cart.ext_factor _ _ _ _ (h j)

end CartNat

end AlgebraicGeometry.SFT

/-! ### Pulling back the diagram -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine

open SFT

variable {k R A B : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
variable {J ι : Type} [SmallCategory J] [Fintype ι]

section

variable (C : NcfLine J ι R)

abbrev chart (c : MeasuringChart C.s C.D) : J ⥤ SchFT R[X] :=
  baseChangeDiag C.F c.inc
abbrev chartCart (c : MeasuringChart C.s C.D) : CartNat c.inc (C.chart c) C.F :=
  cartNat ..

abbrev chartV (c : MeasuringChart C.s C.D)
    (j : J) (i : ι) : ((C.chart c).obj j).X.IdealSheafData :=
  (C.V j i).comap ((C.chartCart c).app j).hom

abbrev affine : J ⥤ SchFT R[X] := C.chart C.aff
abbrev affineCart : CartNat C.aff.inc C.affine C.F := C.chartCart C.aff

/-- Fiber via the first chart; pulled directly from the line. -/
abbrev fiber (f : R →+* A) (t : A) : J ⥤ SchFT A :=
  baseChangeDiag C.F (C.aff.place f t)
abbrev fiberCart (f : R →+* A) (t : A) :
    CartNat (C.aff.place f t) (C.fiber f t) C.F := cartNat ..

abbrev fiberToAffine (f : R →+* A) (t : A) :
    CartNat (Sp.map (eval₂RingHom f t)) (C.fiber f t) C.affine :=
  (C.fiberCart f t).factor C.affineCart _ rfl

abbrev fiberToInv (f : R →+* A) (t : Aˣ) :
    CartNat (Sp.map (eval₂RingHom f ↑(t⁻¹))) (C.fiber f t) (C.chart C.inv) :=
  (C.fiberCart f t).factor (C.chartCart C.inv) _ (C.transition f t).symm

abbrev fiberToFiber {f : R →+* A} {f' : R →+* B} {t : A} {t' : B}
    (g : A →+* B) (hf : g.comp f = f') (ht : g t = t') :
    CartNat (Sp.map g) (C.fiber f' t') (C.fiber f t) :=
  (C.fiberCart f' t').factor (C.fiberCart f t) _ (by rw [MeasuringChart.map_place, hf, ht])
end

section

variable (C : NcfLine J ι k)

/-- Family on the punctured line. -/
abbrev ordinary : J ⥤ SchFT C.line.R :=
  baseChangeDiag C.F C.ord

abbrev ordinaryCart : CartNat C.ord C.ordinary C.F := cartNat ..

abbrev ordinaryToAffine :
    CartNat (Sp.map (algebraMap k[X] C.line.R)) C.ordinary C.affine :=
  C.ordinaryCart.factor C.affineCart _ rfl

abbrev fiberToOrdinary (f : k →+* A) (t : A) (h : IsUnit (C.d.eval₂ f t)) :
    CartNat (Sp.map (C.line.eval f t h).toRingHom) (C.fiber f t) C.ordinary :=
  (C.fiberCart f t).factor C.ordinaryCart _ (C.eval_ord f t h)
end

namespace Cart

variable {R' : Type} [CommRing R']
variable {C : NcfLine J ι R} {C' : NcfLine J ι R'}
variable {g : R →+* R'} (a : C'.Cart g C)
variable {c : MeasuringChart C.s C.D} {c' : MeasuringChart C'.s C'.D}

/-- Base change comparison, in charts. -/
abbrev chart (e : c'.Cast g a.hom c) :
    CartNat (Sp.map (mapRingHom g)) (C'.chart c') (C.chart c) :=
  ((C'.chartCart c').comp a.cart).factor (C.chartCart c) _ e.over

lemma comap_chartV (e : c'.Cast g a.hom c) (j : J) (i : ι) :
    (C.chartV c j i).comap ((a.chart e).app j).hom = C'.chartV c' j i := by
  unfold chartV chart
  rw [← Scheme.IdealSheafData.comap_comp, CartNat.factor_hom, CartNat.comp_app,
      SFT.Cart.comp_hom, Scheme.IdealSheafData.comap_comp, a.comapV]

abbrev affine :
    CartNat (Sp.map (mapRingHom g)) C'.affine C.affine :=
  a.chart a.aff

/-- Base change comparison, for two specializations. -/
abbrev fiber {f : R →+* A} {f' : R' →+* B} {t : A} {t' : B}
    (h : A →+* B) (hf : h.comp f = f'.comp g) (ht : h t = t') :
    CartNat (Sp.map h) (C'.fiber f' t') (C.fiber f t) :=
  ((C'.fiberCart f' t').comp a.cart).factor (C.fiberCart f t) _
    (by rw [MeasuringChart.map_place, hf, ht, a.aff.place])

end Cart

end OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine

/-! ### Smooth specializations -/

namespace AlgebraicGeometry.Ncf

variable {T S X : Scheme.{0}} {ι : Type} [Fintype ι]
variable {s : S ⟶ T} {D : S.IdealSheafData} {m : ι → ℕ} {f : X ⟶ S} {V : ι → X.IdealSheafData}

lemma smooth_baseChange (h : Ncf s D m f V)
    {S' X' : Scheme.{0}} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}
    (sq : IsPullback a f' f b) (hb : ∀ x, b x ∉ D.support) :
    Smooth f' := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  refine Scheme.Hom.SmoothAt.baseChange sq (h.smooth _ ?_)
  rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
  apply hb

end AlgebraicGeometry.Ncf


namespace OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine

variable {k R A : Type} [Field k] [CommRing R] [CommRing A]
variable {J ι : Type} [SmallCategory J] [Fintype ι]

lemma smooth_fiber (C : NcfLine J ι R) (f : R →+* A) (t : A)
    (ht : IsUnit (C.d.eval₂ f t)) (j : J) :
    Smooth ((C.fiber f t).obj j).π :=
  (C.ncf.ncf j).smooth_baseChange ((C.fiberCart f t).app j).pb
    (C.aff.place_regular _ _ ht)

lemma smooth_ordinary (C : NcfLine J ι k) (j : J) :
    Smooth (C.ordinary.obj j).π :=
  (C.ncf.ncf j).smooth_baseChange (C.ordinaryCart.app j).pb C.ord_regular

lemma projective_baseChange (C : NcfLine J ι R) {S : Scheme.{0}} (u : S ⟶ C.S) (j : J) :
    IsProjective ((SFT.baseChangeDiag C.F u).obj j).π :=
  IsProjective.of_isPullback ((SFT.cartNat C.F u).app j).pb (C.ncf.projective j)

lemma projective_chart (C : NcfLine J ι R) (c : MeasuringChart C.s C.D) (j : J) :
    IsProjective ((C.chart c).obj j).π :=
  C.projective_baseChange c.inc j

lemma projective_fiber (C : NcfLine J ι R) (f : R →+* A) (t : A) (j : J) :
    IsProjective ((C.fiber f t).obj j).π :=
  C.projective_baseChange (C.aff.place f t) j

lemma projective_ordinary (C : NcfLine J ι k) (j : J) :
    IsProjective (C.ordinary.obj j).π :=
  C.projective_baseChange C.ord j

end OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine
