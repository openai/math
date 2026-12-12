module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Transformation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Geometry

/-!
# Pullback law for simultaneous Katz operators

We extend naturality for a single coordinate to simultaneous changes of coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open IteratedPeriods.Katz

open CategoryTheory

lemma wedge_square {A B X Y : CDGA} (D : A.JetData B) {D' : X.JetData Y}
    (u : A.Hom X) (v : B.Hom Y)
    (h : D'.π.comp u = v.comp D.π)
    (s : X.deg0) (t : Y.deg0) (ht : D'.π.f0 s = t)
    (hs : u.f D.w = s.val * D'.w)
    (g : D'.Good) {n m} (e : n+1=m) (x : A.Piece n) :
    u.component m (D.wedge e x) =
      g.incl e (t • v.component n (D.π.component n x)) := by
  have a : D'.π.component n (u.component n x) = v.component n (D.π.component n x) :=
    GA.Piece.ext (CDGA.Hom.congr_f h x)
  rw [← a, ← ht,g.incl_smul,g.incl_π]
  apply GA.Piece.ext
  simp [hs,GA.Piece.val_smul,GA.deg0_smul,mul_assoc]

variable {ι J : Type} [SmallCategory J]

namespace CDGAHelper

open CDGACoeffs

variable {S T : Sites.{0} J} {p : T.Map S}
  {A B : CDGACoeffs.{0,0} S} {X Y : CDGACoeffs.{0,0} T}
  {R : Type} [CommRing R]
  [Fintype ι] {L : Roof ι A.cx B.cx}

abbrev germ (f : Map p A X) (j z) := ((f.app j).app z)

omit [Fintype ι] in
lemma desc_apply (f : Map p A X) (j z n x) :
    eval (A := p.pullCoeffs A.cx) (desc f.arrow.cx) j z n x =
      (germ f j z).component n x := desc_eval ..

lemma criterion {D : JetData X Y} (r : D.Regular)
    (f : Map p A X) (g : Map p B Y) (σ : Y.ConstMap R) (c : ι → R)
    (π : A.Hom B) (w : Forms A ι)
    (h : ∀ j z, SplitExtension (point π.cxHom j z)
      (fun i => wedge (germ π j z) (w j z i)) (point L.p j z)
      (fun i => point (L.q i) j z) (point L.ab j z) (fun i => (L.rel i).f j z))
    (sq : ∀ j z, (germ D.π j z).comp (germ f j z) =
      (germ g j z).comp (germ π j (p.app j z)))
    (hw : ∀ j z i, ∃ s, (germ D.π j z).f0 s = (σ.app j |>.app z (c i)).val ∧
      (germ f j z).f (w j (p.app j z) i) = Mul.mul s.val (D.w j z).val)
    (W : Cell J) (d y) :
    letI := σ.scalar
    D.conn W d (g.arrow.cx.hcell W d (L.p.hcell W d y)) =
      ∑ i, c i • g.arrow.cx.hcell W d ((L.q i).hcell W d y) := by
  let := σ.scalar
  refine transform_pull (u := g.arrow.cx) (L := L) (c := c) r (f := desc f.arrow.cx) ?_ W d y
  change (L.pull p).Transforms r.good
      (desc f.arrow.cx) (desc g.arrow.cx)
      (fun i => (Y.cx.smulMap (c i)).comp (desc g.arrow.cx))
  intro j z
  refine ⟨_,_,h j (p.app j z),?_,?_⟩
  · intro n x
    rw [desc_apply,desc_apply]
    exact GA.Piece.ext (CDGA.Hom.congr_f (sq j z) x.val)
  · intro i n m e x
    erw [eval_comp,desc_apply,desc_apply]
    obtain ⟨s,hs,a⟩ := hw j z i
    exact wedge_square ⟨germ π j (p.app j z),w j (p.app j z) i⟩
      (D' := (D.obj j).stalk z) _ _ (sq j z) _ _ hs a _ e x

end CDGAHelper

open AlgebraicGeometry LogFam LogSch Module
open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber KaehlerDifferential

variable {E A : Type} [CommRing E] [CommRing A] [Algebra E A]
  {B : Type} [CommRing B]
  {F : J ⥤ LogFam (units (Sp A))} {G : J ⥤ LogFam (units (Sp B))}
  {u : A →+* B} (f : DMap G F (unitsMap (Sp.map u)))

section

variable {b : Axis B} {v : _} (sq : unitsMap (Sp.map u) ≫ ground E A = b.proj ≫ v)

abbrev axisJet (G : J ⥤ LogFam (units (Sp B))) (b : Axis B) (j z) :=
  ((jet G b.proj b.dt).obj j).stalk z

lemma pull_w (s : A) (c : B) (hc : HasDeriv b.proj b.dt
    (spScalars B (u s)) (spScalars B c)) (j z) :
    (f.abs_allows sq j z).map.f ((jet F (ground E A) (dx E s)).w j (f.sitesMap.app j z)).val =
      Mul.mul ((((G.obj j).absDiff b.proj).stalk z).of
        ((G.obj j).scalarSection (spScalars B) c z ()))
        (axisJet G b j z).w.val := by
  have e : (allows_square sq).omegaMap.sections (dx E s) =
      b.proj.family.diff.dx (spScalars B (u s)) := by
    rw [← unitsMap_mapSec]
    exact (allows_square sq).sections_dx _
  refine (f.jet_comm sq e j z).w.trans ?_
  let D := ((G.obj j).absDiff b.proj).stalk z
  change D.ι (((G.obj j).allows_base b.proj z).omegaMap
    ((b.proj.family.diff.stalk _).dx (spScalars B (u s) _ ()))) = _
  rw [Diff.Allows.omegaMap_dx]
  exact (congrArg D.ι (hc.pull (G.obj j) z)).trans (by rw [map_smul,Diff.smul_def]; rfl)

variable [Fintype ι] {t : ι → A}
variable {a : ι → Axis A}

include sq in
lemma conn_pull (h : AxisCoordinates E A t a)
    (tr : ∀ i, Transverse F (a i).proj (a i).dt)
    (r : Transverse G b.proj b.dt) (c : ι → B)
    (hc : ∀ i, HasDeriv b.proj b.dt (spScalars B (u (t i))) (spScalars B (c i)))
    (W : Cell J) (d x) :
    letI := (constMap G (spScalars B)).scalar
    conn G b.proj b.dt W d (f.coeffArrow.hcell W d x) =
      ∑ i, c i • f.coeffArrow.hcell W d (conn F (a i).proj (a i).dt W d x) := by
  obtain ⟨L,hL,e⟩ := h.reads F tr
  obtain ⟨y,rfl⟩ := (hL.iso W d).2 x
  simp_rw [e]
  refine CDGAHelper.criterion (L := L) r.regular (f.abs_allows sq).map f.formsMap
    (constMap G (spScalars B)) c (abs_allows F (ground E A)).map
    (AxisCoordinates.dt F E t) hL.exactness
    (fun j z => (f.jet_comm sq (w := dx E 0) rfl j z).comm) ?_ W d y
  exact fun j z i => ⟨_, (G.obj j).allows_rel b.proj z |>.map_base _,
    pull_w f sq _ _ (hc i) j z⟩

attribute [local irreducible] DR hcoeff katz DMap.hcell

include sq in
lemma katz_pull (h : AxisCoordinates E A t a)
    (tr : ∀ i, Transverse F (a i).proj (a i).dt)
    (r : Transverse G b.proj b.dt) (c : ι → B)
    (hc : ∀ i, HasDeriv b.proj b.dt (spScalars B (u (t i))) (spScalars B (c i)))
    (W : Cell J) (d x) :
    letI := drScalar G (spScalars B)
    katz G b.proj b.dt W d (f.hcell W d x) =
      ∑ i, c i • f.hcell W d (katz F (a i).proj (a i).dt W d x) := by
  let := drScalar G (spScalars B)
  let := (constMap G (spScalars B)).scalar
  apply (hcoeff G (spScalars B) W d).injective
  simp only [map_sum,map_smul (hcoeff G (spScalars B) W d),
    hcoeff_katz,hcoeff_hcell (F := F) (spScalars A)]
  exact conn_pull f sq h tr r c hc W d (hcoeff F (spScalars A) W d x)

end

variable [Fintype ι] {t : ι → A} {a : ι → Axis A}
  {K : Type} [CommRing K] [Algebra K B]
  {κ : Type} [Fintype κ] {s : κ → B} {b : κ → Axis B}

lemma AxisCoordinates.katz_base_change (h : AxisCoordinates E A t a)
    (tr : ∀ i, Transverse F (a i).proj (a i).dt)
    (k : AxisCoordinates K B s b)
    (tr' : ∀ l, Transverse G (b l).proj (b l).dt)
    (differentials : Basis κ B Ω[B⁄K])
    (hd : ∀ l, differentials l = D K B (s l))
    (square : ∃ φ : E →+* K, u.comp (algebraMap E A) = (algebraMap K B).comp φ)
    (l) (W : Cell J) (d x) :
    letI := drScalar G (spScalars B)
    katz G (b l).proj (b l).dt W d (f.hcell W d x) =
      ∑ i, differentials.repr (D K B (u (t i))) l •
        f.hcell W d (katz F (a i).proj (a i).dt W d x) := by
  obtain ⟨φ,hφ⟩ := square
  obtain ⟨u₀,hu⟩ := k.post_factor l
  exact katz_pull f (v := u₀ ≫ unitsMap (Sp.map φ)) (by
    rw [← Category.assoc,hu,ground,ground, ← unitsMap_comp, ← unitsMap_comp,
      ← Sp.map_comp, ← Sp.map_comp, hφ])
    h tr (tr' l) _ (fun i => k.deriv differentials hd l (u (t i))) W d x

/-- Base change, interior Katz operators. -/
theorem AxisCoordinates.op_base_change (h : AxisCoordinates E A t a)
    (k : AxisCoordinates K B s b)
    (differentials : Basis κ B Ω[B⁄K])
    (hd : ∀ l, differentials l = D K B (s l))
    (square : ∃ φ : E →+* K, u.comp (algebraMap E A) = (algebraMap K B).comp φ)
    {X : J ⥤ SchFT A} {Y : J ⥤ SchFT B}
    (sm : ∀ j, Smooth (X.obj j).π) (sm' : ∀ j, Smooth (Y.obj j).π)
    (g : SFT.CartNat (Sp.map u) Y X)
    (l) (W : Cell J) (d x) :
    (b l).op W Y d ((W.cartAlong g).pullN d x) =
      ∑ i, differentials.repr (D K B (u (t i))) l •
        (W.cartAlong g).pullN d ((a i).op W X d x) := by
  apply (W.mapN Y d).injective
  simp only [Axis.op_eq,map_sum,map_smul (W.mapN Y d),Cell.mapN_pull]
  exact AxisCoordinates.katz_base_change g.units h (fun i => (a i).transv sm) k
    (fun l => (b l).transv sm') differentials hd square l W d _

end OAI.NumberTheory.Transcendence.IteratedPeriods
