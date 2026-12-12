module

public import OAI.NumberTheory.Transcendence.Deep.Integral.TateVal
public import OAI.NumberTheory.Transcendence.Deep.Integral.Period

/-!
# Tate calculation in period cohomology

Compare a period tensor for a single cell (Tate period times Kummer)
with dlog in plus period cohomology.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {f : T.Map S}

attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

namespace TrayCoeffs

variable {A : TrayCoeffs S} {B : TrayCoeffs T}
variable {L L' : ℕ}

variable (A) in
abbrev hSingle (j : J) (i : ℤ) :
    A.hcell (Cell.single j) i ≃+ (A.obj j).cdga.cx.Rsections.H i :=
  Cx.isoH (Cell.cohSingleIso _ _) i

lemma Map.hSingle_hcell (u : Map f A B) (j : J) (i : ℤ) (x : A.hcell (Cell.single j) i) :
    B.hSingle j i (u.hcell _ _ x) =
      (u.app j).cdga.cx.rg.H i (A.hSingle j i x) :=
  Cx.Hom.H_square (Cell.cohSingleIso_nat _ u.cdga.cx.rg j) i x

variable (A) in
def dlogClass (h : A.At L) (j : J) (x : (A.res.obj j).log.GRaw) :
    A.hcell (Cell.single j) 1 :=
  (A.hSingle j 1).symm ((A.obj j).dlogClass (h j) x)

lemma hSingle_dlog (h : A.At L) (j : J) (x) :
    A.hSingle j 1 (A.dlogClass h j x) = (A.obj j).dlogClass (h j) x :=
  AddEquiv.apply_symm_apply ..

lemma Map.dlogClass (u : Map f A B) (h : A.At L) (h' : B.At L') (j : J)
    {x} (hx : (A.res.obj j).log.gGlobal x) :
    u.hcell _ _ (A.dlogClass h j x) =
      B.dlogClass h' j ((u.res.app j).log.gRawMap x) := by
  apply (B.hSingle j 1).injective
  rw [u.hSingle_hcell, hSingle_dlog, hSingle_dlog]
  exact (u.app j).dlogClass _ _ hx

end TrayCoeffs

namespace CDGASh.ConstMap

variable {U : Site} {A : CDGASh U}
variable {R P : Type*} [CommRing R] [AddCommGroup P] (c : A.ConstMap R)
variable {X : Scheme.{0}} (g : Geom U (EtSite X)) (a : P →+ R)

/-- Like `over`, precomposed by additive postcomposition in étale. -/
def overPost :
    (g.pullCx (CxSh.const (EtSite X) (Cx.single 0 P))).Hom A.cx where
  app q := ((c.over g).app q).comp (Cx.single.map 0 a)
  map i := ((c.over g).map i).comp
    (g.pull_map (Sheets.map_const _ (Cx.single.map 0 a |>.f i)))

lemma overPost_comp :
    CxSh.Arrow.ofHom g (c.overPost g a) =
      (c.over g).comp (Et.coeffPost X a).arrow :=
  CxSh.Arrow.ext (Geom.id_comp g).symm (fun _ => .refl _)

lemma overPost_rg :
    (CxSh.Arrow.ofHom g (c.overPost g a)).rg =
      (c.over g).rg.comp (Et.post X a) := by
  rw [overPost_comp, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow]; rfl

lemma overPost_app (q) (x : P) :
    ((c.overPost g a).app q).f 0 (Cx.single.mk 0 x) = (c.app q (a x)).val := rfl

end CDGASh.ConstMap

namespace TrayCoeffs
variable {A : TrayCoeffs S} {F : J ⥤ Scheme.{0}}
variable {R P : Type*} [CommRing R] [CommRing P]
variable (c : A.cdga.ConstMap R) (g : S.Map (etSites.pre F)) (a : P →+ R)

lemma single_post {j : J} {i : ℤ} (x : (Cell.single j).HEX F P i) :
    A.hSingle j i (c.fromEt g (Cell.single j) i ((Cell.single j).postEX F i a x)) =
      (CxSh.Arrow.ofHom (g.app j) ((c.app j).overPost (g.app j) a)).rg.H i
        (Cell.singleEX F P i j x) := by
  rw [CDGASh.ConstMap.overPost_rg, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    ← Cell.singleEX_postEX]
  exact c.single_fromEt g _

end TrayCoeffs

namespace Deep.PM

variable (p : ℕ) [Fact p.Prime] (L : ℕ) (n : ℕ)
variable {R : Type} [CommRing R] [FontaineBase p R]
variable {G : J ⥤ PairScheme} [Admissible p G]
variable (u : ValBase G R) (e : Cyclo p R) (j : J)

lemma scal_deg0 (s : Cut) (q) (x : PD p R s.len n) :
    (((scal p s n u).app j).app q x).val =
      equiv p ((input (G.obj j)).stalk q) s n
        (PD.map p s.len n (show R →+* (ValSite.small (G.obj j)).stalk q from
          ValSite.smallConst (u.π j) q) x) :=
  GA.Piece.ext (scal_stalk ..)

attribute [local irreducible] tray TraySh.U TraySh.U.map TraySh.U.base

variable (z : KummerRoot.On (p^n) (G.obj j).left)
variable (hz : z.ζ = Sp.adj ((G.obj j).hom ≫ u.π j) (e.z n))
variable (b : Γ((G.obj j).left, ⊤)ˣ)
include hz

lemma étRaw_kummer
    (a : ZMod (p^n) →+ PD p R L n)
    (ha : a 1 = PD.t L n e)
    (x : (Cell.single j).HEX (left G) (ZMod (p^n)) 1)
    (hx : Cell.singleEX (left G) _ 1 j x = -z.kummer b) :
    étRaw p (.fine L) n u (Cell.single j) 1
        ((Cell.single j).postEX (left G) 1 a x) =
      (vCoeffs p (.fine L) n G).dlogClass (L := L)
        (fun _ => vTray_at _ _ _ _) j
        (((anchorMap p (.fine L) n G).app j).log.gRawMap
          (ValSite.gCoordΓ .small b)) := by
  apply ((vCoeffs p (.fine L) n G).hSingle j 1).injective
  erw [étRaw, TrayCoeffs.single_post, hx, TrayCoeffs.hSingle_dlog]
  symm
  apply vTray_kummer p n L (u.π j) e z hz
  intro q
  rw [CDGASh.ConstMap.overPost_app, scal_deg0, ha, PD.map_t]

/-- Comparison for dlog. The compatibility `hz` requires that the root
of unity used to normalize Kummer comes from our chosen system. -/
theorem period_kummer
    (κ : (Cell.single j).ETZX (left G) p 1)
    (h : Cell.singleEX (left G) _ 1 j (κ n) = z.kummer b) :
    period p (.fine L) n u (Cell.single j) 1 ((-PD.t L ⊤ e) ⊗ₜ[ℤ_[p]] κ) =
      (vPlus p (.fine L) n G).dlogClass (L := L)
        ((vCoeffs p (.fine L) n G).plus_level L) j
        ((((basePlus p (.fine L) n G).res.app j).log.gRawMap
          (((anchorMap p (.fine L) n G).app j).log.gRawMap (ValSite.gCoordΓ .small b)))) := by
  rw [period_tmul, map_neg, PD.lower_t, neg_smul, ← smul_neg, ← map_neg,
    ét_eq_raw, Cell.coeffEX_apply, ← Cell.postEX_smulMap,
    ← AddMonoidHom.comp_apply (Cell.postEX ..),
    ← Cell.postEX_comp, étRaw_kummer p L n u e j z hz b]
  · exact (basePlus p (.fine L) n G).dlogClass _ _ j
      (((anchorMap p (.fine L) n G).app j).log.global_gRawMap
        (ValSite.gCoordΓ_small_global b))
  · change _ * PD.zmod _ _ _ _ 1 = _
    rw [map_one,mul_one]
  · rw [map_neg,h]; rfl

end Deep.PM
end OAI.NumberTheory.Transcendence
