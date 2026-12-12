module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShellClass
public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageComplex
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Betti marking at a beacon

`Beacon.center`: attach a `CubeShell` at the center (Zariski topology);
naturality in beacon.
`Beacon.anShell`: pullback of that `CubeShell` to the complex analytic fiber.

The center (origin of the affine parameter) need not be smooth. We
mark nearby fibers by lifting a Betti class across a neighborhood.
`Beacon.Shines` says a Betti class on the family over a region
containing 0 specializes to the shell class at 0.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {R S : Type} [CommRing R] [CommRing S]

abbrev zariski (B : Scheme.{0}) : SFT B ⥤ TopCat :=
  SFT.forget B ⋙ Scheme.forgetToTop

def centerSpace (R : Type) [CommRing R] : SFT (Sp R[X]) ⥤ TopCat where
  obj Y := TopCat.of (zeroFiber Y)
  map f := TopCat.ofHom ⟨fun x => ⟨f.hom x, mapsTo_zeroFiber f x.2⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def centerInc (R : Type) [CommRing R] : centerSpace R ⟶ zariski _ where
  app _ := TopCat.ofHom ⟨_, continuous_subtype_val⟩
  naturality _ _ _ := rfl

lemma closedEmbedding_centerInc (Y : SFT (Sp R[X])) :
    Topology.IsClosedEmbedding ((centerInc R).app Y) :=
  (closed_zeroFiber Y).isClosedEmbedding_subtypeVal

section
variable {J : Type*} [Category* J] {D : J ⥤ TopCat.{0}}
  {F : J ⥤ SFT (Sp R[X])}

def toCenter (u : D ⟶ F ⋙ zariski _)
    (h : ∀ i x, (u.app i x : (F.obj i).X) ∈ zeroFiber (F.obj i)) :
    D ⟶ F ⋙ centerSpace R where
  app i := TopCat.ofHom ⟨fun x => ⟨u.app i x, h i x⟩, (u.app i).hom.continuous.subtype_mk _⟩
  naturality _ _ f := by
    ext x
    apply Subtype.ext
    exact congrArg (fun g => g.hom x) (u.naturality f)

variable {G : J ⥤ SFT (Sp S[X])}
  {g : R[X] →+* S[X]} (a : SFT.CartNat (Sp.map g) G F)

def cartZariski : G ⋙ zariski _ ⟶ F ⋙ zariski _ where
  app i := Scheme.forgetToTop.map (a.app i).hom
  naturality _ _ f := congrArg Scheme.forgetToTop.map (a.naturality f)

def centerMap (hg : X ∣ g X) :
    G ⋙ centerSpace S ⟶ F ⋙ centerSpace R :=
  toCenter (Functor.whiskerLeft G (centerInc S) ≫ cartZariski a)
    (fun i x => mapsTo_zeroFiber_cart (a.app i) hg x.2)

lemma centerMap_apply (hg : X ∣ g X) (i) (x) :
    ((centerMap a hg).app i x).val = (a.app i).hom x.val := rfl

lemma centerMap_comm (hg : X ∣ g X) :
    centerMap a hg ≫ Functor.whiskerLeft F (centerInc _) =
      Functor.whiskerLeft G (centerInc _) ≫ cartZariski a := rfl

end

variable {ι : Type} {F : Cube ι ⥤ SFT (Sp R[X])} {r : ℕ}

namespace CubeShell

variable {D E : Cube ι ⥤ TopCat.{0}}

def pullback (s : CubeShell r D) (u : E ⟶ D) : CubeShell r E where
  shell := s.shell.pull (u.app Cube.empty).hom
  bound i x := by
    rw [s.shell.pull_front]
    have e : (u.app _).hom (E.map (Cube.stop (Cube.one i)) x) =
        D.map (Cube.stop (.one i)) ((u.app _).hom x) :=
      congrArg (fun g => g.hom x) (u.naturality (Cube.stop (.one i)))
    rw [Set.mem_preimage, e]
    exact s.bound i _

lemma pullback_maps (s : CubeShell r D) (u : E ⟶ D) :
    (s.pullback u).shell.Maps s.shell (u.app Cube.empty).hom :=
  s.shell.maps_pull _

end CubeShell

namespace Beacon

/-- Center marking. -/
def center (b : Beacon F r) : CubeShell r (F ⋙ centerSpace R) where
  shell := b.shell ((centerInc R).app (F.obj Cube.empty)).hom (fun x => x.2)
  bound i x := Shell.zero_subset_front _ (b.boundary i x.2)

lemma center_face (b : Beacon F r) (i) :
    b.center.shell.face i = Subtype.val ⁻¹' b.face i := rfl

lemma center_baseChange (b : Beacon F r)
    {G : Cube ι ⥤ SFT (Sp S[X])} {g : R[X] →+* S[X]}
    (a : SFT.CartNat (Sp.map g) G F) (hg : X ∣ g X) :
    (b.baseChange a hg).center = b.center.pullback (centerMap a hg) := rfl

lemma center_maps (b : Beacon F r)
    {G : Cube ι ⥤ SFT (Sp S[X])} {g : R[X] →+* S[X]}
    (a : SFT.CartNat (Sp.map g) G F) (hg : X ∣ g X) :
    (b.baseChange a hg).center.shell.Maps b.center.shell
      ((centerMap a hg).app Cube.empty).hom :=
  b.center.pullback_maps _

end Beacon

/-! ## Analytic fiber -/

abbrev qCenter := Sp.qLine 0

def anSupport {B : Scheme.{0}} (s : B.pt ℂ) : SFT.anFunctor s ⟶ zariski B where
  app Y := TopCat.ofHom (Y.π.anSupport s)
  naturality _ _ _ := rfl

lemma mem_zeroFiber_support (Y : SFT (Sp ℚ[X])) (x : Y.pt qCenter) :
    x.1.support ∈ zeroFiber Y := by
  change X ∈ (Y.π x.1.support).asIdeal
  rw [← Scheme.pt.support_pt, x.2]
  apply not_not.mp
  intro e
  exact (Sp.complex_support_mem qCenter X).mp e (by simp [qCenter, Sp.qLine_apply])

def anCenter : SFT.anFunctor qCenter ⟶ centerSpace ℚ :=
  toCenter (F := 𝟭 _) (anSupport qCenter) mem_zeroFiber_support

lemma anCenter_inc : anCenter ≫ centerInc ℚ = anSupport qCenter := rfl

/-- View cohomology on a cubical cell as cohomology on the base cube. -/
def onCube [LinearOrder ι] [Fintype ι]
    {J : Type*} [Category* J] (G : Cube ι ⥤ J) (P : Jᵒᵖ ⥤ Cx) (i : ℤ) :
    ((Cube.cell G).coh P).H i ≃+ ((Cube.baseCell ι).coh (G.op ⋙ P)).H i :=
  Cx.isoHEquiv ((Cube.baseCell ι).cohMapIso G P) i

lemma onCube_nat [LinearOrder ι] [Fintype ι]
    {J : Type*} [Category* J] (G : Cube ι ⥤ J)
    {P : Jᵒᵖ ⥤ Cx} {Q : Jᵒᵖ ⥤ Cx}
    (u : Cx.NatX P Q) (i : ℤ) (x) :
    onCube G Q i (((Cube.cell G).cohNat u).H i x) =
      ((Cube.baseCell ι).cohNat (u.whisker G.op)).H i (onCube G P i x) :=
  Shell.Hsq (Cell.cohMapIso_nat ..) x

/-- Probe by the standard parameter on a region. -/
def qProbe (U : Set ℂ) : C(U, (Sp ℚ[X]).pt ℂ) :=
  ⟨fun z => Sp.qLine z, Sp.qLine.continuous.comp continuous_subtype_val⟩

namespace Beacon

variable {G : Cube ι ⥤ SFT (Sp ℚ[X])} (b : Beacon G r)

def anShell : CubeShell r (G ⋙ SFT.anFunctor qCenter) :=
  b.center.pullback (Functor.whiskerLeft G anCenter)

lemma anShell_face (i) :
    b.anShell.shell.face i = {x | x.1.support ∈ b.face i} := rfl

open Betti

variable [LinearOrder ι] [Fintype ι]
variable {A B : Type} [CommRing A] [CommRing B]

def Spark (x : (Cube.cell G).HB qCenter A r) : Prop :=
  b.anShell.IsMark (cochains A) (constClass Unit (1 : A))
    (onCube G (via (SFT.anFunctor qCenter) A) r x)

lemma Spark.post {b : Beacon G r} {x : (Cube.cell G).HB qCenter A r}
    (h : b.Spark x) (f : A →+* B) :
    b.Spark ((Cube.cell G).postS (SFT.anFunctor qCenter) r f.toAddMonoidHom x) := by
  unfold Spark at h ⊢
  rw [Cell.postS_apply, onCube_nat]
  let u : Cx.NatX (cochains A) (cochains B) := viaPost (𝟭 _) f.toAddMonoidHom
  have hu : (Shell.atSpace u Unit).H 0 (constClass Unit (1 : A)) =
      constClass Unit (1 : B) := by
    change (Betti.post Unit f.toAddMonoidHom).H 0 _ = _
    rw [post_constClass]
    exact congrArg (constClass Unit) (map_one f)
  exact h.post u hu

variable {U V : Set ℂ}

/-- A class on a region specializing to the spark. -/
def Shines (hU : 0 ∈ U) (x : (Cube.cell G).probeB (qProbe U) A r) : Prop :=
  b.Spark ((Cube.cell G).evB A r (qProbe U) ⟨0, hU⟩ rfl x)

variable {b} {hU : 0 ∈ U} {x : (Cube.cell G).probeB (qProbe U) A r}

lemma Shines.post (h : b.Shines hU x) (f : A →+* B) :
    b.Shines hU ((Cube.cell G).postS (SFT.anProbe (qProbe U)) r f.toAddMonoidHom x) := by
  unfold Shines
  rw [← Cell.postS_evB]
  exact Spark.post h f

lemma Shines.res (h : b.Shines hU x) (hV : 0 ∈ V) (i : V ⊆ U) :
    b.Shines hV ((Cube.cell G).resB A r (qProbe V) (qProbe U)
      (ContinuousMap.inclusion i) (fun _ => rfl) x) := by
  unfold Shines
  erw [Cell.evB_resB]
  exact h

end Beacon

namespace Stage

variable (T : Stage)

def region : Set ℂ := Metric.closedBall 0 (3 * (T.a : ℝ))

lemma mem_region {z : ℂ} : z ∈ T.region ↔ ‖z‖ ≤ 3 * (T.a : ℝ) := by
  rw [region, Metric.mem_closedBall, dist_zero_right]

lemma cusp_region {z : ℂ} (h : ‖z‖ < 2 * (T.a : ℝ)) : z ∈ T.region := by
  have : 0 < (T.a : ℝ) := T.base.pos_real
  rw [T.mem_region]
  linarith

lemma zero_region : 0 ∈ T.region :=
  T.cusp_region (by rw [norm_zero]; exact mul_pos (by norm_num) T.base.pos_real)

lemma anchor_region : (T.a : ℂ) ∈ T.region := by
  apply T.cusp_region
  change ‖(T.base.a : ℂ)‖ < 2 * (T.base.a : ℝ)
  rw [T.base.norm_a]
  linarith [T.base.pos_real]

lemma path_region {z w : T.base.plane} {p : Path z w}
    (h : T.base.InCusp p) (t) : (p t : ℂ) ∈ T.region :=
  T.cusp_region (h t)

abbrev BeamSpace (A : Type) [CommRing A] :=
  (T.atChart T.C.aff).probeB (qProbe T.region) A T.r

abbrev Beam {A : Type} [CommRing A] (x : T.BeamSpace A) :=
  T.beacon.Shines T.zero_region x

end Stage

end OAI.NumberTheory.Transcendence.MumfordTate.M
