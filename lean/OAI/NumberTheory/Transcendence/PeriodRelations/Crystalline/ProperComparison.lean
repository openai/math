module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.Evaluation
public import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
import OAI.NumberTheory.Transcendence.Geo.Log.SNCBundle

/-!
# Proper and nilpotent model comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry

universe u v
variable {p : ℕ} {J : Type u} [Category.{v} J]
  {k l R S : Type} [CommRing k] [CommRing l] [CommRing R] [CommRing S]

/-- Includes smooth schemes, and also the log case of relative SNC boundary. -/
inductive Clear : {R : Type} → [CommRing R] → Fam R → Prop where
  | strict {R : Type} [CommRing R] {X : Fam R}
      (hs : X.π.IsStrict) (hx : Smooth X.π.hom) : Clear X
  | boundary {R ι : Type} [CommRing R] {X : Fam R} {D : ι → X.X.IdealSheafData}
      (hx : X.Boundary D) : Clear X
  | bc {R S : Type} [CommRing R] [CommRing S] {X : Fam R} {Y : Fam S}
      (hx : Clear X) {σ : R →+* S} {f : Across σ Y X} (hf : f.IsBC) : Clear Y

lemma Clear.smooth {X : Fam R} (h : Clear X) : Smooth X.π.hom := by
  induction h with
  | strict _ hx => exact hx
  | boundary hx => exact hx.snc.smooth
  | bc _ hf ih => exact MorphismProperty.of_isPullback (P := @Smooth) hf.sq ih

lemma Clear.coord {X : Fam R} (h : Clear X) : X.π.HasCoord := by
  induction h with
  | strict hs hx => exact .of_strict hs (LogSch.units_isCancel _) hx
  | boundary hx =>
    induction hx using LogFam.Boundary.inductionOn with
    | case D f s => exact LogSch.hasCoord_ofDivisors f s
  | bc _ hf ih => exact hf.hasCoord ih

/-- Smooth finite type or its variant with normal-crossings log structure.
Quasi-separatedness stipulated. -/
structure Fair (X : Fam R) : Prop where
  clear : Clear X
  qc : QuasiCompact X.π.hom
  qs : QuasiSeparated X.π.hom

lemma Clear.fair {X : Fam R} (h : Clear X) (hp : IsProper X.π.hom) : Fair X :=
  ⟨h, inferInstance, inferInstance⟩

lemma Fair.bc {X : Fam R} {Y : Fam S} (h : Fair X) {σ : R →+* S} {f : Across σ Y X}
    (hf : f.IsBC) : Fair Y :=
  ⟨h.clear.bc hf, MorphismProperty.of_isPullback (P := @QuasiCompact) hf.sq h.qc,
    MorphismProperty.of_isPullback (P := @QuasiSeparated) hf.sq h.qs⟩

lemma fair_ordinary {X : SchFT R} (h : Smooth X.π) : Fair (ordinary X) :=
  ⟨.strict (LogSch.unitsMap_strict _) h, inferInstanceAs (QuasiCompact X.π),
    inferInstanceAs (QuasiSeparated X.π)⟩

/-- Conditions in the p-adically complete case. -/
structure Solid (p : ℕ) (R : Type) [CommRing R] : Prop where
  noeth : IsNoetherianRing R
  nt : IsSMulRegular R (p : R)
  complete : IsAdicComplete (Ideal.span {(p : R)}) R

namespace Diagram

variable {X : Diagram J R} {Y : Diagram J S} {σ : R →+* S}

def Nice (X : Diagram J R) : Prop := ∀ j, Fair (X.obj j)

def Proper (X : Diagram J R) : Prop := ∀ j, IsProper (X.obj j).π.hom

lemma Nice.bc (h : X.Nice) {f : DAcross σ Y X} (hf : f.IsBC) : Y.Nice :=
  fun _ => (h _).bc (hf.app _)

lemma Nice.fiber (h : X.Nice) (σ : R →+* S) : (X.fiber σ).Nice :=
  h.bc (X.cart σ)

lemma Proper.bc (h : X.Proper) {f : DAcross σ Y X} (hf : f.IsBC) : Y.Proper :=
  fun _ => MorphismProperty.of_isPullback (P := @IsProper) (hf.app _).sq (h _)

lemma Nice.coord (h : X.Nice) : X.Coord :=
  fun _ => (h _).clear.coord

lemma just_nice {X : SchFT R} (h : Smooth X.π) : (just X).Nice :=
  fun _ => fair_ordinary h

lemma just_proper {X : SchFT R} (h : IsProper X.π) : (just X).Proper :=
  fun _ => h

/-- A good model over either a p-adically complete base, or a p-nilpotent base. -/
structure Good (X : Diagram J R) (p : ℕ) : Prop where
  nice : X.Nice
  shape : (Solid p R ∧ X.Proper) ∨ IsNilpotent (p : R)

end Diagram

/-- De Rham base change and completion facts. -/
class Formation : Prop where
  flat {J : Type u} [Category.{v} J]
    {R S : Type} [CommRing R] [CommRing S] {X : Diagram J R} {Y : Diagram J S}
    (h : X.Nice) {σ : R →+* S} (flat : σ.Flat) {f : DAcross σ Y X} (hf : f.IsBC) :
    f.deRham.BC
  complete {J : Type u} [Category.{v} J]
    {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {X : Diagram J R}
    (h : X.Good p) : (X.complete p).Bij

variable {X : Diagram J R} {Y : Diagram J S} {σ : R →+* S}

lemma Diagram.Good.coord (h : X.Good p) : X.Coord := h.nice.coord

lemma Diagram.Good.complete_bc [Formation.{u,v}] [Fact p.Prime] (h : X.Good p) :
    (X.complete p).BC :=
  (Packet.Map.bc_iff (show Function.Bijective (X.complete p).scal from
    Function.bijective_id)).mpr (Formation.complete h)

lemma Solid.ofDomain (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [IsDomain R] [CharZero R] [IsNoetherianRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    Solid p R :=
  ⟨inferInstance, fun _ _ h => mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h, inferInstance⟩

lemma solid_witt (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [PerfectRing k p] : Solid p (WittVector p k) :=
  ⟨inferInstance, fun _ _ h => mul_left_cancel₀ (WittVector.p_nonzero _ _) h, inferInstance⟩

section
variable [Fact p.Prime] [Tray.Poincare.{0}] [Formation.{u,v}]

lemma Base.model_bc {A : Diagram J k} {a : Base p R k}
    (m : a.ModP) {d : DAcross a.red A X} (c : d.IsBC) (h : X.Good p) :
    (a.model d h.coord).BC :=
  (a.compare_bc d m c h.coord).comp h.complete_bc

lemma Base.model_bij {A : Diagram J k} {a : Base p R k}
    (m : a.ModP) {d : DAcross a.red A X} (c : d.IsBC) (h : X.Good p) :
    (a.model d h.coord).Bij :=
  (Packet.Map.bc_iff (show Function.Bijective _ from Function.bijective_id)).mp
    (model_bc m c h)
end

lemma witt.modP (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [CharP k p]
    [PerfectRing k p] : (witt p k).ModP :=
  ⟨WittVector.constantCoeff_surjective p, WittVector.ker_constantCoeff⟩

section

variable [Fact p.Prime] [Tray.Poincare.{0}] [CharP k p]

set_option maxHeartbeats 1000000 in
/-- Model comparison to crystalline cohomology, for ordinary schemes over W.
Under the hood this is also a comparison for log models and for cells
(see `Base.model`). -/
def DRtoH {X : SchFT (WittVector p k)} {A : SchFT k}
    (hx : Smooth X.π) (d : A.X ⟶ X.X)
    (w : d ≫ X.π = A.π ≫ Sp.map WittVector.constantCoeff)
    (i : ℤ) : (deRham _).g X i →ₗ[WittVector p k] H p A i :=
  ((witt p k).model (justMap _ d w) (Diagram.just_nice hx).coord).H () i

variable {X : SchFT (WittVector p k)} {A : SchFT k}
    (hx : Smooth X.π) (d : A.X ⟶ X.X)
    (w : d ≫ X.π = A.π ≫ Sp.map WittVector.constantCoeff)

attribute [local irreducible] DiffSpace.derived CxSh.god

omit [Tray.Poincare] in
lemma just_one (X : SchFT R) : (just X).deRham.one () = (deRham R).one X := rfl
omit [Tray.Poincare] in
lemma just_crys_one (A : SchFT k) : ((just A).crys p).one () = H.one p A := rfl

lemma DRtoH_eq (i : ℤ) (x) :
    DRtoH hx d w i x =
      ((witt p k).model (justMap _ d w) (Diagram.just_nice hx).coord).H () i x := rfl

lemma DRtoH_one : DRtoH hx d w 0 ((deRham _).one X) = H.one p _ := by
  rw [DRtoH_eq, ← just_one, ← just_crys_one]
  exact Packet.Map.one ..

omit [Tray.Poincare] in
lemma just_cup (X : SchFT R) {i j n : ℤ} (h : i+j=n) (x y) :
    (just X).deRham.mul (.internal () h) x y = (deRham _).cup X h x y := rfl
omit [Tray.Poincare] in
lemma just_crys_cup (A : SchFT k) {i j n : ℤ} (h : i+j=n) (x y) :
    ((just A).crys p).mul (.internal () h) x y = H.cup h x y := rfl

lemma DRtoH_cup {i j n : ℤ} (h : i+j=n) (x y) :
    DRtoH hx d w n ((deRham _).cup X h x y) =
      H.cup h (DRtoH hx d w i x) (DRtoH hx d w j y) := by
  rw [DRtoH_eq, DRtoH_eq, DRtoH_eq, ← just_cup X h x y, ← just_crys_cup A h]
  exact Packet.Map.mul ..

omit [Tray.Poincare] in
lemma just_map (σ : R →+* S) {X : SchFT R} {Y : SchFT S}
    (f : Y.X ⟶ X.X) (e : f ≫ X.π = Y.π ≫ Sp.map σ) (i x) :
    (justMap σ f e).deRham.H () i x = deRham.map σ f e i x := rfl

variable [CharP l p] {B : SchFT l}

attribute [local irreducible] Base.crystal Base.Arrow.pull

omit [Tray.Poincare] in
lemma just_crys_map (σ : k →+* l)
    (g : B.X ⟶ A.X) (e : g ≫ A.π = B.π ≫ Sp.map σ) (i x) :
    ((witt.map p σ).map (justMap σ g e)).H () i x = H.map p σ g e i x := rfl

lemma DRtoH_nat {Y : SchFT (WittVector p l)} (hy : Smooth Y.π)
    (c : B.X ⟶ Y.X) (v : c ≫ Y.π = B.π ≫ Sp.map WittVector.constantCoeff)
    (σ : k →+* l)
    (f : Y.X ⟶ X.X) (ef : f ≫ X.π = Y.π ≫ Sp.map (WittVector.map σ))
    (g : B.X ⟶ A.X) (eg : g ≫ A.π = B.π ≫ Sp.map σ)
    (sq : g ≫ d = c ≫ f) (i : ℤ) (x) :
    H.map p σ g eg i (DRtoH hx d w i x) =
      DRtoH hy c v i (deRham.map _ f ef i x) := by
  rw [DRtoH_eq, DRtoH_eq, ← just_crys_map, ← just_map _ f ef i x]
  have t := Packet.Map.congr (Base.model_nat (a := witt p k) (b := witt p l)
    (justMap _ d w) (Diagram.just_nice hx).coord
    (justMap _ c v) (Diagram.just_nice hy).coord
    (witt.map p σ) (justMap _ f ef) (justMap _ g eg) rfl
    (NatTrans.ext (funext fun _ => LogSch.toUnits_ext sq))) (.atObj () i) x
  exact t

end

lemma DRtoH_bij [Fact p.Prime] [Tray.Poincare.{0}] [Formation.{0,0}]
    {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {X : SchFT (WittVector p k)} {A : SchFT k}
    (hx : Smooth X.π) (hp : IsProper X.π)
    {d : A.X ⟶ X.X} (hd : IsPullback d A.π X.π (Sp.map WittVector.constantCoeff))
    (i : ℤ) : Function.Bijective (DRtoH hx d hd.w i) :=
  Base.model_bij (witt.modP p k) (just_cart hd)
    ⟨Diagram.just_nice hx, .inl ⟨solid_witt .., fun _ => hp⟩⟩ (.atObj () i)

/-! ## Inverting packet maps -/

namespace Packet.Map
variable {A : Packet J R} {B : Packet J S} {f : A.Map B}

lemma Bij.mono (h : f.Bij) : f.Mono := fun _ => (h _).injective

@[simp] lemma comp_s {T : Type} [CommRing T] {C : Packet J T}
    (g : B.Map C) (f : A.Map B) : (g.comp f).scal = g.scal.comp f.scal := rfl

namespace BC

variable (hf : f.BC) (σ : S →+* R) (s : σ.comp f.scal = .id _)

def inverse : B.Map A :=
  hf.lift A.id σ s

lemma inverse_comp : (hf.inverse σ s).comp f = A.id := hf.lift_comp ..

lemma comp_inverse (t : f.scal.comp σ = .id _) : f.comp (hf.inverse σ s) = B.id :=
  hf.cancel t (by rw [comp_assoc, inverse_comp, comp_id, id_comp])

lemma inverse_bc : (hf.inverse σ s).BC :=
  hf.lift_bc (g := A.id) ((bc_iff (show Function.Bijective _ from
    Function.bijective_id)).mpr fun _ => Function.bijective_id) _ _

variable {B : Packet J R} {f : A.Map B}

def inv (hf : f.BC) (s : f.scal = .id _) : B.Map A :=
  hf.inverse (.id _) (by simpa)

lemma inv_comp (hf : f.BC) (s : f.scal = .id _) :
    (hf.inv s).comp f = A.id := hf.inverse_comp ..

lemma comp_inv (hf : f.BC) (s : f.scal = .id _) :
    f.comp (hf.inv s) = B.id := hf.comp_inverse _ _ (by simpa)

lemma inv_bc (hf : f.BC) (s : f.scal = .id _) : (hf.inv s).BC :=
  hf.inverse_bc _ _

end BC
end Packet.Map

/-! ## Frobenius effect on de Rham classes -/

variable [Fact p.Prime] [CharP k p] [CharP l p]

/-- A Frobenius lift on the base. -/
structure Base.Frob (a : Base p R k) where
  σ : R →+* R
  comm : (frobenius k p).comp a.red = a.red.comp σ

namespace Base.Frob

variable {a : Base p R k} {b : Base p S l}

def arrow (F : a.Frob) : Arrow a a := ⟨F.σ, frobenius k p, F.comm⟩

def phi (F : a.Frob) (A : Diagram J k) : (a.packet A).Map (a.packet A) :=
  F.arrow.map (A.froben p)

lemma phi_s (F : a.Frob) (A : Diagram J k) : (F.phi A).scal = F.σ := rfl

lemma phi_nat (F : a.Frob) (G : b.Frob) (α : Arrow a b)
    (s : α.scal.comp F.σ = G.σ.comp α.scal)
    {A : Diagram J k} {B : Diagram J l} (f : DAcross α.res B A) :
    (α.map f).comp (F.phi A) = (G.phi B).comp (α.map f) :=
  Arrow.map_square s (Diagram.froben_nat p f).symm

end Base.Frob

def witt.frob (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [CharP k p] :
    (witt p k).Frob :=
  ⟨sigma p k, (witt.map p (frobenius k p)).comm⟩

section
omit [Fact p.Prime] [CharP k p] [CharP l p]

namespace Base.ModP

variable {a : Base p R k} {b : Base p S l}

def lift (m : a.ModP) (σ : R →+* l) (h : (p : l) = 0) : k →+* l :=
  RingHom.liftOfRightInverse _ _ m.surj.hasRightInverse.choose_spec ⟨σ, by
    rw [m.ker, Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr (by rw [map_natCast, h])⟩

lemma lift_comp (m : a.ModP) (σ : R →+* l) (h : (p : l) = 0) :
    (m.lift σ h).comp a.red = σ :=
  RingHom.liftOfRightInverse_comp ..

def arrow (m : a.ModP) (b : Base p S l) (τ : R →+* S) : Arrow a b :=
  ⟨τ, m.lift (b.red.comp τ) b.kill, m.lift_comp ..⟩

end Base.ModP
end

namespace Base.Frob

variable [Tray.Poincare.{0}] [Formation.{u,v}]
    {a : Base p R k} {b : Base p S l}
    (F : a.Frob) (m : a.ModP) (h : X.Good p)

open Packet.Map

def modelPhi : X.deRham.Map X.deRham :=
  ((model_bc m (X.cart a.red) h).inv rfl).comp
    ((F.phi _).comp (a.model (X.proj a.red) h.coord))

lemma modelPhi_s : (F.modelPhi m h).scal = F.σ := rfl

lemma modelPhi_canonical :
    (a.model (X.proj a.red) h.coord).comp (F.modelPhi m h) =
      (F.phi _).comp (a.model (X.proj a.red) h.coord) := by
  rw [modelPhi, ← comp_assoc, (model_bc m (X.cart a.red) h).comp_inv rfl, id_comp]

/-- More generally characterize the Frobenius of X after mapping X →
crystalline cohomology, even after change of base. -/
lemma modelPhi_eval_map (G : b.Frob) (hy : Y.Coord)
    (f : DAcross σ Y X) (s : σ.comp F.σ = G.σ.comp σ)
    {B : Diagram J l} (d : DAcross b.red B Y) :
    (b.model d hy).comp (f.deRham.comp (F.modelPhi m h)) =
      (G.phi _).comp ((b.model d hy).comp f.deRham) := by
  let α := m.arrow b σ
  let g := cartLift (X.cart a.red) (f.trans d) α.res α.comm
  rw [← comp_assoc, ← model_nat (X.proj _) h.coord d hy α f g rfl (cartLift_comp ..),
    comp_assoc, modelPhi_canonical, ← comp_assoc, phi_nat F G α s, comp_assoc]

lemma modelPhi_eval {A : Diagram J k} (d : DAcross a.red A X) :
    (a.model d h.coord).comp (F.modelPhi m h) =
      (F.phi _).comp (a.model d h.coord) := by
  have e := F.modelPhi_eval_map m h F h.coord (.refl X) rfl d
  rwa [DAcross.deRham_id rfl rfl, id_comp, comp_id] at e

lemma modelPhi_nat (G : b.Frob) (n : b.ModP) (hy : Y.Good p)
    (f : DAcross σ Y X) (s : σ.comp F.σ = G.σ.comp σ) :
    f.deRham.comp (F.modelPhi m h) = (G.modelPhi n hy).comp f.deRham :=
  (model_bij n (Y.cart _) hy).mono.cancel s (by
    rw [modelPhi_eval_map F m h G _ f s, ← comp_assoc, ← modelPhi_canonical,
      comp_assoc])

end Base.Frob

/-! ## Ordinary schemes -/

section
variable [Tray.Poincare.{0}] [Formation.{0,0}]
    {a : Base p R k} {b : Base p S l}
    {X : SchFT R} {Y : SchFT S}
    (F : a.Frob) (m : a.ModP) (h : (just X).Good p)

def modelPhi (i : ℤ) : (deRham R).g X i →ₛₗ[F.σ] (deRham R).g X i :=
  (F.modelPhi m h).H () i

lemma modelPhi_eq (i x) : modelPhi F m h i x = (F.modelPhi m h).H () i x := rfl

attribute [local irreducible] DiffSpace.derived Base.crystal Base.Arrow.pull

lemma modelPhi_nat (G : b.Frob) (n : b.ModP) (hy : (just Y).Good p)
    (σ : R →+* S) (s : σ.comp F.σ = G.σ.comp σ)
    (f : Y.X ⟶ X.X) (w : f ≫ X.π = Y.π ≫ Sp.map σ)
    (i x) :
    deRham.map σ f w i (modelPhi F m h i x) =
      modelPhi G n hy i (deRham.map σ f w i x) := by
  rw [modelPhi_eq, modelPhi_eq, ← just_map, ← just_map σ f w i x]
  exact Packet.Map.congr (F.modelPhi_nat m h G n hy (justMap σ f w) s) (.atObj () i) x

lemma DRtoH_modelPhi [PerfectRing k p]
    {X : SchFT (WittVector p k)} {A : SchFT k}
    (hx : Smooth X.π) (h : (just X).Good p)
    (d : A.X ⟶ X.X) (w : d ≫ X.π = A.π ≫ Sp.map WittVector.constantCoeff)
    (i x) :
    DRtoH hx d w i (modelPhi (witt.frob p k) (witt.modP p k) h i x) =
      H.phi p A i (DRtoH hx d w i x) := by
  rw [← just_phi, DRtoH_eq, DRtoH_eq, modelPhi_eq]
  exact Packet.Map.congr
    ((witt.frob p k).modelPhi_eval (witt.modP p k) h (justMap _ d w)) (.atObj () i) x

end

lemma good_witt {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {X : SchFT (WittVector p k)} (hs : Smooth X.π) (hp : IsProper X.π) :
    (just X).Good p :=
  ⟨Diagram.just_nice hs, .inl ⟨solid_witt .., Diagram.just_proper hp⟩⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
