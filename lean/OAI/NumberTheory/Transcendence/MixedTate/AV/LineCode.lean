module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Code
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# The code of a line bundle

A line bundle (with discontinuous framing, in the `LineBundle` API)
gives a code with Gm coefficients, describing its torsor of frames.
Sections of the code are precisely nowhere-vanishing regular sections
of the line bundle.
We use evaluation at local points: along ring maps between local rings
the value of a regular section changes according to the cocycle.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [IsLocalRing R] [IsLocalRing S] [IsLocalRing T]

section

variable {X Y Z : Scheme.{0}}

namespace AlgebraicGeometry.Scheme

def Hom.rawUnitMap (f : X ⟶ Y) : Y.Rawˣ →* X.Rawˣ := Units.map f.rawMap

@[simp] lemma Hom.val_rawUnitMap (f : X ⟶ Y) (u : Y.Rawˣ) :
    (f.rawUnitMap u).val = f.rawMap u := rfl

def pt.evalU (x : X.pt R) : X.Rawˣ →* Rˣ := Units.map x.eval

@[simp] lemma pt.val_evalU (x : X.pt R) (u : X.Rawˣ) :
    (x.evalU u).val = x.eval u := rfl

lemma pt.evalU_pt (x : X.pt R) (f : X ⟶ Y) (u : Y.Rawˣ) :
    (f.pt x).evalU u = x.evalU (f.rawUnitMap u) :=
  Units.ext (x.eval_pt ..)

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line}

lemma existsTravel (L : X.Line) (x : X.pt R) (φ : R →+* S) :
    ∃ a : Sˣ, ∀ s : X.Raw, L.RegAt x.support s →
      (x.map φ).eval s = a * φ (x.eval s) := by
  obtain ⟨u,hu⟩ := L.exists_frame' x.support
  refine ⟨(x.map φ).evalU u * Units.map φ (x.evalU (u⁻¹)), fun s hs => ?_⟩
  have h := x.eval_map_of_reg φ _ (hu.frame_iff'.mp hs)
  rw [map_mul x.eval,map_mul φ] at h
  simp only [Units.val_mul,Scheme.pt.val_evalU,Units.coe_map]
  change _ = (x.map φ).eval u * φ (x.eval (u⁻¹).val) * _
  rw [mul_assoc,← h,← map_mul,Units.mul_inv_cancel_left]

/-- Travel multiplier for coordinates of regular sections when moving
a local-ring point along a map to another local ring. -/
def travel (L : X.Line) (x : X.pt R) (φ : R →+* S) : Sˣ :=
  (existsTravel L x φ).choose

lemma eval_travel (x : X.pt R) (φ : R →+* S) {s : X.Raw} (hs : L.RegAt x.support s) :
    (x.map φ).eval s = L.travel x φ * φ (x.eval s) :=
  (existsTravel L x φ).choose_spec _ hs

lemma evalU_travel (x : X.pt R) (φ : R →+* S) {u : X.Rawˣ} (hu : L.RegAt x.support u.val) :
    (x.map φ).evalU u = L.travel x φ * Units.map φ (x.evalU u) :=
  Units.ext (eval_travel x φ hu)

lemma regAt_move (x : X.pt R) (φ : R →+* S) {s : X.Raw} (hs : L.RegAt x.support s) :
    L.RegAt (x.map φ).support s := by
  obtain ⟨U,hx,hU⟩ := hs.exists_regOn
  exact hU ((x.specializes_support_map φ).mem_open U.isOpen hx)

lemma travel_comp (L : X.Line) (x : X.pt R) (φ : R →+* S) (ψ : S →+* T) :
    L.travel x (ψ.comp φ) =
      L.travel (x.map φ) ψ * Units.map ψ (L.travel x φ) := by
  obtain ⟨u,hu⟩ := L.exists_frame' x.support
  apply mul_right_cancel (b := Units.map (ψ.comp φ) (x.evalU u))
  rw [← evalU_travel _ _ hu,← x.map_map,evalU_travel _ _ (regAt_move x φ hu),
    evalU_travel _ _ hu,map_mul,← mul_assoc]
  rfl

@[simp] lemma travel_local (L : X.Line) (x : X.pt R) (φ : R →+* S) [IsLocalHom φ] :
    L.travel x φ = 1 := by
  obtain ⟨u,hu⟩ := L.exists_frame' x.support
  apply mul_right_cancel (b := Units.map φ (x.evalU u))
  rw [← evalU_travel _ _ hu,one_mul]
  exact Units.ext (x.eval_map ..)

lemma travel_pull (L : Y.Line) (f : X ⟶ Y) (x : X.pt R) (φ : R →+* S) :
    (f.lineMap L).travel x φ = L.travel (f.pt x) φ := by
  obtain ⟨u,hu⟩ := L.exists_frame' (f.pt x).support
  apply mul_right_cancel (b := Units.map φ ((f.pt x).evalU u))
  rw [← evalU_travel _ _ hu,← Scheme.pt.pt_map,Scheme.pt.evalU_pt,Scheme.pt.evalU_pt]
  rw [Scheme.pt.support_pt] at hu
  exact (evalU_travel _ _ (u := f.rawUnitMap u) (hu.pull ..)).symm

@[simp] lemma travel_mul (L M : X.Line) (x : X.pt R) (φ : R →+* S) :
    (L*M).travel x φ = L.travel x φ * M.travel x φ := by
  obtain ⟨u,hu⟩ := L.exists_frame' x.support
  obtain ⟨v,hv⟩ := M.exists_frame' x.support
  apply mul_right_cancel (b := Units.map φ (x.evalU (u*v)))
  rw [← evalU_travel _ _ (u := u*v) (hu.mul hv), map_mul, map_mul (x.evalU), map_mul,
    evalU_travel _ _ hu, evalU_travel _ _ hv,mul_mul_mul_comm]

def travelHom (x : X.pt R) (φ : R →+* S) : X.Line →* Sˣ :=
  MonoidHom.mk' (fun L => L.travel x φ) (by intros; simp)

@[simp] lemma travelHom_apply (L : X.Line) (x : X.pt R) (φ : R →+* S) :
    travelHom x φ L = L.travel x φ := rfl

@[simp] lemma travel_one (x : X.pt R) (φ : R →+* S) :
    travel (1 : X.Line) x φ = 1 := map_one (travelHom x φ)

@[simp] lemma travel_div (L M : X.Line) (x : X.pt R) (φ : R →+* S) :
    (L/M).travel x φ = L.travel x φ / M.travel x φ := map_div (travelHom x φ) _ _

end OAI.NumberTheory.Transcendence.LineBundle

end

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [CommRing k] {X Y : SFT (Sp k)} {s : (Sp k).pt R} {t : (Sp k).pt S}

section
omit [IsLocalRing R] [IsLocalRing S]

def gmOf (s : (Sp k).pt R) (a : Rˣ) : (GmGroup k).pt s := (gmPt s).symm (.ofMul a)
def gmUnit (g : (GmGroup k).pt s) : Rˣ := (gmPt s g).toMul

@[simp] lemma gmPt_of (s : (Sp k).pt R) (a : Rˣ) :
    gmPt s (gmOf s a) = .ofMul a := (gmPt s).apply_symm_apply _

@[simp] lemma gmUnit_of (s : (Sp k).pt R) (a : Rˣ) : gmUnit (gmOf s a) = a := by simp [gmUnit]

@[simp] lemma gmOf_unit (g : (GmGroup k).pt s) : gmOf s (gmUnit g) = g :=
  (gmPt s).symm_apply_apply g

lemma gmOf_injective : Function.Injective (gmOf s) :=
  Function.LeftInverse.injective (gmUnit_of s)

lemma gmUnit_injective : Function.Injective (gmUnit (s := s)) :=
  Function.LeftInverse.injective (gmOf_unit (s := s))

@[simp] lemma gmOf_one : gmOf s 1 = 0 := map_zero (gmPt s).symm
@[simp] lemma gmOf_mul (a b : Rˣ) : gmOf s (a*b) = gmOf s a + gmOf s b :=
  map_add (gmPt s).symm _ _
@[simp] lemma gmOf_div (a b : Rˣ) : gmOf s (a/b) = gmOf s a - gmOf s b :=
  map_sub (gmPt s).symm _ _
@[simp] lemma gmOf_inv (a : Rˣ) : gmOf s a⁻¹ = -gmOf s a := map_neg (gmPt s).symm _

@[simp] lemma gmOf_pow (a : Rˣ) (n : ℕ) : gmOf s (a^n) = n • gmOf s a :=
  map_nsmul (gmPt s).symm _ _
@[simp] lemma gmOf_zpow (a : Rˣ) (n : ℤ) : gmOf s (a^n) = n • gmOf s a :=
  map_zsmul (gmPt s).symm _ _

variable (g h : (GmGroup k).pt s)
@[simp] lemma gmUnit_zero : gmUnit (0 : (GmGroup k).pt s) = 1 := by simp [gmUnit]
@[simp] lemma gmUnit_add : gmUnit (g+h) = gmUnit g * gmUnit h := by simp [gmUnit]
@[simp] lemma gmUnit_sub : gmUnit (g-h) = gmUnit g / gmUnit h := by simp [gmUnit]
@[simp] lemma gmUnit_neg : gmUnit (-g) = (gmUnit g)⁻¹ := by simp [gmUnit]
@[simp] lemma gmUnit_nsmul (n : ℕ) : gmUnit (n • g) = gmUnit g ^ n := by simp [gmUnit]
@[simp] lemma gmUnit_zsmul (n : ℤ) : gmUnit (n • g) = gmUnit g ^ n := by simp [gmUnit]

@[simp] lemma gmUnit_map (φ : R →+* S) (e : s.map φ = t) :
    gmUnit ((GmGroup k).map φ e g) = Units.map φ (gmUnit g) := by simp [gmUnit]

@[simp] lemma map_gmOf (φ : R →+* S) (e : s.map φ = t) (a : Rˣ) :
    (GmGroup k).map φ e (gmOf s a) = gmOf t (Units.map φ a) := gmUnit_injective (by simp)

end

/-- Frame torsor of a line bundle. -/
def lineCode (X : SFT (Sp k)) (L : X.X.Line) : (GmGroup k).Code X where
  val φ _ x := gmOf _ (L.travel x.val φ)
  cocycle := by intros; simp [LineBundle.travel_comp]

@[simp] lemma lineCode_val (L : X.X.Line) (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) :
    (lineCode X L).val φ h x = gmOf t (L.travel x.val φ) := rfl

lemma lineCode_pull (f : Y ⟶ X) (L : X.X.Line) :
    lineCode Y (f.hom.lineMap L) = (lineCode X L).pull f := by
  ext1; simp [LineBundle.travel_pull]
  rfl

@[simp] lemma lineCode_mul (L M : X.X.Line) :
    lineCode X (L*M) = lineCode X L + lineCode X M := by ext1; simp

def lineCodeHom (X : SFT (Sp k)) : Additive X.X.Line →+ (GmGroup k).Code X :=
  AddMonoidHom.mk' (fun L => lineCode X L.toMul) (by simp)

@[simp] lemma lineCodeHom_apply (L : Additive X.X.Line) :
    lineCodeHom X L = lineCode X L.toMul := rfl

@[simp] lemma lineCode_one (X : SFT (Sp k)) : lineCode X 1 = 0 := by ext1; simp
@[simp] lemma lineCode_inv (L : X.X.Line) : lineCode X L⁻¹ = -lineCode X L :=
  by simpa using map_neg (lineCodeHom X) (.ofMul L)
@[simp] lemma lineCode_div (L M : X.X.Line) :
    lineCode X (L/M) = lineCode X L - lineCode X M :=
  by simpa using map_sub (lineCodeHom X) (.ofMul L) (.ofMul M)

@[simp] lemma lineCode_pow (L : X.X.Line) (n : ℕ) :
    lineCode X (L^n) = n • lineCode X L := by
  simpa using map_nsmul (lineCodeHom X) n (.ofMul L)

@[simp] lemma lineCode_zpow (L : X.X.Line) (n : ℤ) :
    lineCode X (L^n) = n • lineCode X L := by
  simpa using map_zsmul (lineCodeHom X) n (.ofMul L)

def unitCochain (X : SFT (Sp k)) (u : X.X.Rawˣ) : (GmGroup k).Cochain X :=
  ⟨fun x => gmOf _ (x.val.evalU u)⟩

@[simp] lemma unitCochain_val (u : X.X.Rawˣ) (x : X.pt s) :
    (unitCochain X u).val x = gmOf s (x.val.evalU u) := rfl

lemma unitCochain_pull (f : Y ⟶ X) (u : X.X.Rawˣ) :
    unitCochain Y (f.hom.rawUnitMap u) = (unitCochain X u).pull f := by
  ext1; rw [unitCochain_val,← Scheme.pt.evalU_pt]; rfl

@[simp] lemma unitCochain_mul (u v : X.X.Rawˣ) :
    unitCochain X (u*v) = unitCochain X u + unitCochain X v := by ext1; simp

@[simp] lemma unitCochain_one (X : SFT (Sp k)) : unitCochain X 1 = 0 := by ext1; simp

@[simp] lemma unitCochain_div (u v : X.X.Rawˣ) :
    unitCochain X (u/v) = unitCochain X u - unitCochain X v := by ext1; simp

variable {L : X.X.Line} {u : X.X.Rawˣ}

lemma unitCochain_local (φ : R →+* S) (e : s.map φ = t) (x : X.pt s)
    (hu : L.RegAt x.val.support u.val) :
    (unitCochain X u).d.val φ e x = (lineCode X L).val φ e x := by
  rw [Cochain.d_val]
  simp [LineBundle.evalU_travel _ _ hu]

lemma unitCochain_section (hu : L.Reg u.val) :
    (unitCochain X u).d = lineCode X L := by
  ext1; exact unitCochain_local _ _ _ (hu _)

lemma lineCode_principal (u : X.X.Rawˣ) :
    lineCode X (X.X.principalLine u) = (unitCochain X u).d :=
  (unitCochain_section (X.X.reg_principalLine u)).symm

lemma unitCochain_section_pull (f : Y ⟶ X)
    (hu : L.RegOn (Set.range f.hom) u.val) :
    ((unitCochain X u).pull f).d = (lineCode X L).pull f := by
  rw [Cochain.d_pull]
  ext1
  rename_i _ _ _ y
  rw [Code.pull_val,Code.pull_val]
  apply unitCochain_local
  exact hu ⟨y.val.support,rfl⟩

variable [IsLocallyNoetherian (Sp k)]

lemma lineCode_zlt (X : SFT (Sp k)) (L : X.X.Line) : (lineCode X L).ZLT := by
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨U,hx,hU⟩ := hu.exists_regOn
  exact ⟨U,hx,_,unitCochain_section_pull (u := u) _ (by rw [SFT.openImm_hom, Scheme.Opens.range_ι]; exact hU)⟩

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.AGp

variable {B : Scheme.{0}} {G : AGp B} {X Y : SFT B} {s : B.pt R}

def osBase (X : SFT B) (x : X.X) := X.π.pt (X.X.ptOs x)
def osPoint (X : SFT B) (x : X.X) : X.pt (osBase X x) := ⟨X.X.ptOs x,rfl⟩

lemma map_osBase (x : X.pt s) : (osBase X x.val.support).map x.val.evalOs = s := by
  rw [osBase, ← Scheme.pt.pt_map,x.val.ptOs_map_evalOs,x.property]

lemma transfer_osPoint (x : X.pt s) :
    transferPt X _ (map_osBase x) (osPoint X x.val.support) = x :=
  Subtype.ext x.val.ptOs_map_evalOs

lemma raw_ext {a b : X.X.Raw}
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : B.pt R} (x : X.pt s),
      x.val.eval a = x.val.eval b) : a = b :=
  funext fun x => by simpa [osPoint] using h (osPoint X x)

namespace Cochain

/-- Naturality at least under local ring homomorphisms. -/
structure Local (b : G.Cochain X) : Prop where
  map {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : B.pt R} {t : B.pt S} (φ : R →+* S) [IsLocalHom φ]
    (h : s.map φ = t) (x : X.pt s) :
    b.val (transferPt _ φ h x) = G.map φ h (b.val x)

def rawMap (b : G.Cochain X) (a : G.alg.X.Raw) : X.X.Raw :=
  fun x => (b.val (osPoint X x)).val.eval a

variable {b : G.Cochain X}

lemma Local.pull (h : b.Local) (f : Y ⟶ X) : (b.pull f).Local := by
  constructor; intros; rw [pull_val,pt_transferPt,h.map]; rfl

lemma Local.eval (h : b.Local) (x : X.pt s) (a : G.alg.X.Raw) :
    x.val.eval (b.rawMap a) = (b.val x).val.eval a := by
  rw [x.val.eval_def]
  unfold rawMap
  have e := h.map _ (map_osBase x) (osPoint X x.val.support)
  rw [transfer_osPoint] at e
  rw [e, val_map, Scheme.pt.eval_map]

lemma Local.rawMap_pull (h : b.Local) (f : Y ⟶ X) (a : G.alg.X.Raw) :
    (b.pull f).rawMap a = f.hom.rawMap (b.rawMap a) :=
  raw_ext (X := Y) fun y => by
    rw [Local.eval (Local.pull h f),← Scheme.pt.eval_pt,← SFT.pt_val,Local.eval h,pull_val]

lemma ofHom_rawMap (f : X ⟶ G.alg) (a : G.alg.X.Raw) :
    (ofHom f).rawMap a = f.hom.rawMap a := by
  funext x
  change (f.hom.pt (X.X.ptOs x)).eval a = _
  rw [Scheme.pt.eval_pt,Scheme.pt.eval_ptOs]

lemma Local.sub {c : G.Cochain X} (h : b.Local) (g : c.Local) : (b-c).Local := by
  constructor; intros; rw [sub_val,h.map,g.map,sub_val,map_sub]

variable [IsLocallyNoetherian B]

lemma rawMap_reg (h : b.d = 0) {a : G.alg.X.Raw}
    (ha : ∀ x, G.alg.X.RegAt x a) (x : X.X) :
    X.X.RegAt x (b.rawMap a) := by
  obtain ⟨f,rfl⟩ := exists_ofHom h
  rw [ofHom_rawMap]
  exact Scheme.RegAt.map _ _ (ha _)

lemma Local.reg (h : b.Local) {U : X.X.Opens} (hu : b.d.pull (X.openImm U) = 0)
    {a : G.alg.X.Raw} (ha : ∀ x, G.alg.X.RegAt x a) {x : X.X} (hx : x ∈ U) :
    X.X.RegAt x (b.rawMap a) := by
  rw [← d_pull] at hu
  apply ((X.openImm U).hom.regAt_rawMap_iff ⟨x,hx⟩ _).mp
  rw [← h.rawMap_pull]
  exact rawMap_reg hu ha _

end Cochain
end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [CommRing k] {X Y : SFT (Sp k)} {s : (Sp k).pt R}
    {b : (GmGroup k).Cochain X} {u : X.X.Rawˣ} {L : X.X.Line}

lemma unitCochain_locality (X : SFT (Sp k)) (u : X.X.Rawˣ) : (unitCochain X u).Local := by
  constructor
  intros
  rw [unitCochain_val,transferPt_val,unitCochain_val,map_gmOf]
  congr 1
  exact Units.ext (Scheme.pt.eval_map ..)

lemma locality_line (h : b.d = lineCode X L) : b.Local := by
  constructor
  intros
  rw [b.move,h]
  simp

namespace Cochain

def unit (b : (GmGroup k).Cochain X) : X.X.Rawˣ :=
  MulEquiv.piUnits.symm (fun x => gmUnit (b.val (osPoint X x)))

lemma val_unit (b : (GmGroup k).Cochain X) :
    b.unit.val = b.rawMap ((gmCoords k).raw ()) :=
  funext fun x => ((gmCoords k).eval_raw () (b.val (osPoint X x))).symm

lemma Local.unit_eval (h : b.Local) (x : X.pt s) :
    x.val.evalU b.unit = gmUnit (b.val x) := by
  apply Units.ext
  rw [Scheme.pt.val_evalU,val_unit,h.eval,TorusCoords.eval_raw]
  rfl

lemma Local.unitCochain_unit (h : b.Local) : unitCochain X b.unit = b := by
  ext1
  rw [unitCochain_val,h.unit_eval,gmOf_unit]

end Cochain

@[simp] lemma unit_unitCochain (X : SFT (Sp k)) (u : X.X.Rawˣ) :
    (unitCochain X u).unit = u := by
  refine Units.ext (raw_ext (X := X) (fun x => ?_))
  have h := (unitCochain_locality X u).unit_eval x
  rw [unitCochain_val,gmUnit_of] at h
  exact congrArg Units.val h

lemma unitCochain_injective (X : SFT (Sp k)) : Function.Injective (unitCochain X) :=
  Function.LeftInverse.injective (unit_unitCochain X)

variable [IsLocallyNoetherian (Sp k)]

lemma unitCochain_section_iff :
    (unitCochain X u).d = lineCode X L ↔ L.Reg u.val := by
  refine ⟨fun h x => ?_, unitCochain_section⟩
  obtain ⟨v,hv⟩ := L.exists_frame' x
  obtain ⟨U,hx,hU⟩ := hv.exists_regOn
  have all : L.RegOn (Set.range (X.openImm U).hom) v.val := by
    rw [SFT.openImm_hom,Scheme.Opens.range_ι]; exact hU
  have eq : (unitCochain X (u/v)).d.pull (X.openImm U) = 0 := by
    rw [unitCochain_div,map_sub,map_sub,h,← Cochain.d_pull,
      unitCochain_section_pull (u := v) _ all,sub_self]
  have reg := (unitCochain_locality X (u/v)).reg eq ((gmCoords k).regAt_raw ()) hx
  rw [← Cochain.val_unit,unit_unitCochain] at reg
  apply hv.frame_iff'.mpr
  rw [mul_comm]
  simpa only [div_eq_mul_inv, Units.val_mul] using reg

lemma section_unit (h : b.d = lineCode X L) : L.Reg b.unit.val :=
  unitCochain_section_iff.mp (by rw [(locality_line h).unitCochain_unit,h])

lemma lineCode_zero : lineCode X L = 0 ↔ L = 1 := by
  constructor
  · intro e
    have h : L.Reg (1 : X.X.Rawˣ).val := unitCochain_section_iff (u := 1) |>.mp (by simp [e])
    rw [h.eq_principalLine,map_one]
  · rintro rfl; exact lineCode_one _

lemma lineCode_injective (X : SFT (Sp k)) : Function.Injective (lineCode X) :=
  fun _ _ h => div_eq_one.mp (lineCode_zero (X := X) |>.mp (by simp [h]))

lemma lines_iso_iff (L M : X.X.Line) :
    L.Isomorphic M ↔ (lineCode X L - lineCode X M).Split := by
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp h.symm
    rw [lineCode_mul,add_sub_cancel_right,lineCode_principal]
    exact ⟨_,rfl⟩
  · rw [← lineCode_div]
    rintro ⟨b,h⟩
    exact LineBundle.Isomorphic.symm (LineBundle.isomorphic_iff.mpr
      ⟨_, eq_div_iff_mul_eq'.mp (section_unit h).eq_principalLine.symm⟩)

lemma lineCode_split :
    (lineCode X L).Split ↔ L.Isomorphic 1 := by rw [lines_iso_iff (X := X),lineCode_one,sub_zero]

end OAI.NumberTheory.Transcendence.AGp
