module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Universal
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Residue
import OAI.NumberTheory.Transcendence.Deep.TraySh.Coalgebra

/-!
# Universal tray sheaf

As in Deep.Tray.Universal:

* `B.U L f` for a tray sheaf B and f from B.res to a sheaf of pre-log rings P.
  This has filtration length L.
* `U.base`, `U.residue`, `U.x`, `U.m`, together forming `U.data`.
  Representatives of arbitrary ring and log elements are given (not additive
  or multiplicative, just as maps of sheaves of sets).
* `U.lift` evaluates U given such data on any target tray sheaf of filtration
  length L (even across sites).

Everything is defined on stalks. For the sheaf structure we use the
germs comonad and the universal property. G respects trays and filtration length;
also respects degree-zero ring, and residue. Thus G(U) has the data yielding
the coaction U → G(U). Its laws hold by uniqueness on generators. This
argument is a substitute for constructing the sheaf structure from explicit
models for U.

For functoriality and `U.eval` see TraySh.U.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.TraySh

attribute [local implicit_reducible] Geom.id Geom.comp

variable {S : Site} {T : Site} {B : TraySh S} {P : PLRingSh S}
variable {f : B.res.Hom P} {g : Geom T S} {D : TraySh T} {L : ℕ∞}
open Site (G)

@[expose] public section

/-- Compatible maps to another tray and its residue. -/
@[ext]
structure UBase (g : Geom T S) (f : B.res.Hom P) (D : TraySh T) where
  base : Map g B D
  residue : P.Map D.res g
  comm : residue.pre f = base.res

namespace UBase

@[implicit_reducible]
def app (d : UBase g f D) (p) :
    Tray.UBase (f.stalk (g p)) (D.stalk p) where
  base := d.base.app p
  residue := d.residue.stalk p
  comm := PLRingSh.Map.congr_stalk d.comm p

lemma app_base (d : UBase g f D) (p) : (d.app p).base = d.base.app p := rfl

lemma app_residue (d : UBase g f D) (p) : (d.app p).residue = d.residue.stalk p := rfl

lemma ext_app {d e : UBase g f D} (h : ∀ p, d.app p = e.app p) : d = e :=
  UBase.ext
    (Map.ext <| fun p => congrArg Tray.UBase.base (h p))
    (PLRingSh.Map.ext_stalk fun p =>
      congrArg Tray.UBase.residue (h p))

end UBase

/-- Evaluation data including representatives. -/
structure UData (g : Geom T S) (f : B.res.Hom P) (D : TraySh T)
    extends UBase g f D where
  x (p) : (P.stalk (g p)).A → (D.stalk p).deg0
  m (p) : (P.stalk (g p)).M → (D.stalk p).log.M
  red_x (p a) : (D.stalk p).red0 (x p a) = (residue.stalk p).ring a
  red_m (p a) : (D.stalk p).redM (m p a) = (residue.stalk p).map a
  map_x : (g.pullSheets P.A.sheets).Map D.src.A.sheets x
  map_m : (g.pullSheets P.log.sheets).Map D.mon m

namespace UData

@[implicit_reducible]
def app (d : UData g f D) (p) :
    Tray.UData (f.stalk (g p)) (D.stalk p) where
  toUBase := d.toUBase.app p
  x := d.x p
  m := d.m p
  red_x := d.red_x p
  red_m := d.red_m p

lemma app_base (d : UData g f D) (p) : (d.app p).base = d.base.app p := rfl

lemma app_residue (d : UData g f D) (p) : (d.app p).residue = d.residue.stalk p := rfl

lemma app_x (d : UData g f D) (p) : (d.app p).x = d.x p := rfl

lemma app_m (d : UData g f D) (p) : (d.app p).m = d.m p := rfl

lemma ext_app {d e : UData g f D} (h : ∀ p, d.app p = e.app p) : d = e := by
  have b : d.toUBase = e.toUBase :=
    UBase.ext_app fun p => congrArg Tray.UData.toUBase (h p)
  have hx : d.x = e.x := funext fun p => congrArg Tray.UData.x (h p)
  have hm : d.m = e.m := funext fun p => congrArg Tray.UData.m (h p)
  cases d; cases e; cases b; cases hx; cases hm; rfl

@[ext]
lemma ext {d e : UData g f D} (hb : d.base = e.base)
    (hx : ∀ p a, d.x p a = e.x p a)
    (hm : ∀ p a, d.m p a = e.m p a) :
    d = e :=
  ext_app fun p => Tray.UData.ext (Map.congr_app hb p) (hx p) (hm p)

end UData
end

lemma comp_f0 {A E F : Tray} (u : E.Hom F) (v : A.Hom E) (x) :
    (u.comp v).f0 x = u.f0 (v.f0 x) := rfl

lemma comp_map {A E F : Tray} (u : E.Hom F) (v : A.Hom E) (x) :
    (u.comp v).map x = u.map (v.map x) := rfl

/-! ## Construction -/

namespace BuildU

variable (L : ℕ∞) (f : B.res.Hom P)

public abbrev fam (p : S.pt) := (B.stalk p).U L (f.stalk p)

abbrev b (p) : (B.stalk p).Hom (fam L f p) := Tray.U.base L (f.stalk p)
abbrev r (p) : (P.stalk p).Hom (fam L f p).res := Tray.U.residue L (f.stalk p)
abbrev x (p) := Tray.U.x L (f.stalk p)
abbrev m (p) := Tray.U.m L (f.stalk p)

open PLRing.Hom (comp_assoc) in
/-- Representatives in G(U). -/
def extension (p) : Tray.UData (f.stalk p) (G.tray (fam L f) p) where
  base := (G.mapTray (b L f) p).comp (B.coact p)
  residue := G.prescribeRes (fam L f) P (r L f) p
  comm := by
    apply (G.trayResMap_isIso (fam L f) p).cancel_left.mp
    rw [← comp_assoc, G.prescribeRes_comp, comp_assoc, f.coact_vertical,
      Tray.Hom.comp_res, ← comp_assoc (G.trayResMap _ _), G.trayResMap_natural,
      comp_assoc, B.coact_res, ← comp_assoc, G.mapPL_comp]
    simp only [r, Tray.U.comm]
  x a := G.trayD0 (fam L f) p (G.map (x L f) (P.A.sheets.coact p a))
  m a := G.map (m L f) (P.log.sheets.coact p a)
  red_x a := by
    apply (G.trayResMap_isIso (fam L f) p).ring_bijective.injective
    rw [G.trayResMap_ring, G.map_map]
    apply Eq.trans _ (PLRing.Hom.congr_ring (G.prescribeRes_comp ..) a).symm
    simp only [x, Tray.U.red_x]
    rfl
  red_m a := by
    apply (G.trayResMap_isIso (fam L f) p).map_bijective.injective
    rw [G.trayResMap_map, G.map_map]
    apply Eq.trans _ (PLRing.Hom.congr_map (G.prescribeRes_comp ..) a).symm
    simp only [m, Tray.U.red_m]
    rfl

public def κ (p) : (fam L f p).Hom (G.tray (fam L f) p) :=
  Tray.U.lift (extension L f p)
    (G.tray_at _ (fun q => Tray.U.level L (f.stalk q)) p)

lemma κ_base (p) :
    (κ L f p).comp (Tray.U.base L (f.stalk p)) =
      (G.mapTray (b L f) p).comp (B.coact p) :=
  Tray.U.lift_base ..

lemma κ_r : G.ResConstraint (fam L f) P (r L f) (κ L f) :=
  fun _ => Tray.U.lift_residue ..

lemma κ_x (p a) :
    (κ L f p).f0 (Tray.U.x L (f.stalk p) a) =
      G.trayD0 (fam L f) p (G.map (x L f) (P.A.sheets.coact p a)) :=
  Tray.U.lift_x ..

lemma κ_m (p a) :
    (κ L f p).map (Tray.U.m L (f.stalk p) a) =
      G.map (m L f) (P.log.sheets.coact p a) :=
  Tray.U.lift_m ..

open Tray.Hom (comp_assoc)

public lemma isCoaction : G.IsTrayCoaction (κ L f) where
  counit p := by
    apply Tray.U.ext
    · rw [comp_assoc, κ_base, ← comp_assoc, G.extractTray_mapTray, comp_assoc,
        B.isCoaction.counit]
      rfl
    · intro a
      rw [comp_f0, κ_x, G.extractTray_d0, G.extract_map, Sheets.extract_coact]
      rfl
    · intro a
      rw [comp_map, κ_m, G.extractTray_map, G.extract_map, Sheets.extract_coact]
      rfl
  coassoc p := by
    apply Tray.U.ext
    · rw [comp_assoc, comp_assoc, κ_base, ← comp_assoc, G.dupTray_mapTray, comp_assoc,
        B.isCoaction.coassoc]
      simp only [← comp_assoc, G.mapTray_comp]
      simp only [b, κ_base]
    · intro a
      rw [comp_f0, comp_f0, κ_x, G.dupTray_d0, G.dup_map, Sheets.dup_coact, G.mapTray_d0]
      simp only [G.map_map]
      simp only [x, κ_x]
    · intro a
      rw [comp_map, comp_map, κ_m, G.dupTray_map, G.dup_map, Sheets.dup_coact, G.mapTray_map]
      simp only [G.map_map]
      simp only [m, κ_m]

end BuildU

open BuildU

@[expose] public section

/-- Universal tray, with sheaf structure. -/
@[implicit_reducible]
def U (B : TraySh S) (L : ℕ∞) {P : PLRingSh S} (f : B.res.Hom P) : TraySh S :=
  ofCoalgebra _ (BuildU.isCoaction L f)

namespace U

variable (L : ℕ∞) (f : B.res.Hom P)

lemma stalk (p) : (B.U L f).stalk p = (B.stalk p).U L (f.stalk p) := rfl

lemma level : (B.U L f).At L := fun p => Tray.U.level L (f.stalk p)

lemma coact : (B.U L f).coact = κ L f :=
  funext fun _ => ofCoalgebra_coact ..

def base : B.Hom (B.U L f) :=
  .ofCoactVertical (fun p => Tray.U.base L (f.stalk p))
    (by rw [coact]; exact κ_base L f)

def residue : P.Hom (B.U L f).res :=
  .ofCoactVertical (fun p => Tray.U.residue L (f.stalk p)) (by
    have h : G.ResConstraint (B.U L f).stalk P (r L f) (B.U L f).coact := by
      rw [coact]
      exact κ_r L f
    exact (ofResConstraint P (B.U L f) _ h).coact_vertical)

def x (p) : (P.stalk p).A → ((B.U L f).stalk p).deg0 :=
  Tray.U.x L (f.stalk p)

def m (p) : (P.stalk p).M → ((B.U L f).stalk p).log.M :=
  Tray.U.m L (f.stalk p)

lemma x_regular : P.A.sheets.Map (B.U L f).src.A.sheets (x L f) := by
  rw [Sheets.map_iff_coact]
  intro p a
  apply (G.trayD0 (B.U L f).stalk p).injective
  rw [← coact_f0, coact]
  exact κ_x ..

lemma m_regular : P.log.sheets.Map (B.U L f).mon (m L f) := by
  rw [Sheets.map_iff_coact]
  intro p a
  rw [← coact_map, coact]
  exact κ_m ..

lemma base_app (p) : (base L f).app p = Tray.U.base L (f.stalk p) := rfl

lemma residue_stalk (p) : (residue L f).stalk p = Tray.U.residue L (f.stalk p) := rfl

lemma x_eq (p) : x L f p = Tray.U.x L (f.stalk p) := rfl

lemma m_eq (p) : m L f p = Tray.U.m L (f.stalk p) := rfl

lemma comm : (residue L f).pre f = (base L f).res :=
  PLRingSh.Map.ext_stalk <| fun p => Tray.U.comm L (f.stalk p)

lemma red_x (p a) :
    ((B.U L f).stalk p).red0 (x L f p a) =
      ((residue L f).stalk p).ring a :=
  Tray.U.red_x ..

lemma red_m (p a) :
    ((B.U L f).stalk p).redM (m L f p a) =
      ((residue L f).stalk p).map a :=
  Tray.U.red_m ..

lemma safe (h : B.Safe L) : (B.U L f).Safe L :=
  (base L f).safe h

@[implicit_reducible]
def under : UBase (.id S) f (B.U L f) := ⟨base L f, residue L f, comm L f⟩

lemma under_app (p) : (under L f).app p = Tray.U.under L (f.stalk p) := rfl

@[implicit_reducible]
def data : UData (.id S) f (B.U L f) where
  toUBase := under L f
  x := x L f
  m := m L f
  red_x := red_x L f
  red_m := red_m L f
  map_x := by rw [Geom.pull_id]; exact x_regular L f
  map_m := by rw [Geom.pull_id]; exact m_regular L f

lemma data_app (p) : (data L f).app p = Tray.U.data L (f.stalk p) := rfl

@[simp] lemma under_base : (under L f).base = base L f := rfl

@[simp] lemma under_residue : (under L f).residue = residue L f := rfl

@[simp] lemma data_toUBase : (data L f).toUBase = under L f := rfl

@[simp] lemma data_x : (data L f).x = x L f := rfl

@[simp] lemma data_m : (data L f).m = m L f := rfl

variable {L f}

/-- Evaluate given residue data with representatives. -/
def lift (d : UData g f D) (ha : D.At L) : Map g (B.U L f) D :=
  .ofCoact (fun p => Tray.U.lift (d.app p) (ha p)) (by
    intro p
    rw [coact]
    change _ =
      (G.overTray (A := fam L f) g (fun p => Tray.U.lift (d.app p) (ha p)) p).comp
        (κ L f (g p))
    apply Tray.U.ext
    · rw [Tray.Hom.comp_assoc, Tray.Hom.comp_assoc, κ_base,
        ← Tray.Hom.comp_assoc (G.overTray ..), G.overTray_mapTray]
      simp only [b, Tray.U.lift_base]
      exact d.base.coact p
    · intro a
      rw [comp_f0, comp_f0, κ_x, G.overTray_d0, g.gOver_map]
      simp only [BuildU.x, Tray.U.lift_x]
      rw [coact_f0]
      exact congrArg _ ((g.map_pull_iff_coact ..).mp d.map_x p a)
    · intro a
      rw [comp_map, comp_map, κ_m, G.overTray_map, g.gOver_map]
      simp only [BuildU.m, Tray.U.lift_m]
      exact (g.map_pull_iff_coact ..).mp d.map_m p a)

lemma ext {φ ψ : Map g (B.U L f) D}
    (hb : φ.pre (base L f) = ψ.pre (base L f))
    (hx : ∀ p a,
      (φ.app p).f0 (x L f (g p) a) = (ψ.app p).f0 (x L f (g p) a))
    (hm : ∀ p a,
      (φ.app p).map (m L f (g p) a) = (ψ.app p).map (m L f (g p) a)) :
    φ = ψ :=
  Map.ext <| fun p => Tray.U.ext (Map.congr_app hb p) (hx p) (hm p)

section
variable (d : UData g f D) (ha : D.At L)

lemma lift_app (p) : (lift d ha).app p = Tray.U.lift (d.app p) (ha p) := rfl

@[simp] lemma lift_base : (lift d ha).pre (base L f) = d.base :=
  Map.ext <| fun p => Tray.U.lift_base (d.app p) (ha p)

@[simp] lemma lift_residue : (lift d ha).res.pre (residue L f) = d.residue :=
  PLRingSh.Map.ext_stalk <| fun p => Tray.U.lift_residue (d.app p) (ha p)

lemma lift_x (p a) :
    ((lift d ha).app p).f0 (x L f (g p) a) = d.x p a :=
  Tray.U.lift_x (d.app p) (ha p) a

lemma lift_m (p a) :
    ((lift d ha).app p).map (m L f (g p) a) = d.m p a :=
  Tray.U.lift_m (d.app p) (ha p) a

lemma unique (φ : Map g (B.U L f) D)
    (hb : φ.pre (base L f) = d.base)
    (hx : ∀ p a, (φ.app p).f0 (x L f (g p) a) = d.x p a)
    (hm : ∀ p a, (φ.app p).map (m L f (g p) a) = d.m p a) :
    φ = lift d ha :=
  ext (hb.trans (lift_base ..).symm)
    (fun p a => (hx p a).trans (lift_x ..).symm)
    (fun p a => (hm p a).trans (lift_m ..).symm)

end

@[simp] lemma lift_self : lift (data L f) (level L f) = .id _ :=
  (unique _ _ _ rfl (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- Evaluation data read off a map. -/
def ofMap (φ : Map g (B.U L f) D) : UData g f D where
  base := φ.pre (base L f)
  residue := φ.res.pre (residue L f)
  comm := by
    rw [Map.pre_res, ← comm]
    rfl
  x p a := (φ.app p).f0 (x L f (g p) a)
  m p a := (φ.app p).map (m L f (g p) a)
  red_x p := ((Tray.U.data L (f.stalk (g p))).map (φ.app p)).red_x
  red_m p := ((Tray.U.data L (f.stalk (g p))).map (φ.app p)).red_m
  map_x := φ.src.ring.good.comp (g.pull_map (x_regular L f))
  map_m := φ.map_mon.comp (g.pull_map (m_regular L f))

lemma ofMap_app (φ : Map g (B.U L f) D) (p) :
    (ofMap φ).app p = (Tray.U.data L (f.stalk (g p))).map (φ.app p) := rfl

lemma ofMap_base (φ : Map g (B.U L f) D) :
    (ofMap φ).base = φ.pre (base L f) := rfl

lemma ofMap_residue (φ : Map g (B.U L f) D) :
    (ofMap φ).residue = φ.res.pre (residue L f) := rfl

lemma ofMap_x (φ : Map g (B.U L f) D) (p a) :
    (ofMap φ).x p a = (φ.app p).f0 (x L f (g p) a) := rfl

lemma ofMap_m (φ : Map g (B.U L f) D) (p a) :
    (ofMap φ).m p a = (φ.app p).map (m L f (g p) a) := rfl

@[simp] lemma ofMap_lift (d : UData g f D) (ha : D.At L) :
    ofMap (lift d ha) = d :=
  UData.ext (lift_base d ha) (lift_x d ha) (lift_m d ha)

@[simp] lemma lift_ofMap (φ : Map g (B.U L f) D) (ha : D.At L) :
    lift (ofMap φ) ha = φ :=
  (unique _ _ _ rfl (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- Universal property. -/
def liftEquiv (ha : D.At L) : UData g f D ≃ Map g (B.U L f) D where
  toFun d := lift d ha
  invFun := ofMap
  left_inv d := ofMap_lift d ha
  right_inv φ := lift_ofMap φ ha

@[simp] lemma liftEquiv_apply (ha : D.At L) (d : UData g f D) :
    liftEquiv ha d = lift d ha := rfl

@[simp] lemma liftEquiv_symm_apply (ha : D.At L) (φ : Map g (B.U L f) D) :
    (liftEquiv ha).symm φ = ofMap φ := rfl

end U
end
end OAI.NumberTheory.Transcendence.TraySh
