module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.CupProduct
public import OAI.NumberTheory.Transcendence.Deep.TraySh.UChart
public import OAI.NumberTheory.Transcendence.Deep.Frob.Model
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Modulo


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry

variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]

/-- A log scheme over a ring with trivial log structure. -/
abbrev Fam (k : Type) [CommRing k] := LogFam (.units (Sp k))

/-- Map of log schemes over a change of base. -/
abbrev Across (τ : k →+* l) (Y : Fam l) (X : Fam k) :=
  Y.Map X (LogSch.unitsMap (Sp.map τ))

abbrev baseLog (k : Type) [CommRing k] := (Prelog.units k).bundle

abbrev baseLogMap (τ : k →+* l) : (baseLog k).Hom (baseLog l) :=
  (Prelog.unitsMap τ).bundle

lemma baseLogMap_id : baseLogMap (.id k) = .id _ := rfl

lemma baseLogMap_comp (τ : k →+* l) (ν : l →+* m) :
    baseLogMap (ν.comp τ) = (baseLogMap ν).comp (baseLogMap τ) := rfl

abbrev baseChart (X : Fam k) : X.total.Chart (baseLog k) :=
  (LogSch.unitsChart k).pull X.π

namespace Across

variable {X : Fam k} {Y : Fam l} {Z : Fam m} {τ : k →+* l} {ν : l →+* m}

lemma chart (f : Across τ Y X) :
    (baseChart X).pull f.hom = (baseChart Y).pre (baseLogMap τ) := by
  rw [baseChart, ← PLRingSh.Chart.pull_comp, f.w, PLRingSh.Chart.pull_comp,
    LogSch.Hom.pull_unitsChart]
  exact PLRingSh.Chart.pre_pull ..

def ofHom {X Y : Fam k} (f : Y ⟶ X) : Across (.id _) Y X :=
  f.castBase (by rw [Sp.map_id, LogSch.unitsMap_id])

@[simp] lemma ofHom_hom {X Y : Fam k} (f : Y ⟶ X) : (ofHom f).hom = f.hom :=
  LogFam.Map.castBase_hom ..

def refl (X : Fam k) : Across (.id _) X X := ofHom (𝟙 _)

@[simp] lemma refl_hom (X : Fam k) : (refl X).hom = 𝟙 _ := rfl

def compOver (f : Across τ Y X) (g : Across ν Z Y) {ξ : k →+* m}
    (h : ν.comp τ = ξ) : Across ξ Z X :=
  (f.comp g).castBase (by rw [← h, Sp.map_comp, LogSch.unitsMap_comp])

@[simp] lemma compOver_hom (f : Across τ Y X) (g : Across ν Z Y)
    {ξ : k →+* m} (h : ν.comp τ = ξ) :
    (f.compOver g h).hom = g.hom ≫ f.hom := rfl

end Across

/-- Sending coefficients to the base of our schemes. -/
@[ext]
structure Base (p : ℕ) (R k : Type) [CommRing R] [CommRing k] where
  red : R →+* k
  kill : (p : k) = 0

variable {p : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Base

variable {a : Base p R k} {b : Base p S l} {c : Base p T m}

abbrev chart (a : Base p R k) (X : Fam k) :=
  (baseChart X).pre (baseLogMap a.red)

/-- Morphism covering `res` on scheme bases, `scal` on coefficients. -/
@[ext]
structure Arrow (a : Base p R k) (b : Base p S l) where
  scal : R →+* S
  res : k →+* l
  comm : res.comp a.red = b.red.comp scal

def id (a : Base p R k) : Arrow a a := ⟨.id _, .id _, rfl⟩

def Arrow.comp (β : Arrow b c) (α : Arrow a b) : Arrow a c :=
  ⟨β.scal.comp α.scal, β.res.comp α.res,
    by rw [RingHom.comp_assoc, α.comm, ← RingHom.comp_assoc, β.comm]; rfl⟩

variable {X : Fam k} {Y : Fam l} {Z : Fam m}

lemma Arrow.chart (α : Arrow a b) (f : Across α.res Y X) :
    (a.chart X).post f.hom.pl = (b.chart Y).pre (baseLogMap α.scal) := by
  change ((baseChart X).pull f.hom).pre (baseLogMap a.red) = _
  rw [f.chart, PLRingSh.Chart.pre_pre, ← baseLogMap_comp, α.comm]
  rfl

/-! ## Finite precision -/

open Deep
open PLRingSh.Chart (Valid)

section

variable [Fact p.Prime]

abbrev pd (h : IsNilpotent (p : R)) : PDBase (baseLog R) :=
  .principal _ (Prelog.units_isLog R) (inferInstanceAs (IsCancelMul Rˣ))
    (MainPD.canon h) (by rw [MainPD.canon_π]; exact h)

lemma pd_pi (h : IsNilpotent (p : R)) : (pd h).π = (p : R) := MainPD.canon_π h

lemma pd_safe (h : IsNilpotent (p : R)) : (pd h).tray.Safe ⊤ := by
  obtain ⟨n,e⟩ := (show IsNilpotent (p : R) from h)
  exact (pd h).tray_safe.mpr (fun _ =>
    ⟨p^n, pow_pos (Fact.out : p.Prime).pos n, by rw [Nat.cast_pow]; exact e⟩)

lemma valid (a : Base p R k) (h : IsNilpotent (p : R)) (X : Fam k) :
    (a.chart X).Valid (pd h) := by
  apply PLRingSh.Chart.valid _ _ X.total.isLog
  intro x
  rw [pd_pi]
  change ((baseChart X).stalk x).ring (a.red _) = 0
  rw [map_natCast, a.kill, map_zero]

lemma pd_map (σ : R →+* S)
    (h : IsNilpotent (p : R)) (i : IsNilpotent (p : S)) :
    (pd h).Map (pd i) (baseLogMap σ) :=
  MainPD.canon_compatible σ h i

abbrev tray (a : Base p R k) (h : IsNilpotent (p : R)) (X : Fam k) :=
  (a.valid h X).univ ⊤

abbrev coeff (a : Base p R k) (h : IsNilpotent (p : R)) (X : Fam k) :
    (a.tray h X).cdga.ConstMap R :=
  ((a.valid h X).base ⊤).scal

namespace Arrow

variable (h : IsNilpotent (p : R)) (i : IsNilpotent (p : S)) (j : IsNilpotent (p : T))

abbrev trMap (α : Arrow a b) (f : Across α.res Y X) :
    TraySh.Map f.hom.geom (a.tray h X) (b.tray i Y) :=
  (a.valid h X).map (b.valid i Y) le_rfl (pd_map _ h i) f.hom.pl (α.chart f)

lemma trCoeff (α : Arrow a b) (f : Across α.res Y X) :
    (a.coeff h X).Maps (b.coeff i Y) α.scal (α.trMap h i f).arrow.cdga :=
  (a.valid h X).map_scal (b.valid i Y) _ (pd_map _ h i) _ (α.chart f)

attribute [local irreducible] TraySh.U TraySh.U.map

lemma trCongr {α α' : Arrow a b} {f : Across α.res Y X} {g : Across α'.res Y X}
    (s : α.scal = α'.scal) (t : f.hom = g.hom) :
    (α.trMap h i f).arrow = (α'.trMap h i g).arrow :=
  Valid.map_arrow_congr (congrArg baseLogMap s)
    (congrArg (fun u => u.pl.arrow) t)

lemma trId {α : Arrow a a} {f : Across α.res X X}
    (s : α.scal = .id _) (t : f.hom = 𝟙 _) :
    (α.trMap h h f).arrow = .id _ := by
  rw [← TraySh.Map.id_arrow, ← Valid.map_id]
  exact Valid.map_arrow_congr ((congrArg baseLogMap s).trans baseLogMap_id)
    ((congrArg (fun u => u.pl.arrow) t).trans
      ((LogSch.id_pl _).trans (PLRingSh.Map.id_arrow _).symm))

lemma trComp {α : Arrow a b} {β : Arrow b c} {γ : Arrow a c}
    {f : Across α.res Y X} {g : Across β.res Z Y} {r : Across γ.res Z X}
    (s : β.scal.comp α.scal = γ.scal)
    (t : g.hom ≫ f.hom = r.hom) :
    (β.trMap i j g).arrow.comp (α.trMap h i f).arrow =
      (γ.trMap h j r).arrow := by
  rw [← TraySh.Map.comp_arrow, trMap, trMap, Valid.comp_map]
  apply Valid.map_arrow_congr ((baseLogMap_comp _ _).symm.trans (congrArg baseLogMap s))
  rw [PLRingSh.Map.comp_arrow, ← LogSch.comp_pl, t]

lemma trSquare {S' l' : Type} [CommRing S'] [CommRing l']
    {b' : Base p S' l'} {Y' : Fam l'} (i' : IsNilpotent (p : S'))
    {α : Arrow a b} {β : Arrow b c} {α' : Arrow a b'} {β' : Arrow b' c}
    {f : Across α.res Y X} {g : Across β.res Z Y}
    {f' : Across α'.res Y' X} {g' : Across β'.res Z Y'}
    (s : β.scal.comp α.scal = β'.scal.comp α'.scal)
    (t : g.hom ≫ f.hom = g'.hom ≫ f'.hom) :
    (β.trMap i j g).arrow.comp (α.trMap h i f).arrow =
    (β'.trMap i' j g').arrow.comp (α'.trMap h i' f').arrow :=
  (trComp _ _ _ (γ := β'.comp α') (r := f'.compOver g' rfl)
    s (t.trans (Across.compOver_hom ..).symm)).trans
    (trComp _ _ _ rfl (Across.compOver_hom ..).symm).symm

end Arrow
end

/-! ## Integral cochains -/

end Base

open Deep

/-- Coefficients at level n (mod p^(n+1)). -/
abbrev Tr (p : ℕ) (R : Type) [CommRing R] (n : ℕ) := Red (p^(n+1)) R

namespace Tr

abbrev of (p : ℕ) (R : Type) [CommRing R] (n : ℕ) :
    R →+* Tr p R n := Red.of _ _

lemma nil (p : ℕ) (R : Type) [CommRing R] (n : ℕ) :
    IsNilpotent (p : Tr p R n) := ⟨n+1, Red.kill_pow ..⟩

variable {n : ℕ}

lemma ext {f g : Tr p R n →+* S} (h : ∀ x, f (of p R n x) = g (of p R n x)) :
    f = g := RingHom.ext (Red.ext h)

abbrev step (p : ℕ) (R : Type) [CommRing R] (n : ℕ) :
    Tr p R (n+1) →+* Tr p R n :=
  Red.lower (pow_dvd_pow _ (Nat.le_succ _))

lemma step_of (x : R) : step p R n (of p R _ x) = of p R n x :=
  Red.lower_of ..

abbrev map (p : ℕ) (σ : R →+* S) (n : ℕ) : Tr p R n →+* Tr p S n :=
  Red.map _ σ

lemma map_of (σ : R →+* S) (x : R) :
    map p σ n (of p R n x) = of p S n (σ x) := Red.map_of ..

lemma map_id : map p (.id R) n = .id _ := ext (map_of _)

lemma map_comp (σ : R →+* S) (τ : S →+* T) :
    map p (τ.comp σ) n = (map p τ n).comp (map p σ n) :=
  ext (by intro; rw [map_of, RingHom.comp_apply, RingHom.comp_apply, map_of, map_of])

lemma square (σ : R →+* S) :
    (step p S n).comp (map p σ (n+1)) = (map p σ n).comp (step p R n) :=
  RingHom.ext (Red.lower_map _ _)

end Tr

lemma maps_pre {R' S' : Type} [CommRing R'] [CommRing S']
    {X : Site} {Y : Site} {A : CDGASh X} {B : CDGASh Y}
    {c : A.ConstMap R} {d : B.ConstMap S}
    {σ : R →+* S} {u : A.Arrow B} (m : c.Maps d σ u)
    {σ' : R' →+* S'} {r : R' →+* R} {s : S' →+* S}
    (h : ∀ x, σ (r x) = s (σ' x)) :
    (c.pre r).Maps (d.pre s) σ' u := by
  unfold CDGASh.ConstMap.Maps
  rw [← CDGASh.ConstMap.post_pre, m, CDGASh.ConstMap.pre_pre, CDGASh.ConstMap.pre_pre,
    show σ.comp r = s.comp σ' from RingHom.ext h]

namespace Base

variable {a : Base p R k} {b : Base p S l} {c : Base p T m}

def level (a : Base p R k) (n : ℕ) : Base p (Tr p R n) k :=
  ⟨Red.lift a.red (by rw [Nat.cast_pow, a.kill, pow_succ, mul_zero]), a.kill⟩

lemma level_of (a : Base p R k) (n : ℕ) (x : R) :
    (a.level n).red (Tr.of p R n x) = a.red x := Red.lift_of ..

def step (a : Base p R k) (n : ℕ) : Arrow (a.level (n+1)) (a.level n) where
  scal := Tr.step p R n
  res := .id k
  comm := Tr.ext fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply, Tr.step_of, level_of, level_of]

def Arrow.level (α : Arrow a b) (n : ℕ) : Arrow (a.level n) (b.level n) where
  scal := Tr.map p α.scal n
  res := α.res
  comm := Tr.ext fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, Tr.map_of, level_of, level_of]
    exact DFunLike.congr_fun α.comm x

variable [Fact p.Prime]

abbrev trayAt (a : Base p R k) (X : Fam k) (n : ℕ) :=
  (a.level n).tray (Tr.nil ..) X

abbrev trayStep (a : Base p R k) (X : Fam k) (n : ℕ) :
    (a.trayAt X (n+1)).Arrow (a.trayAt X n) :=
  ((a.step n).trMap (Tr.nil ..) (Tr.nil ..) (.refl X)).arrow

def layer (a : Base p R k) (X : Fam k) : Layer R where
  site _ := X.site
  sh n := (a.trayAt X n).cdga
  scal n := ((a.level n).coeff (Tr.nil ..) X).pre (Tr.of p R n)
  step n := (a.trayStep X n).cdga
  compat n := maps_pre ((a.step n).trCoeff _ _ (.refl X)) Tr.step_of

/-- The crystalline cochain complex with product. -/
def crystal (a : Base p R k) (X : Fam k) : Cup R := (a.layer X).value

lemma comm (a : Base p R k) (X : Fam k) : (a.crystal X).Comm := (a.layer X).comm

namespace Arrow

variable {X : Fam k} {Y : Fam l} {Z : Fam m}

abbrev trayAt (α : Arrow a b) (f : Across α.res Y X) (n : ℕ) :
    (a.trayAt X n).Arrow (b.trayAt Y n) :=
  ((α.level n).trMap (Tr.nil ..) (Tr.nil ..) f).arrow

lemma trayStep_comm (α : Arrow a b) (f : Across α.res Y X) (n : ℕ) :
    (b.trayStep Y n).comp (α.trayAt f (n+1)) =
      (α.trayAt f n).comp (a.trayStep X n) :=
  trSquare _ _ _ _ (Tr.square _) <|
    show (𝟙 Y.total ≫ f.hom) = (f.hom ≫ 𝟙 X.total) by simp

def layer (α : Arrow a b) (f : Across α.res Y X) :
    Layer.Arrow (a.layer X) (b.layer Y) α.scal where
  app n := (α.trayAt f n).cdga
  comm n := (TraySh.Arrow.comp_cdga _ _).symm.trans
    ((congrArg TraySh.Arrow.cdga (α.trayStep_comm f n)).trans
      (TraySh.Arrow.comp_cdga _ _))
  compat n := maps_pre ((α.level n).trCoeff _ _ f) (Tr.map_of _)

/-- Semilinear pullback on complexes, across a map of bases. -/
def pull (α : Arrow a b) (f : Across α.res Y X) :
    (a.crystal X).cx ⟶ₖ (b.crystal Y).cx :=
  (α.layer f).map

lemma maps (α : Arrow a b) (f : Across α.res Y X) :
    (a.crystal X).Maps (b.crystal Y) α.scal (α.pull f) :=
  (α.layer f).maps

lemma pull_congr {α β : Arrow a b} {f : Across α.res Y X} {g : Across β.res Y X}
    (s : α.scal = β.scal) (t : f.hom = g.hom) :
    α.pull f = β.pull g :=
  Layer.Arrow.congr (f := α.layer f) (g := β.layer g) fun n =>
    congrArg TraySh.Arrow.cdga <|
      show α.trayAt f n = β.trayAt g n from
        trCongr _ _ (congrArg (fun σ => Tr.map p σ n) s) t

lemma pull_id {α : Arrow a a} {f : Across α.res X X}
    (s : α.scal = .id _) (t : f.hom = 𝟙 _) :
    α.pull f = .id _ :=
  Layer.Arrow.eq_id (f := α.layer f) fun n =>
    (congrArg TraySh.Arrow.cdga <|
      show α.trayAt f n = .id _ from
        trId _ ((congrArg (fun σ => Tr.map p σ n) s).trans Tr.map_id) t).trans
      TraySh.Arrow.id_cdga

lemma pull_comp {α : Arrow a b} {β : Arrow b c} {γ : Arrow a c}
    {f : Across α.res Y X} {g : Across β.res Z Y} {u : Across γ.res Z X}
    (s : β.scal.comp α.scal = γ.scal) (t : g.hom ≫ f.hom = u.hom) :
    (β.pull g).comp (α.pull f) = γ.pull u :=
  Layer.Arrow.comp_eq (f := α.layer f) (g := β.layer g) (h := γ.layer u) fun n =>
    (TraySh.Arrow.comp_cdga (β.trayAt g n) (α.trayAt f n)).symm.trans
      (congrArg TraySh.Arrow.cdga <|
        trComp (γ := γ.level n) (r := u) _ _ _
          ((Tr.map_comp _ _).symm.trans (congrArg (fun σ => Tr.map p σ n) s)) t)

lemma pull_square {S' l' : Type} [CommRing S'] [CommRing l']
    {b' : Base p S' l'} {Y' : Fam l'}
    {α : Arrow a b} {β : Arrow b c} {α' : Arrow a b'} {β' : Arrow b' c}
    {f : Across α.res Y X} {g : Across β.res Z Y}
    {f' : Across α'.res Y' X} {g' : Across β'.res Z Y'}
    (s : β.scal.comp α.scal = β'.scal.comp α'.scal)
    (t : g.hom ≫ f.hom = g'.hom ≫ f'.hom) :
    (β.pull g).comp (α.pull f) = (β'.pull g').comp (α'.pull f') :=
  (pull_comp (γ := β'.comp α') (u := f'.compOver g' rfl)
    s (t.trans (Across.compOver_hom ..).symm)).trans
    (pull_comp rfl (Across.compOver_hom ..).symm).symm

lemma semilinear (α : Arrow a b) (f : Across α.res Y X) :
    (α.pull f).Semilinear α.scal :=
  (α.maps f).semi

end Arrow

variable (a)

def functor : (Fam k)ᵒᵖ ⥤ Cx where
  obj X := (a.crystal X.unop).cx
  map f := a.id.pull (.ofHom f.unop)
  map_id _ := Arrow.pull_id rfl (Across.ofHom_hom _)
  map_comp f g := (Arrow.pull_comp rfl (by simp)).symm

instance : Cx.ScalarF R a.functor where
  scalar X := (a.crystal X.unop).scalar
  linear f := a.id.semilinear (.ofHom f.unop)

end Base

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
