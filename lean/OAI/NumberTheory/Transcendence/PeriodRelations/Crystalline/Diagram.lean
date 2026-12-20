module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.DeRham

/-!
# Crystalline cohomology of finite diagrams

Diagrams of schemes (possibly logarithmic). Assigning to a diagram the
packet of its de Rham or crystalline cohomology groups.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry

variable {J : Type*} [Category* J]
variable {k l m l' : Type} [CommRing k] [CommRing l] [CommRing m] [CommRing l']

abbrev point (σ : k →+* l) := LogSch.unitsMap (Sp.map σ)

lemma point_id : point (.id k) = 𝟙 _ := by rw [point, Sp.map_id, LogSch.unitsMap_id]

lemma point_comp (σ : k →+* l) (τ : l →+* m) :
    point (τ.comp σ) = point τ ≫ point σ := by
  rw [point, Sp.map_comp, LogSch.unitsMap_comp]

abbrev Diagram (J : Type*) [Category* J] (k : Type) [CommRing k] :=
  J ⥤ Fam k

variable {X : Diagram J k} {Y : Diagram J l} {Z : Diagram J m}
  {σ : k →+* l} {τ : l →+* m} {ρ : k →+* m}

abbrev DAcross (σ : k →+* l) (Y : Diagram J l) (X : Diagram J k) :=
  LogFam.DMap Y X (point σ)

namespace DAcross

def refl (X : Diagram J k) : DAcross (.id _) X X :=
  (LogFam.DMap.ofHom (𝟙 X)).castBase point_id.symm

@[simp] lemma refl_total (X : Diagram J k) : (refl X).total = 𝟙 _ := rfl

def compOver (f : DAcross σ Y X) (g : DAcross τ Z Y) (s : τ.comp σ = ρ) :
    DAcross ρ Z X :=
  (f.comp g).castBase (by rw [← s, point_comp])

def trans (f : DAcross σ Y X) (g : DAcross τ Z Y) :
    DAcross (τ.comp σ) Z X := f.compOver g rfl

@[simp] lemma compOver_total (f : DAcross σ Y X) (g : DAcross τ Z Y) (s : τ.comp σ = ρ) :
    (f.compOver g s).total = g.total ≫ f.total := rfl

@[simp] lemma trans_total (f : DAcross σ Y X) (g : DAcross τ Z Y) :
    (f.trans g).total = g.total ≫ f.total := rfl

end DAcross

lemma d_ext {f g : DAcross σ Y X} (h : f.total = g.total) : f = g :=
  LogFam.DMap.ext (funext fun i => LogFam.Map.ext (NatTrans.congr_app h i))

lemma cart_comp {f : DAcross σ Y X} {g : DAcross τ Z Y}
    (hf : f.IsBC) (hg : g.IsBC) (s : τ.comp σ = ρ) :
    (f.compOver g s).IsBC := by
  have aux {u v} (a : LogFam.DMap Z X u) (e : u = v) (h : a.IsBC) :
      (a.castBase e).IsBC := by subst v; exact h
  exact aux _ _ (hf.comp hg)

lemma cart_of_comp {f : DAcross σ Y X} {g : DAcross τ Z Y} {r : DAcross ρ Z X}
    (hf : f.IsBC) (hr : r.IsBC)
    (s : τ.comp σ = ρ) (e : g.total ≫ f.total = r.total) :
    g.IsBC := by
  subst ρ
  refine ⟨LogSch.unitsMap_strict _, fun i => ⟨?_, LogSch.unitsMap_strict _, ?_⟩⟩
  · refine LogSch.Hom.IsStrict.of_comp ?_ (hf.app i).strict
    rw [show (g.app i).hom ≫ (f.app i).hom = (r.app i).hom from NatTrans.congr_app e i]
    exact (hr.app i).strict
  · refine IsPullback.of_right ?_ (congrArg LogSch.Hom.hom (g.app i).w) (hf.app i).sq
    have ew : (g.app i).hom.hom ≫ (f.app i).hom.hom = (r.app i).hom.hom :=
      congrArg LogSch.Hom.hom (NatTrans.congr_app e i)
    rw [ew, show (point τ).hom ≫ (point σ).hom = _ from
      congrArg LogSch.Hom.hom (point_comp σ τ).symm]
    exact (hr.app i).sq

lemma cart_ext {f : DAcross σ Y X} (hf : f.IsBC)
    {τ' : l →+* m} {g : DAcross τ Z Y} {g' : DAcross τ' Z Y}
    (s : τ = τ') (e : g.total ≫ f.total = g'.total ≫ f.total) :
    g.total = g'.total := by
  subst τ'
  exact NatTrans.ext <| funext fun i =>
    congrArg LogFam.Map.hom <| (hf.app i).ext (NatTrans.congr_app e i)

def cartLift {f : DAcross σ Y X} (hf : f.IsBC)
    (r : DAcross ρ Z X) (τ : l →+* m) (s : τ.comp σ = ρ) :
    DAcross τ Z Y :=
  hf.lift r _ (by rw [← s, point_comp])

@[reassoc (attr := simp)]
lemma cartLift_comp {f : DAcross σ Y X} (hf : f.IsBC)
    (r : DAcross ρ Z X) (τ : l →+* m) (s : τ.comp σ = ρ) :
    (cartLift hf r τ s).total ≫ f.total = r.total :=
  NatTrans.ext (funext (hf.lift_hom r _ (by rw [← s, point_comp])))

lemma cartLift_cart {f : DAcross σ Y X} (hf : f.IsBC)
    {r : DAcross ρ Z X} (hr : r.IsBC) (τ : l →+* m) (s : τ.comp σ = ρ) :
    (cartLift hf r τ s).IsBC :=
  cart_of_comp hf hr s (cartLift_comp ..)

abbrev Diagram.fiber (X : Diagram J k) (σ : k →+* l) : Diagram J l :=
  X ⋙ LogFam.baseChangeFunctor (LogSch.unitsMap_strict (Sp.map σ))

def Diagram.proj (X : Diagram J k) (σ : k →+* l) : DAcross σ (X.fiber σ) X :=
  LogFam.dCart ..

lemma Diagram.cart (X : Diagram J k) (σ : k →+* l) : (X.proj σ).IsBC :=
  LogFam.dCart_isBC ..

/-! ## Cohomology -/

def Diagram.drPanel (X : Diagram J k) : Panel J k where
  obj i := dr (X.obj i)
  res f := drMap (.ofHom (X.map f))
  res_ok f := maps_dr _
  res_id i := drMap_id _ (by simp)
  res_comp f g := drMap_comp _ _ _ (by simp)

/-- Log de Rham cohomology, as a packet. -/
def Diagram.deRham (X : Diagram J k) : Packet J k := X.drPanel.packet

lemma drMap_square {X : Fam k} {Y : Fam l} {Z : Fam m} {Y' : Fam l'}
    {σ' : k →+* l'} {τ' : l' →+* m}
    {f : Across σ Y X} {g : Across τ Z Y}
    {f' : Across σ' Y' X} {g' : Across τ' Z Y'}
    (e : g.hom ≫ f.hom = g'.hom ≫ f'.hom) :
    (drMap g).comp (drMap f) = (drMap g').comp (drMap f') :=
  (drMap_comp f g (f.compOver g rfl) rfl).symm.trans
    (drMap_comp f' g' _ ((f.compOver_hom g rfl).trans e))

namespace DAcross

def drPanel (f : DAcross σ Y X) : X.drPanel.Map Y.drPanel where
  scal := σ
  app i := drMap (f.app i)
  ok i := maps_dr _
  nat a := drMap_square (by simpa using f.naturality a)

/-- Semilinear pullback. -/
def deRham (f : DAcross σ Y X) : X.deRham.Map Y.deRham :=
  f.drPanel.value

attribute [local irreducible] drMap dr
lemma deRham_id {σ : k →+* k} {f : DAcross σ X X} (s : σ = .id _)
    (e : f.total = 𝟙 _) : f.deRham = X.deRham.id :=
  Panel.Map.value_id s fun i => drMap_id _ (NatTrans.congr_app e i)

lemma deRham_comp {f : DAcross σ Y X} {g : DAcross τ Z Y} {r : DAcross ρ Z X}
    (s : τ.comp σ = ρ) (e : g.total ≫ f.total = r.total) :
    g.deRham.comp f.deRham = r.deRham :=
  Panel.Map.value_comp_eq s fun i => (drMap_comp _ _ _ (NatTrans.congr_app e.symm i)).symm

lemma deRham_square {Y' : Diagram J l'} {σ' : k →+* l'} {τ' : l' →+* m}
    {f : DAcross σ Y X} {g : DAcross τ Z Y}
    {f' : DAcross σ' Y' X} {g' : DAcross τ' Z Y'}
    (s : τ.comp σ = τ'.comp σ') (e : g.total ≫ f.total = g'.total ≫ f'.total) :
    g.deRham.comp f.deRham = g'.deRham.comp f'.deRham :=
  Panel.Map.value_square s fun i => drMap_square (NatTrans.congr_app e i)

end DAcross

variable {p : ℕ} [Fact p.Prime] {R S T V : Type}
  [CommRing R] [CommRing S] [CommRing T] [CommRing V]

namespace Base

attribute [local irreducible] Arrow.pull crystal

def panel (a : Base p R k) (X : Diagram J k) : Panel J R where
  obj i := a.crystal (X.obj i)
  res f := a.id.pull (.ofHom (X.map f))
  res_ok f := a.id.maps _
  res_id i := Arrow.pull_id rfl (by simp)
  res_comp f g := (Arrow.pull_comp rfl (by simp)).symm

def packet (a : Base p R k) (X : Diagram J k) := (a.panel X).packet

variable {a : Base p R k} {b : Base p S l} {c : Base p T m}

namespace Arrow

def panel (α : Arrow a b) (f : DAcross α.res Y X) :
    (a.panel X).Map (b.panel Y) where
  scal := α.scal
  app i := α.pull (f.app i)
  ok _ := α.maps _
  nat u := pull_square rfl (by simpa using f.naturality u)

/-- Pullback on crystalline cohomology of diagrams. -/
def map (α : Arrow a b) (f : DAcross α.res Y X) :
    (a.packet X).Map (b.packet Y) :=
  (α.panel f).value

lemma map_id {α : Arrow a a} {f : DAcross α.res X X} (s : α.scal = .id _)
    (e : f.total = 𝟙 _) : α.map f = (a.packet X).id :=
  Panel.Map.value_id s fun i => pull_id s (NatTrans.congr_app e i)

lemma map_comp {α : Arrow a b} {β : Arrow b c} {γ : Arrow a c}
    {f : DAcross α.res Y X} {g : DAcross β.res Z Y} {r : DAcross γ.res Z X}
    (s : β.scal.comp α.scal = γ.scal) (e : g.total ≫ f.total = r.total) :
    (β.map g).comp (α.map f) = γ.map r :=
  Panel.Map.value_comp_eq s fun i => pull_comp s (NatTrans.congr_app e i)

lemma map_square {b' : Base p V l'} {Y' : Diagram J l'}
    {α : Arrow a b} {β : Arrow b c} {α' : Arrow a b'} {β' : Arrow b' c}
    {f : DAcross α.res Y X} {g : DAcross β.res Z Y}
    {f' : DAcross α'.res Y' X} {g' : DAcross β'.res Z Y'}
    (s : β.scal.comp α.scal = β'.scal.comp α'.scal)
    (e : g.total ≫ f.total = g'.total ≫ f'.total) :
    (β.map g).comp (α.map f) = (β'.map g').comp (α'.map f') :=
  Panel.Map.value_square s fun i => pull_square s (NatTrans.congr_app e i)

end Arrow

end Base

namespace Diagram

variable (p) [CharP k p] [CharP l p]

omit [Fact p.Prime] in
lemma base_mod : (LogSch.units (Sp k)).IsMod p :=
  (LogSch.unitsChart k).isMod (CharP.cast_eq_zero _ p)

def froben (X : Diagram J k) : DAcross (frobenius k p) X X :=
  (LogFam.dFrob X (base_mod p)).castBase (LogSch.toUnits_ext (Scheme.frobenius_Sp _))

lemma froben_nat (f : DAcross σ Y X) :
    (Y.froben p).total ≫ f.total = f.total ≫ (X.froben p).total :=
  NatTrans.ext (funext fun _ => (LogSch.frob_naturality ..).symm)

def iter (X : Diagram J k) : ∀ n, DAcross (iterateFrobenius k p n) X X
  | 0 => (DAcross.refl _).castBase (by rw [iterateFrobenius_zero])
  | n+1 => (X.froben p).compOver (iter X n) (by rw [iterateFrobenius_add, iterateFrobenius_one])

lemma iter_zero (X : Diagram J k) : (X.iter p 0).total = 𝟙 _ := rfl

lemma iter_succ (X : Diagram J k) (n) :
    (X.iter p (n+1)).total = (X.iter p n).total ≫ (X.froben p).total := rfl

lemma iter_nat (f : DAcross σ Y X) (n : ℕ) :
    (Y.iter p n).total ≫ f.total = f.total ≫ (X.iter p n).total := by
  induction n with
  | zero => rw [iter_zero, iter_zero, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [iter_succ, iter_succ, Category.assoc, froben_nat,
      ← Category.assoc, ih, Category.assoc]

/-- Crystalline cohomology of diagrams (and cells over diagrams). -/
abbrev crys (X : Diagram J k) := (witt p k).packet X

/-- Semilinear crystalline Frobenius, on cohomology and cell cohomology. -/
def phi (X : Diagram J k) : (X.crys p).Map (X.crys p) :=
  (witt.map p (frobenius k p)).map (X.froben p)

end Diagram

/-! ## Constant diagrams -/

def Diagram.constant (X : Fam k) (J : Type*) [Category* J] : Diagram J k :=
  (Functor.const J).obj X

def Across.constant {X : Fam k} {Y : Fam l} (f : Across σ Y X)
    (J : Type*) [Category* J] :
    DAcross σ (.constant Y J) (.constant X J) where
  app _ := f
  naturality a := show 𝟙 _ ≫ f.hom = f.hom ≫ 𝟙 _ by simp

lemma Across.constant_cart {X : Fam k} {Y : Fam l} {f : Across σ Y X}
    (h : f.IsBC) (J : Type*) [Category* J] : (f.constant J).IsBC :=
  ⟨h.base, fun _ => h⟩

lemma ordinary_cart {X : SchFT k} {Y : SchFT l} {f : Y.X ⟶ X.X}
    (sq : IsPullback f Y.π X.π (Sp.map σ)) :
    (Across.ordinary σ f sq.w).IsBC :=
  ⟨LogSch.unitsMap_strict _, LogSch.unitsMap_strict _, sq⟩

abbrev just (X : SchFT k) := Diagram.constant (ordinary X) Unit

def justMap {X : SchFT k} {Y : SchFT l} (σ : k →+* l)
    (f : Y.X ⟶ X.X) (w : f ≫ X.π = Y.π ≫ Sp.map σ) :
    DAcross σ (just Y) (just X) :=
  (Across.ordinary σ f w).constant Unit

lemma just_cart {X : SchFT k} {Y : SchFT l} {f : Y.X ⟶ X.X}
    (sq : IsPullback f Y.π X.π (Sp.map σ)) : (justMap σ f sq.w).IsBC :=
  Across.constant_cart (ordinary_cart sq) Unit

variable (p) [CharP k p]

lemma just_frob (X : SchFT k) :
    (just X).froben p = justMap _ _ (frob_w p X) :=
  d_ext <| NatTrans.ext (funext fun _ => LogSch.toUnits_ext rfl)

lemma just_phi (X : SchFT k) (i : ℤ) (x : H p X i) :
    ((just X).phi p).H () i x = H.phi p X i x := by
  rw [Diagram.phi, just_frob]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
