module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.Towers

/-!
# Model evaluation

An actual map, built by roofs at the cochain level. For Y over R
and X over k, reducing R to k. Given d : X → Y. The formal log
de Rham packet of Y is `Y.formal`: derived limit of log forms on
reductions of Y over the reductions of R. There is for coordinate Y
a canonical map `Y.formal` → the crystalline packet of X; in particular
a map from log de Rham on Y.

This is also the construction of the crystalline/log de Rham
comparison when d is mod p (`ModP` on the base and d cartesian).
The map from the formal theory is then an isomorphism. Here by
construction we present this in the de Rham → crystalline direction.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory

variable {p : ℕ} {J : Type*} [Category* J]
variable {k l R S T V : Type} [CommRing k] [CommRing l]
  [CommRing R] [CommRing S] [CommRing T] [CommRing V]
variable {X : Diagram J R} {Y : Diagram J S} {Z : Diagram J T}
    {σ : R →+* S} {τ : S →+* T}

def Diagram.Coord (X : Diagram J R) : Prop := ∀ i, (X.obj i).π.HasCoord

namespace Fine
attribute [local irreducible] trMap CxSh.god

attribute [local irreducible] CxSh.Arrow.rg TraySh.U TraySh.U.map

def panel (X : Diagram J R) : Panel J R where
  obj i := Cup.rg (scal (X.obj i))
  res u := trRG (map (.ofHom (X.map u)))
  res_ok u := Cup.maps_rg (maps _)
  res_id i := trRG_id (map_id (by simp))
  res_comp u v := by
    symm
    have t := trRG_comp (map_comp (f := .ofHom (X.map v)) (g := .ofHom (X.map u))
      (r := .ofHom (X.map (u ≫ v))) rfl (by simp))
    exact t

def morph (f : DAcross σ Y X) : (panel X).Map (panel Y) where
  scal := σ
  app j := trRG (map (f.app j))
  ok _ := Cup.maps_rg (maps _)
  nat u := trRG_square (map_square rfl (by simpa using f.naturality u))

lemma morph_square {Y' : Diagram J V} {σ' : R →+* V} {τ' : V →+* T}
    {f : DAcross σ Y X} {g : DAcross τ Z Y}
    {f' : DAcross σ' Y' X} {g' : DAcross τ' Z Y'}
    (s : τ.comp σ = τ'.comp σ') (e : g.total ≫ f.total = g'.total ≫ f'.total) :
    (morph g).comp (morph f) = (morph g').comp (morph f') :=
  Panel.Map.ext s (fun j => trRG_square (map_square s (NatTrans.congr_app e j)))

lemma forms_square {A : Fam R} {B : Fam S} (hx : A.π.HasCoord) (hy : B.π.HasCoord)
    (f : Across σ B A) :
    (drMap f).comp (cRG (toForms hx)) = (cRG (toForms hy)).comp (trRG (map f)) :=
  cRG_square (forms_nat hx hy f)

def toDR (hx : X.Coord) : (panel X).Map X.drPanel where
  scal := .id _
  app j := cRG (toForms (hx j))
  ok j := Cup.maps_rg (forms_maps (hx j))
  nat _ := forms_square _ _ _

lemma toDR_nat (hx : X.Coord) (hy : Y.Coord) (f : DAcross σ Y X) :
    (toDR hy).comp (morph f) = f.drPanel.comp (toDR hx) :=
  Panel.Map.ext rfl fun j => (forms_square (hx j) (hy j) (f.app j)).symm

variable [Fact p.Prime] {a : Base p R k} {b : Base p S l}
    (h : IsNilpotent (p : R)) (i : IsNilpotent (p : S))
    {A : Diagram J k} {B : Diagram J l}

def toCoarse (d : DAcross a.red A X) :
    (panel X).Map (a.term h A) where
  scal := .id _
  app j := trRG (drop h (d.app j)).arrow
  ok _ := Cup.maps_rg (drop_maps _ _)
  nat u := trRG_square (drop_nat _ _ _ _ _ _ _ rfl (by simpa using d.naturality u))

lemma toCoarse_nat (dx : DAcross a.red A X) (dy : DAcross b.red B Y)
    (α : Base.Arrow a b)
    (f : DAcross σ Y X) (g : DAcross α.res B A)
    (s : α.scal = σ) (e : g.total ≫ dx.total = dy.total ≫ f.total) :
    (α.term h i g).comp (toCoarse h dx) = (toCoarse i dy).comp (morph f) := by
  subst σ
  exact Panel.Map.ext rfl fun j =>
    trRG_square (drop_nat _ _ _ _ _ _ _ rfl (NatTrans.congr_app e j))

end Fine

lemma DAcross.drPanel_square {Y' : Diagram J V} {σ' : R →+* V} {τ' : V →+* T}
    {f : DAcross σ Y X} {g : DAcross τ Z Y}
    {f' : DAcross σ' Y' X} {g' : DAcross τ' Z Y'}
    (s : τ.comp σ = τ'.comp σ') (e : g.total ≫ f.total = g'.total ≫ f'.total) :
    g.drPanel.comp f.drPanel = g'.drPanel.comp f'.drPanel :=
  Panel.Map.ext s (fun j => drMap_square (NatTrans.congr_app e j))

/-! ## Reduction towers -/

namespace Diagram

variable (p) (X)

abbrev red (n) := X.fiber (Tr.of p R n)
abbrev down (n) := X.proj (Tr.of p R n)

lemma down_cart (n) : (X.down p n).IsBC := X.cart _

lemma red_coord (hx : X.Coord) (n) : (X.red p n).Coord :=
  fun j => ((X.down_cart p n).app j).hasCoord (hx j)

def step (n) :
    DAcross (Tr.step p R n) (X.red p n) (X.red p (n+1)) :=
  cartLift (X.down_cart ..) (X.down p n) _ (RingHom.ext Tr.step_of)

@[reassoc] lemma step_down (n) :
    (X.step p n).total ≫ (X.down p _).total = (X.down p n).total :=
  cartLift_comp ..

/-- Formal de Rham: forms in all thicknesses. -/
def completion : Loom J p R where
  term n := (X.red p n).drPanel
  step n := (X.step p n).drPanel
  step_s _ := rfl

def fine : Loom J p R where
  term n := Fine.panel (X.red p n)
  step n := Fine.morph (X.step p n)
  step_s _ := rfl

attribute [local irreducible] drMap dr

def downCone : (X.completion p).Cone X.drPanel where
  scal := .id _
  app n := (X.down p n).drPanel
  app_s _ := rfl
  comm n := Panel.Map.ext (RingHom.ext Tr.step_of) fun j =>
    (drMap_comp ((X.down p (n+1)).app j) ((X.step p n).app j) ((X.down p n).app j)
      (NatTrans.congr_app (X.step_down p n).symm j)).symm

abbrev formal : Packet J R := (X.completion p).total.packet

def complete : X.deRham.Map (X.formal p) := (X.downCone p).total.value

end Diagram

namespace DAcross

variable (p) (f : DAcross σ Y X)

def red (n) : DAcross (Tr.map p σ n) (Y.red p n) (X.red p n) :=
  cartLift (X.down_cart p _) (f.trans (Y.down p n)) _ (RingHom.ext (Tr.map_of σ))

@[reassoc] lemma red_down (n) :
    (f.red p n).total ≫ (X.down p n).total = (Y.down p n).total ≫ f.total :=
  cartLift_comp ..

lemma step_red (n) :
    (Y.step p n).total ≫ (f.red p (n+1)).total =
      (f.red p n).total ≫ (X.step p n).total := by
  refine cart_ext (X.down_cart p (n+1)) (g := (f.red p _).trans (Y.step p _))
    (g' := (X.step p _).trans (f.red p _)) (Tr.square _) ?_
  rw [trans_total, trans_total, Category.assoc, red_down, Diagram.step_down_assoc,
    Category.assoc, Diagram.step_down, red_down]

def completion : (X.completion p).Map (Y.completion p) where
  scal := σ
  app n := (f.red p n).drPanel
  app_s _ := rfl
  comm n := drPanel_square (Tr.square _) (f.step_red p n)

def fine : (X.fine p).Map (Y.fine p) where
  scal := σ
  app n := Fine.morph (f.red p n)
  app_s _ := rfl
  comm n := Fine.morph_square (Tr.square _) (f.step_red p n)

def formal : (X.formal p).Map (Y.formal p) := (f.completion p).total.value

lemma complete :
    (f.formal p).comp (X.complete p) = (Y.complete p).comp f.deRham :=
  Panel.Map.square (Loom.Cone.square rfl fun n =>
    drPanel_square (RingHom.ext (Tr.map_of _)) (f.red_down p n))

end DAcross

namespace Diagram

variable (p) (X)

def eval (hx : X.Coord) : (X.fine p).Map (X.completion p) where
  scal := .id _
  app n := Fine.toDR (X.red_coord p hx n)
  app_s _ := Tr.map_id.symm
  comm _ := (Fine.toDR_nat ..).symm

abbrev fineH := (X.fine p).total.packet

def evalH (hx : X.Coord) : (X.fineH p).Map (X.formal p) :=
  (X.eval p hx).total.value

lemma evalH_nat (hx : X.Coord) (hy : Y.Coord) (f : DAcross σ Y X) :
    (Y.evalH p hy).comp (f.fine p).total.value =
      (f.formal p).comp (X.evalH p hx) :=
  Panel.Map.square (Loom.Map.square rfl fun _ => Fine.toDR_nat ..)

attribute [local irreducible] CxSh.Arrow.rg CxSh.god
lemma eval_qiso [Fact p.Prime] [Tray.Poincare.{0}] (hx : X.Coord) (j : J) :
    ((X.eval p hx).total.app j).Qiso :=
  Loom.Map.qiso _ _ fun n => Fine.eval_rg
    (pow_pos (Fact.out : p.Prime).pos _) (Deep.Red.kill _ _)
    (X.red_coord p hx n j)

lemma evalH_bij [Fact p.Prime] [Tray.Poincare.{0}] (hx : X.Coord) :
    (X.evalH p hx).Bij :=
  Panel.Map.value_bij _ (X.eval_qiso p hx)

lemma evalH_bc [Fact p.Prime] [Tray.Poincare.{0}] (hx : X.Coord) :
    (X.evalH p hx).BC :=
  (Packet.Map.bc_iff (show Function.Bijective (X.evalH p hx).scal from
      Function.bijective_id)).mpr (X.evalH_bij p hx)

end Diagram

variable {a : Base p R k} {b : Base p S l}
  {A : Diagram J k} {B : Diagram J l}

namespace Base

lemma ModP.level (m : a.ModP) (n) : (a.level n).ModP where
  surj := by
    intro y
    obtain ⟨x,rfl⟩ := m.surj y
    exact ⟨_, a.level_of n x⟩
  ker := by
    have surj : Function.Surjective (Tr.of p R n) := Deep.Red.surj _ _
    have eq : (a.level n).red.comp (Tr.of p R n) = a.red :=
      RingHom.ext (a.level_of _)
    rw [← Ideal.map_comap_of_surjective (Tr.of p R n) surj (RingHom.ker _),
      show Ideal.comap (Tr.of p R n) (RingHom.ker (a.level n).red) =
        RingHom.ker ((a.level n).red.comp (Tr.of p R n)) from rfl, eq, m.ker, Ideal.map_span, Set.image_singleton, map_natCast]

variable (a) (d : DAcross a.red A X)

def enter (n) : DAcross (a.level n).red A (X.red p n) :=
  cartLift (X.down_cart p n) d _ (RingHom.ext (a.level_of n))

@[reassoc] lemma enter_down (n) :
    (a.enter d n).total ≫ (X.down p n).total = d.total :=
  cartLift_comp ..

variable [Fact p.Prime]

def drop : (X.fine p).Map (a.loom A) where
  scal := .id _
  app n := Fine.toCoarse (Tr.nil ..) (a.enter d n)
  app_s _ := Tr.map_id.symm
  comm n := Fine.toCoarse_nat _ _ _ _ _ _ _ rfl (by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    refine cart_ext (X.down_cart p (n+1))
      (g' := (X.step p n).trans (a.enter d n)) (a.step n).comm ?_
    rw [enter_down, DAcross.trans_total, Category.assoc, Diagram.step_down, enter_down])

attribute [local irreducible] CxSh.Arrow.rg CxSh.god
lemma drop_qiso [Tray.Poincare.{0}] (m : a.ModP) (c : d.IsBC) (hx : X.Coord) (j : J) :
    ((a.drop d).total.app j).Qiso :=
  Loom.Map.qiso _ _ (fun n => Fine.drop_rg (Tr.nil ..) (m.level n)
    (X.red_coord p hx n j)
    ((cartLift_cart (X.down_cart p _) c _ (RingHom.ext (a.level_of n))).app j))

variable {a}

lemma drop_nat (e : DAcross b.red B Y)
    (α : Arrow a b) (f : DAcross σ Y X) (g : DAcross α.res B A)
    (s : α.scal = σ) (t : g.total ≫ d.total = e.total ≫ f.total) :
    (α.loom g).total.comp (a.drop d).total =
      (b.drop e).total.comp (f.fine p).total := by
  subst σ
  exact Loom.Map.square rfl fun n =>
    Fine.toCoarse_nat _ _ _ _ _ _ _ rfl (by
      refine cart_ext (X.down_cart p n) (g := (a.enter d n).trans g)
        (g' := (f.red p n).trans (b.enter e n)) (α.level n).comm ?_
      rw [DAcross.trans_total, Category.assoc, enter_down, DAcross.trans_total,
        Category.assoc, DAcross.red_down, enter_down_assoc, t])

variable (a)

def dropH : (X.fineH p).Map (a.packet A) :=
  (Panel.change (a.panel_eq A).symm).value.comp (a.drop d).total.value

private lemma undo {P Q : Panel J R} (e : P = Q) :
    (Panel.change e).comp (Panel.change e.symm) = Q.id := by subst Q; rfl

lemma feed_drop :
    (a.feed A).value.comp (a.dropH d) = (a.drop d).total.value := by
  rw [dropH, ← Packet.Map.comp_assoc, Panel.Map.value_comp, feed, undo,
    Panel.id_value, Packet.Map.id_comp]

lemma feed_mono : (a.feed A).value.Mono :=
  fun _ => (a.feed_bij A _).injective

variable [Tray.Poincare.{0}]

omit [Tray.Poincare] in
lemma dropH_scal : (a.dropH d).scal = .id _ := rfl

omit [Tray.Poincare] in
lemma compare_w (hx : X.Coord) :
    (RingHom.id R).comp (X.evalH p hx).scal = (a.dropH d).scal :=
  Eq.trans (show _ = RingHom.id R from rfl) (a.dropH_scal d).symm

/-- Comparison, for the formal completion. -/
def compare (hx : X.Coord) : (X.formal p).Map (a.packet A) :=
  (X.evalH_bc p hx).lift (a.dropH d) (.id _) (a.compare_w d hx)

lemma compare_eval (hx : X.Coord) :
    (a.compare d hx).comp (X.evalH p hx) = a.dropH d :=
  Packet.Map.BC.lift_comp ..

lemma compare_bc (m : a.ModP) (c : d.IsBC) (hx : X.Coord) :
    (a.compare d hx).BC :=
  (X.evalH_bc p hx).lift_bc
    (Packet.Map.BC.comp
      ((Packet.Map.bc_iff (show Function.Bijective _ from Function.bijective_id)).mpr
        (Panel.Map.value_bij _ (Panel.change_qiso _)))
      ((Packet.Map.bc_iff (show Function.Bijective _ from Function.bijective_id)).mpr
        (Panel.Map.value_bij _ (a.drop_qiso d m c hx))))
    (.id _) (a.compare_w d hx)

lemma compare_bij (m : a.ModP) (c : d.IsBC) (hx : X.Coord) :
    (a.compare d hx).Bij :=
  (Packet.Map.bc_iff (show Function.Bijective _ from Function.bijective_id)).mp
    (a.compare_bc d m c hx)

variable {a}

omit [Tray.Poincare] in
lemma dropH_nat (e : DAcross b.red B Y)
    (α : Arrow a b) (f : DAcross σ Y X) (g : DAcross α.res B A)
    (s : α.scal = σ) (t : g.total ≫ d.total = e.total ≫ f.total) :
    (α.map g).comp (a.dropH d) =
      (b.dropH e).comp (f.fine p).total.value := by
  refine b.feed_mono.cancel ?_ ?_
  · change α.scal.comp (a.dropH d).scal = (b.dropH e).scal.comp σ
    rw [dropH_scal, dropH_scal, s, RingHom.comp_id, RingHom.id_comp]
  · unfold Arrow.map
    erw [← Packet.Map.comp_assoc, Panel.Map.square (α.feed g),
      Packet.Map.comp_assoc, feed_drop, Panel.Map.square (drop_nat d e α f g s t)]
    exact (congrArg (fun z => Packet.Map.comp z _) (b.feed_drop e).symm).trans
      (Packet.Map.comp_assoc ..)

lemma compare_nat (hx : X.Coord) (e : DAcross b.red B Y) (hy : Y.Coord)
    (α : Arrow a b) (f : DAcross σ Y X) (g : DAcross α.res B A)
    (s : α.scal = σ) (t : g.total ≫ d.total = e.total ≫ f.total) :
    (α.map g).comp (a.compare d hx) = (b.compare e hy).comp (f.formal p) := by
  refine (X.evalH_bc p hx).cancel ?_ ?_
  · change α.scal.comp (RingHom.id _) = (RingHom.id _).comp σ
    rw [s, RingHom.comp_id, RingHom.id_comp]
  · erw [Packet.Map.comp_assoc, compare_eval, dropH_nat d e α f g s t]
    symm
    erw [Packet.Map.comp_assoc, ← Diagram.evalH_nat p X hx hy f, ← Packet.Map.comp_assoc,
      compare_eval]

/-- Map from model de Rham cohomology to crystalline cohomology. -/
def model (a : Base p R k) (d : DAcross a.red A X) (hx : X.Coord) :
    X.deRham.Map (a.packet A) :=
  (a.compare d hx).comp (X.complete p)

lemma model_nat (hx : X.Coord) (e : DAcross b.red B Y) (hy : Y.Coord)
    (α : Arrow a b) (f : DAcross σ Y X) (g : DAcross α.res B A)
    (s : α.scal = σ) (t : g.total ≫ d.total = e.total ≫ f.total) :
    (α.map g).comp (a.model d hx) = (b.model e hy).comp f.deRham := by
  unfold model
  rw [← Packet.Map.comp_assoc, compare_nat d hx e hy α f g s t,
    Packet.Map.comp_assoc, DAcross.complete, Packet.Map.comp_assoc]

end Base

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
