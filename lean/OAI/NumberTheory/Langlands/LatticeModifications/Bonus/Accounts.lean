module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-!
# Right denominators and accounting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

open _root_.CategoryTheory DG Emission PIT Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}]

namespace Port
variable (P : Port K T)

/-- Plate-by-plate right denominator. -/
structure Coupon {a b} (f : P.Edge a b) where
  c : P.V
  d : P.Old b c
  n : P.Old a c
  eqn : n.shoot = f.shoot.seq d.shoot
  clears {p} : P.live b p → P.live c p ∧ IsIso (P.paint d.shoot p)

/-- Accounting on plates. -/
structure Solvent : Prop where
  ident (a : P.V) : ∃ e : P.Edge a a, e.shoot = Shoot.id _ _
  enlarge {a b} (f : P.Old a b) : ∃ g : P.Edge a b, g.shoot = f.shoot
  agree {a b} {f g : P.Shot a b} : P.Same f g → ∀ p, P.paint f p = P.paint g p
  id {a p} : P.live a p → P.paint (a := a) (b := a) (Shoot.id _ _) p = 𝟙 _
  zero {a b} (p) : P.paint (a := a) (b := b) 0 p = 0
  add {a b} (f g : P.Shot a b) (p) : P.paint (f+g) p = P.paint f p + P.paint g p
  seq {a b c} (f : P.Shot a b) (g : P.Shot b c) {p} :
    P.live a p → P.live b p → P.live c p →
      P.paint (f.seq g) p = P.paint f p ≫ P.paint g p
  coupon {a b} (f : P.Edge a b) : Nonempty (P.Coupon f)

structure Accountant extends P.Solvent where
  scan : Scan P.G P.bill.roll
  detects : scan.Detects P.bill.test.high

namespace Accountant
variable {P} (s : P.Accountant)
variable {a b : P.V}

include s in
lemma live (a) : ∀ᶠ p in P.bill.test.high, P.live a p := s.detects.live _

omit s in
lemma stroke (d : P.Old a b) (p) :
    P.bill.roll.stroke (i := P.key a) (j := P.key b) (P.horizon d) p = P.paint d.shoot p :=
  rfl

lemma sees_old (d : P.Old a b) {p} (x : P.live a p) (y : P.live b p) :
    s.scan.sees p (P.old d) (P.paint d.shoot p) := by
  rw [← stroke]
  unfold old
  exact s.detects.stroke (i := P.key a) (j := P.key b) (P.horizon d) x y

include s in
lemma iso {f : P.Edge a b} (r : P.Coupon f) : IsIso (P.old r.d) := by
  apply s.detects.iso
  filter_upwards [s.live b] with p y
  obtain ⟨z,h⟩ := r.clears y
  exact ⟨_,s.sees_old _ y z,h⟩

/-- Recovering the new arrow from old ones; test on every live plate. -/
structure Receives (f : P.Edge a b) (v : P.bond a ⟶ P.bond b) : Prop where
  sees {p} : P.live a p → P.live b p → s.scan.sees p v (P.paint f.shoot p)
  coupon : ∃ r : P.Coupon f, v ≫ P.old r.d = P.old r.n

lemma exists_receives (f : P.Edge a b) : ∃ v, s.Receives f v := by
  obtain ⟨r⟩ := s.coupon f
  have := s.iso r
  refine ⟨P.old r.n ≫ inv (P.old r.d), ⟨?_, r, by simp⟩⟩
  intro p x y
  obtain ⟨z,inst⟩ := r.clears y
  have e := s.detects.inv (f := asIso (P.old r.d))
    (a := asIso (P.paint r.d.shoot p)) (s.sees_old _ y z)
  have h : P.paint r.n.shoot p = P.paint f.shoot p ≫ P.paint r.d.shoot p := by
    rw [r.eqn, s.seq _ _ x y z]
  rw [show P.paint f.shoot p = P.paint r.n.shoot p ≫ inv (P.paint r.d.shoot p) by rw [h]; simp]
  exact s.detects.seq (s.sees_old _ x z) e

def ext : P.Extension := ⟨fun f => (s.exists_receives f).choose⟩

theorem receives (f : P.Edge a b) : s.Receives f (s.ext.bonus f) :=
  (s.exists_receives f).choose_spec

theorem sees (f : P.Edge a b) {p} (x : P.live a p) (y : P.live b p) :
    s.scan.sees p (s.ext.bonus f) (P.paint f.shoot p) :=
  (s.receives f).sees x y

include s in
lemma read {f : P.Edge a b} {v : P.bond a ⟶ P.bond b}
    (h : ∀ᶠ p in P.bill.test.high, s.scan.sees p v (P.paint f.shoot p)) :
    s.ext.bonus f = v := by
  apply s.detects.eq
  filter_upwards [s.live a,s.live b,h] with p x y e
  exact ⟨_,s.sees f x y,e⟩

lemma accounted : s.ext.Accounted where
  enlarge := s.enlarge
  old {a b} f _ eq := by
    apply s.read
    rw [eq]
    filter_upwards [s.live a,s.live b] with p x y
    exact s.sees_old _ x y
  comp {a b c} f g _ e := by
    apply s.read
    filter_upwards [s.live a,s.live b,s.live c] with p x y z
    change s.scan.sees p _ _
    rw [s.agree e,s.seq _ _ x y z]
    exact s.detects.seq (s.sees f x y) (s.sees g y z)
  zero {a b} _ e := by
    apply s.read
    filter_upwards [s.live a,s.live b] with p x y
    change s.scan.sees p _ _
    rw [s.agree e,s.zero]
    exact s.detects.zero x y
  add {a b} f g _ e := by
    apply s.read
    filter_upwards [s.live a,s.live b] with p x y
    change s.scan.sees p _ _
    rw [s.agree e,s.add]
    exact s.detects.add (s.sees f x y) (s.sees g x y)
  agree {a b} _ g e := by
    apply s.read
    filter_upwards [s.live a,s.live b] with p x y
    change s.scan.sees p _ _
    rw [s.agree e]
    exact s.sees g x y
  id {a} _ e := by
    apply s.read
    filter_upwards [s.live a] with p x
    change s.scan.sees p _ _
    rw [e,s.id x]
    exact s.detects.refl x
  denom f := by
    obtain ⟨r,e⟩ := (s.receives f).coupon
    exact ⟨_,_,_,s.iso r,r.eqn,e⟩

include s

lemma every {i j} (u : P.bill.seeds.edge i j) :
    ∃ f : P.Edge i.1 j.1, f.shoot = P.bill.grove.shoot _ u := by
  cases u with
  | horizontal d _ => exact s.enlarge d
  | vertical a _ => exact s.ident a

lemma covers_atom (u : P.bill.seeds.edge (P.key a) (P.key b)) :
    ∃ f, s.ext.bonus (a := a) (b := b) f = P.G.map u := by
  obtain ⟨f,h⟩ := s.every u
  refine ⟨f,s.read ?_⟩
  rw [h]
  filter_upwards [s.live a,s.live b] with p x y
  exact s.detects.stroke u x y

end Accountant

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus

/-!
# Equivalence criterion for enlarging the seed graph
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

open _root_.CategoryTheory DG

section
variable {C D : Type} [Category.{0} C] [Category.{0} D] {K : Graph}
    (y : K.Rep D) (f : C ⥤ D) (g : D ⥤ C)

/-- The composite gf is full and g is faithful on given vertices. Thus if f lifts
the vertices up to iso, f lifts all edges too. -/
private lemma lifts [(f ⋙ g).Full]
    (faith : ∀ i j, Function.Injective (g.map (X := y.obj i) (Y := y.obj j)))
    (h : ∀ i, ∃ x, Nonempty (f.obj x ≅ y.obj i)) :
    ∃ x : K.Rep C, Nonempty (x.post f ≅ y) := by
  choose a ha using h
  let e := fun i => (ha i).some
  have edge {i j} (r : K.edge i j) : ∃ u : a i ⟶ a j,
      f.map u ≫ (e j).hom = (e i).hom ≫ y.map r := by
    obtain ⟨u,hu⟩ := (f ⋙ g).map_surjective (X := a i) (Y := a j)
      (g.map ((e i).hom ≫ y.map r ≫ (e j).inv))
    rw [Functor.comp_map] at hu
    refine ⟨u, (Iso.inv_comp_eq _).mp (faith i j ?_)⟩
    rw [g.map_comp, g.map_comp, hu, ← g.map_comp, ← g.map_comp,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  choose k hk using @edge
  exact ⟨⟨a,k⟩, ⟨Graph.Rep.isoMk e hk⟩⟩

end

variable {ι : Type} {L : Lab ι} {A B : Scene L} {m : Seal.Mode}

section
variable {r} {g : (B.sec m).C ⟶ (A.sec m).C}

private lemma also_tiny (t : A.Tiny m) (h : B.Runs m (A.sec m).P.price r g)
    (fr : ∀ i, ∃ j, Nonempty ((A.gen m).obj j ≅ g.h.obj ((B.gen m).obj i))) :
    B.Tiny m := by
  choose j hj using fr
  intro J _ v _ ε
  obtain ⟨z,hz,q⟩ := t J (j ∘ v) ε
  let P := (A.sec m).P.price z
  exact ⟨z,hz,fun i => ⟨(h hz).high_iff.mp (P.high_iso (q i).1 (hj (v i)).some),
    (h hz).low_iff.mp (P.low_iso (q i).2 (hj (v i)).some)⟩⟩

/-- Suppose g from new to old runs all prices and matches the old seed representation
via a representation whose vertices include up to iso all new seeds.
Then g is an enhanced equivalence. -/
lemma grants [SealLaw] (y : A.seed.Rep (B.sec m).C.Obj)
    (a : A.Ready) (b : B.Ready) (t : A.Tiny m)
    (surj : ∀ i, ∃ j, Nonempty (y.obj j ≅ (B.gen m).obj i))
    (h : B.Runs m (A.sec m).P.price r g)
    (i : y.post g.h ≅ A.gen m) :
    IsIso g := by
  let f := A.go m (B.sec m).P.price y
  choose j hj using surj
  have tb := also_tiny t h fun k =>
    ⟨j k, ⟨(Graph.Rep.isoAt i (j k)).symm ≪≫ g.h.mapIso (hj k).some⟩⟩
  obtain ⟨af, (fg : f ≫ g = 𝟙 _)⟩ := a.split (fun _ hz => b.complete m hz) h i
  have : (f.h ⋙ g.h).Full := by
    have d := (f.hComp g).symm
    rw [fg] at d
    exact Functor.Full.of_iso (d ≪≫ DMap.hId _).symm
  obtain ⟨x,⟨ix⟩⟩ := lifts (B.gen m) f.h g.h (tb.faithful h) fun k =>
    ⟨(A.gen m).obj (j k), ⟨Graph.Rep.isoAt af.gen.some (j k) ≪≫ (hj k).some⟩⟩
  obtain ⟨_,kf⟩ := b.split (fun _ hz => a.complete m hz) (f := f) af.shows ix
  refine ⟨⟨f,?_,fg⟩⟩
  have e : g = B.go m (A.sec m).P.price x := by
    nth_rw 1 [← Category.id_comp g]
    rw [← kf,Category.assoc,fg,Category.comp_id]
  exact e.symm ▸ kf

end

section

variable {C D : Type} [Category.{0} C] [Category.{0} D] {H K : Graph}
    [Preadditive C] [Preadditive D]

/-- x recovers all vertices and all (nonzero) seed arrows of y. -/
def Covers {C : Type} [Category.{0} C] [Preadditive C]
    (x : K.Rep C) (y : H.Rep C) : Prop :=
  ∃ (v : H.Obj → K.Obj) (j : ∀ i, x.obj (v i) ≅ y.obj i),
    Function.Surjective v ∧ ∀ {a b} (u : H.edge a b), y.map u = 0 ∨
      ∃ w : K.edge (v a) (v b), x.map w ≫ (j b).hom = (j a).hom ≫ y.map u

lemma Covers.pull {x : K.Rep C} {y : H.Rep C} (h : Covers x y)
    {g : D ⥤ C} [g.Additive] {z : K.Rep D} (i : z.post g ≅ x) :
    ∃ r : H.Rep D, (∀ a, ∃ b, Nonempty (r.obj b ≅ z.obj a)) ∧
      Nonempty (r.post g ≅ y) := by
  obtain ⟨v,j,surj,E⟩ := h
  let e a : g.obj (z.obj (v a)) ≅ y.obj a := Graph.Rep.isoAt i _ ≪≫ j a
  have arrow {a b} (u : H.edge a b) :
      ∃ f, g.map f ≫ (e b).hom = (e a).hom ≫ y.map u := by
    rcases E u with hu|⟨w,hw⟩
    · exact ⟨0, by rw [hu,g.map_zero,Limits.zero_comp,Limits.comp_zero]⟩
    · refine ⟨z.map w, ?_⟩
      change (z.post g).map w ≫ i.hom.app _ ≫ (j b).hom =
        (i.hom.app _ ≫ (j a).hom) ≫ _
      rw [← Category.assoc, i.hom.naturality, Category.assoc, hw, Category.assoc]
  choose f hf using @arrow
  refine ⟨⟨_,f⟩, fun a => ?_, ⟨Graph.Rep.isoMk e hf⟩⟩
  obtain ⟨b,rfl⟩ := surj a
  exact ⟨b,⟨.refl _⟩⟩

end

/-- Apply to a new scene *defined* by representing the enlarged quiver in the old
seal and testing it, with nothing else to prove about arrows in the new seal. -/
theorem enlarged [SealLaw]
    (a : A.Ready) (b : B.Ready) (t : A.Tiny m)
    {p : (A.sec m).C ⟶ B.house.C}
    (h : A.Runs m B.house.P.price 1 p)
    {x : B.seed.Rep (A.sec m).C.Obj}
    (xe : Covers x (A.gen m))
    (test : x.post p.h ≅ B.eval) :
    ∃ i : (B.sec m).C ≅ (A.sec m).C,
      B.At m (A.sec m).P.price x 1 i.hom ∧ i.hom ≫ p = B.see m := by
  obtain ⟨atg,eq⟩ := b.lift (r := 1) (g := x) (F := B.see m)
    (fun _ hz => a.complete m hz) (fun _ hz => m.complete (b hz)) h
    (by rw [one_mul]; exact (b.see m).of_iso test.symm)
  obtain ⟨y,hy,⟨i⟩⟩ := xe.pull atg.gen.some
  have := grants y a b t hy atg.runs i
  exact ⟨asIso (B.go m (A.sec m).P.price x), atg,eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus

/-!
# Certificate from coupons
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

open _root_.CategoryTheory DG

section
variable {C A B T : Type*} [Category* C] [Category* A] [Category* B] [Category* T]
  {G : Graph} {x : G.Rep C} {R : Roll G T A}
  {F : A ⥤ B} {V : C ⥤ (T ⥤ B)}

/-- When a bonus stroke is a right fraction, a frame also commutes with it. -/
lemma fraction (r : (R.post F).Frame (x.post V)) {a b c}
    (f : x.obj a ⟶ x.obj b) (d : G.edge b c) (n : G.edge a c) (e : f ≫ x.map d = x.map n)
    {p} (la : R.live a p) (lb : R.live b p) (lc : R.live c p)
    [IsIso (R.stroke d p)] (u : R.obj a p ⟶ R.obj b p)
    (m : R.stroke n p = u ≫ R.stroke d p) :
    (V.map f).app p ≫ (r.leg b p lb).hom =
      (r.leg a p la).hom ≫ F.map u := by
  have nd : (V.map (x.map d)).app p ≫ (r.leg c p lc).hom =
      (r.leg b p lb).hom ≫ F.map (R.stroke d p) := r.naturality d p lb lc
  have nn : (V.map (x.map n)).app p ≫ (r.leg c p lc).hom =
      (r.leg a p la).hom ≫ F.map (R.stroke n p) := r.naturality n p la lc
  rw [← cancel_mono (F.map (R.stroke d p)), Category.assoc, ← nd, ← Category.assoc,
    ← NatTrans.comp_app, ← V.map_comp, e, nn, m, F.map_comp, Category.assoc]

end

open Emission PIT Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}]

namespace Port
variable (P : Port K T)

namespace Accountant
variable {P} (s : P.Accountant)

section
variable {B : Type*} [Category* B] {F : P.heart.C ⥤ B}
  {V : P.D.C.Obj ⥤ (P.bill.edict.Packet ⥤ B)}

def overlay (r : (P.bill.roll.post F).Frame (P.G.post V)) :
    (P.roll.post F).Frame (s.ext.seeds.post V) where
  vertex a := ⟨(r.vertex (P.key a)).iso, (r.vertex (P.key a)).naturality⟩
  naturality {a b} f p x y := by
    obtain ⟨q,e⟩ := (s.receives f).coupon
    obtain ⟨z,h⟩ := q.clears y
    have : IsIso (P.bill.roll.stroke (P.horizon q.d) p) := by rw [stroke]; exact h
    refine fraction r (s.ext.bonus f) (P.horizon q.d) (P.horizon q.n)
      e x y z (P.paint f.shoot p) ?_
    rw [stroke, stroke, q.eqn]
    exact s.seq _ _ x y z

end

lemma covers : Covers s.ext.seeds P.G := by
  have all (i) : ∃ a, P.key a = i := by
    rcases i with ⟨a,k⟩
    obtain rfl : (0 : Idle) = k := Subsingleton.elim _ _
    exact ⟨a,rfl⟩
  have key (i : P.bill.seeds.Obj) : P.key i.1 = i := by obtain ⟨a,rfl⟩ := all i; rfl
  refine ⟨Prod.fst,fun i => eqToIso (congrArg P.G.obj (key i)),
    fun a => ⟨P.key a, rfl⟩, ?_⟩
  intro i j u
  obtain ⟨a,rfl⟩ := all i
  obtain ⟨b,rfl⟩ := all j
  obtain ⟨f,h⟩ := s.covers_atom u
  right
  refine ⟨f, ?_⟩
  change s.ext.bonus f ≫ 𝟙 _ = 𝟙 _ ≫ P.G.map u
  rw [Category.comp_id, Category.id_comp,h]

lemma certified [CanvasLaw] {b} (v : P.bill.studio.Valid P.F.cone b) :
    s.ext.Certified where
  toAccounted := s.accounted
  draws Y _ y := by
    obtain ⟨r⟩ := v.look_draws .direct y
    exact ⟨s.overlay (V := (P.look Y).h ⋙ (P.bill.test.portrait Y.metal).view) r⟩
  direct Y y := by
    have h := v.priced y
    have r : (s.ext.scene Y h.feasible).Ready := fun _ z => h.complete z
    exact ⟨_,r,enlarged v.ready r (v.tiny _) (p := P.look Y)
      (v.look _ y).runs s.covers (Iso.refl _)⟩

end Accountant

theorem certified [CanvasLaw] {P : Port K T} {b} (v : P.bill.studio.Valid P.F.cone b)
    (h : P.Solvent) : ∃ e : P.Extension, e.Certified := by
  obtain ⟨s,d⟩ := v.scan .direct
  exact ⟨_, Accountant.certified ⟨h,s,d⟩ v⟩

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus
