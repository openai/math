module

public import Mathlib.Topology.ContinuousMap.Algebra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.TransLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Spread
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.RecordTransport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Placement.Coherence

/-!
# Chord: chart cocycle labels

One on chart moves extends to a framed torsor on its presentation.
Compatible labels over all placements along a map similarly extend
to maps of framed torsors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

open CategoryTheory Sites Chart

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {X Y : Chart κ (Aff k)}

/-- Auxiliary total category over affines with a label on each arrow. -/
structure Ribbon (k : Type) [CommRing k] (_G : Type) where
  aff : Aff k

namespace Ribbon

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Arrow of `Ribbon`. -/
structure Arrow (x y : Ribbon k G) where
  base : x.aff ⟶ y.aff
  value : C(x.aff.space, G)

variable {x y z : Ribbon k G}

omit [Group G] [IsTopologicalGroup G] in
theorem eqn {f g : Arrow x y} (h : f.base = g.base)
    (e : ∀ p, f.value p = g.value p) : f = g := by
  cases f; cases g; congr
  exact ContinuousMap.ext e

instance : Category (Ribbon k G) where
  Hom := Arrow
  id _ := ⟨𝟙 _, 1⟩
  comp f g := ⟨f.base ≫ g.base, g.value.comp (spaceMap f.base) * f.value⟩
  id_comp _ := eqn rfl fun _ => mul_one _
  comp_id _ := eqn rfl fun _ => one_mul _
  assoc _ _ _ := eqn rfl fun _ => (mul_assoc ..).symm

theorem isIso (v : C(x.aff.space, G)) : @IsIso _ _ x x (⟨𝟙 _, v⟩ : x ⟶ x) :=
  ⟨⟨𝟙 _, v⁻¹⟩, eqn rfl fun _ => inv_mul_cancel _, eqn rfl fun _ => mul_inv_cancel _⟩

end Ribbon

/-- A label on moves satisfying cocycle. The label is the *forward*
frame change, inverse of transport value. -/
structure Chord (X : Chart κ (Aff k)) (G : Type) [Group G] [TopologicalSpace G] where
  val : X.Move → C(X.obj.space, G)
  unit (x) : val (Placement.refl _) x = 1
  mult (m n : X.Move) (x) : val (m.thenPlace n) x = val n (spaceMap (X.act m) x) * val m x

namespace Chord

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (c : Chord X G)
  {a b d : X.model.Test}

/-- Labels before inverting vertical moves. -/
def raw : X.raw.Test ⥤ Ribbon k G where
  obj a := ⟨a.base⟩
  map {a b} f := ⟨f.base, (c.val f.move).comp (spaceMap a.data.val)⟩
  map_id _ := Ribbon.eqn rfl fun _ => c.unit _
  map_comp {a b _} f g := Ribbon.eqn rfl fun p => by
    change c.val (f.move.thenPlace g.move) (spaceMap a.data.val p) =
      c.val g.move (spaceMap (f.base ≫ b.data.val) p) * _
    rw [mult, ← f.square]
    rfl

theorem can : CanDescend c.raw := by
  intro a b f hf
  cases hf
  exact Ribbon.isIso _

/-- Labels on presentation. -/
def label : X.model.Test ⥤ Ribbon k G := descend c.raw c.can

set_option backward.isDefEq.respectTransparency false in
theorem base_label (f : a ⟶ b) : (c.label.map f).base = baseMap f := by
  have e (a b : X.model.Test) p m h :
      (c.label.map (gen (a := a) (b := b) p m h)).base = p := by
    unfold label; rw [descend_gen]
    rfl
  refine hom_induction (fun a b f => (c.label.map f).base = baseMap f) ?_ ?_ ?_ a b f
  · intros; rw [e, base_gen]
  · intro S a b m h
    let v := vgen m h
    have H := congrArg Ribbon.Arrow.base (c.label.map_comp v (inv v))
    rw [IsIso.hom_inv_id, c.label.map_id] at H
    have J := baseMap_comp v (inv v)
    rw [IsIso.hom_inv_id, baseMap_id] at J
    have e₁ : (c.label.map v).base = 𝟙 _ := e ..
    have e₂ : baseMap v = 𝟙 _ := base_gen ..
    change 𝟙 _ = (c.label.map v).base ≫ _ at H
    rw [e₁, Category.id_comp] at H
    rw [e₂, Category.id_comp] at J
    exact H.symm.trans J
  · intro _ _ _ _ _ i j
    rw [c.label.map_comp, baseMap_comp, ← i, ← j]
    rfl

/-- Forward label. -/
def run (f : a ⟶ b) : C(a.base.space, G) := (c.label.map f).value

theorem run_id (a) (p) : c.run (𝟙 a) p = 1 := by
  rw [run, c.label.map_id]
  rfl

theorem run_comp (f : a ⟶ b) (g : b ⟶ d) (p) :
    c.run (f ≫ g) p = c.run g (locMap f p) * c.run f p := by
  rw [run, c.label.map_comp, locMap, ← c.base_label]
  rfl

theorem run_gen (p m h) (x) :
    c.run (gen (a := a) (b := b) p m h) x = c.val m (spaceMap (pt a) x) := by
  unfold run label
  rw [descend_gen]
  rfl

/-- Transport law. -/
def law : TransLaw X.model G where
  trans f := (c.run f)⁻¹
  trans_id _ _ := by simp [run_id]
  trans_comp _ _ _ := by simp [run_comp]

theorem law_trans (f : a ⟶ b) (x) : c.law.trans f x = (c.run f x)⁻¹ := rfl

/-- Compatible labels along a map. -/
structure Map (c : Chord X G) (r : Chord Y H)
    (s : Chart.Map X Y) (φ : G →ₜ* H) where
  val : s.Plan → C(X.obj.space, H)
  pre (m : X.Move) (p : s.Plan) (x) :
    val (m.thenPlace p) x = val p (spaceMap (X.act m) x) * φ (c.val m x)
  post (p : s.Plan) (n : Y.Move) (x) :
    val (p.thenPlace n) x = r.val n (spaceMap (s.run p) x) * val p x

namespace Map

variable {c} {r : Chord Y H} {s : Chart.Map X Y} {φ : G →ₜ* H}
  (F : Map c r s φ) (T : TransportOne s)

/-- Label for choice. -/
def here (A : Choice s a) : C(a.base.space, H) :=
  (F.val A.plan).comp (spaceMap (pt a))

/-- Spread by target labels. -/
def target (r : Chord Y H) (T : TransportOne s) :
    Spread (fun a (_ : Choice s a) => (⟨a.base⟩ : Ribbon k H)) where
  map A B f := ⟨baseMap f, r.run (T.send A B f)⟩
  id {a} A := Ribbon.eqn (baseMap_id a) fun x => by
    change r.run (T.send ..) x = _
    erw [T.send_id, run_id]
    rfl
  comp A B C f g := Ribbon.eqn (baseMap_comp f g).symm fun x => by
    change _ = r.run (T.send A C _) x
    erw [← T.send_comp A B C, run_comp, locMap, T.base_send]
    rfl

/-- Source labels with gauge correction. -/
def gauged (A : Choice s a) (B : Choice s b) (f : a ⟶ b) : C(a.base.space, H) :=
  (F.here B).comp (locMap f) *
    ⟨fun x => φ (c.run f x), φ.continuous.comp (c.run f).continuous⟩ * (F.here A)⁻¹

theorem gauged_eq (A : Choice s a) (B : Choice s b) (f : a ⟶ b) (x) :
    F.gauged A B f x = F.here B (locMap f x) * φ (c.run f x) * (F.here A x)⁻¹ := rfl

/-- Spread by gauged source labels. -/
def source : Spread (fun a (_ : Choice s a) => (⟨a.base⟩ : Ribbon k H)) where
  map A B f := ⟨baseMap f, F.gauged A B f⟩
  id {a} A := Ribbon.eqn (baseMap_id a) fun x => by
    change F.gauged A A (𝟙 _) x = 1
    simp [gauged_eq, run_id]
  comp A B C f g := Ribbon.eqn (baseMap_comp f g).symm fun x => by
    change F.gauged B C g (locMap f x) * F.gauged A B f x = F.gauged A C (f ≫ g) x
    simp [gauged_eq, run_comp, mul_assoc]


theorem covariant (A : Choice s a) (B : Choice s b) (f : a ⟶ b) (x) :
    r.run (T.send A B f) x * F.here A x = F.here B (locMap f x) * φ (c.run f x) := by
  have base {a b} (A : Choice s a) (B : Choice s b) (p m h) (n : Y.Move)
      (e : A.plan.thenPlace n = m.thenPlace B.plan) :
      (target r T).map A B (gen p m h) = F.source.map A B (gen p m h) :=
    Ribbon.eqn rfl fun y => by
      change r.run (T.send A B (gen p m h)) y = F.gauged A B _ y
      erw [T.send_gen _ _ _ _ _ e, run_gen, gauged_eq, run_gen, locMap, base_gen]
      rw [← mul_inv_eq_iff_eq_mul, inv_inv]
      change r.val n (spaceMap A.pt' y) * F.val A.plan _ =
        F.val B.plan (spaceMap (pt b) (spaceMap p y)) * _
      rw [← A.eqn, spaceMap_comp, ContinuousMap.comp_apply, ← F.post, e, F.pre]
      simp only [← ContinuousMap.comp_apply, ← spaceMap_comp, h]
  suffices (target r T).map A B f = F.source.map A B f by
    have h : r.run (T.send A B f) x = F.gauged A B f x :=
      congrArg (fun w => w.value x) this
    erw [h, gauged_eq, inv_mul_cancel_right]
  apply Spread.compare _ _ (fun a => ⟨T.place a⟩)
  · intro a P h
    refine Placement.connected Choice.plan (fun q => ⟨choice _ _ q,rfl⟩) P ?_
    rintro I J ⟨n,e⟩
    apply h
    rw [← gen_id _ (by simp [X.act_refl])]
    exact base _ _ _ _ _ _ e
  · exact fun a b p m h B => ⟨choice _ _ (m.thenPlace B.plan), base _ B p m h (.refl _) rfl⟩

/-- Induced map of torsors. -/
def hom : (c.law.push φ).Hom (r.law.pull T.push) where
  val a := F.here (T.place a)
  natural {a b} f x := by
    simp only [TransLaw.push_trans, TransLaw.pull_trans, law_trans, map_inv]
    erw [mul_inv_eq_iff_eq_mul, mul_assoc, ← F.covariant T (T.place a) _ f]
    exact (inv_mul_cancel_left ..).symm

end Map
end Chord
end OAI.NumberTheory.Langlands.FundamentalCurve.Record
