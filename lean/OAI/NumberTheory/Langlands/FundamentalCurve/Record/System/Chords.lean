module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Pseudo

/-!
# Chords for record systems

Placement labels over all maps give coherent family of framed torsors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.System

open CategoryTheory Sites Chart

universe v u

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {C : Type u} [Category.{v} C]
  (S : System κ (Aff k) C) {i j l : C}

/-- Treat a move as a placement. -/
def identityPlan (m : (S.chart i).Move) : (S.map (𝟙 i)).Plan :=
  m.adjust (congrArg Chart.Map.token (S.map_id _).symm)

theorem run_identityPlan (m : (S.chart i).Move) :
    (S.map (𝟙 i)).run (S.identityPlan m) = (S.chart i).act m := by
  suffices ∀ M, ∀ e : M = (S.chart i).refl,
      M.run (m.adjust (congrArg Chart.Map.token e.symm)) = (S.chart i).act m
    from this _ (S.map_id i)
  rintro _ rfl
  rfl

/-- Placement composition. -/
def composePlan {f : i ⟶ j} {g : j ⟶ l} {h} (e : f ≫ g = h)
    (p : (S.map f).Plan) (q : (S.map g).Plan) : (S.map h).Plan :=
  (p.thenPlace q).adjust (S.comp_of_eq e).token

/-- Functor of groups. -/
structure Groups (N : C → Type) [∀ i, Group (N i)] [∀ i, TopologicalSpace (N i)] where
  send {i j : C} : (i ⟶ j) → N i →ₜ* N j
  id (i : C) (x) : send (𝟙 i) x = x
  comp {i j l : C} (f : i ⟶ j) (g : j ⟶ l) (x) : send (f ≫ g) x = send g (send f x)

variable {N : C → Type} [∀ i, Group (N i)] [∀ i, TopologicalSpace (N i)]

/-- Placement cocycle labels. -/
structure Chords (M : Groups N) where
  val {i j : C} (f : i ⟶ j) : (S.map f).Plan → C((S.chart i).obj.space, N j)
  compose {i j l : C} (f : i ⟶ j) (g : j ⟶ l) (p q x) :
    val (f ≫ g) (S.composePlan rfl p q) x =
      val g q (spaceMap ((S.map f).run p) x) * M.send g (val f p x)

namespace Chords

variable {S} {M : Groups N} (c : S.Chords M)

theorem cycle {f : i ⟶ j} {g : j ⟶ l} {h} (e : f ≫ g = h) (p q x) :
    c.val h (S.composePlan e p q) x =
      c.val g q (spaceMap ((S.map f).run p) x) * M.send g (c.val f p x) := by
  subst e
  exact c.compose ..

theorem val_pre (f : i ⟶ j) (m : (S.chart i).Move) (p : (S.map f).Plan) (x) :
    c.val f (m.thenPlace p) x =
      c.val f p (spaceMap ((S.chart i).act m) x) *
      M.send f (c.val (𝟙 i) (S.identityPlan m) x) := by
  have := c.cycle (Category.id_comp f) (S.identityPlan m) p x
  rw [run_identityPlan] at this
  exact this

theorem identity (i : C) (x) :
    c.val (𝟙 i) (S.identityPlan (Placement.refl _)) x = 1 := by
  let p := S.identityPlan (i := i) (Placement.refl _)
  have := c.val_pre (𝟙 i) (Placement.refl _) p x
  rw [M.id, Chart.act_refl, spaceMap_id, ContinuousMap.id_apply] at this
  exact mul_left_cancel (a := c.val (𝟙 i) p x) (this.symm.trans (mul_one _).symm)

/-- Move chord. -/
def chord (i : C) : Chord (S.chart i) (N i) where
  val m := c.val (𝟙 i) (S.identityPlan m)
  unit := c.identity i
  mult m n x := by
    have := c.val_pre (𝟙 i) m (S.identityPlan n) x
    rw [M.id] at this
    exact this

/-- Placement chord map. -/
def map (f : i ⟶ j) : (c.chord i).Map (c.chord j) (S.map f) (M.send f) where
  val := c.val f
  pre := c.val_pre f
  post p n x := by
    have := c.cycle (Category.comp_id f) p (S.identityPlan n) x
    rw [M.id] at this
    exact this

theorem here_unit (a : (S.chart i).model.Test) (x) :
    (c.map (𝟙 i)).here (.unit (S.map_id i) a) x = 1 :=
  c.identity i (spaceMap (pt a) x)

theorem here_mult {f : i ⟶ j} {g : j ⟶ l} {h} (e : f ≫ g = h)
    {a : (S.chart i).model.Test} (A : Choice (S.map f) a)
    (B : Choice (S.map g) A.out) (x) :
    (c.map h).here (.composite (S.comp_of_eq e) A B) x =
      (c.map g).here B x * M.send g ((c.map f).here A x) := by
  have := c.cycle e A.plan B.plan (spaceMap (pt a) x)
  rw [← ContinuousMap.comp_apply (spaceMap _), ← spaceMap_comp, A.eqn] at this
  exact this

variable [∀ i, IsTopologicalGroup (N i)] (T : Transport k κ)

/-- Gauge. -/
def gauge (f : i ⟶ j) :
    ((c.chord i).law.push (M.send f)).Hom
    ((c.chord j).law.pull ((S.pseudo T).map f)) :=
  (c.map f).hom _

theorem resolve (f : i ⟶ j) {a : (S.chart i).model.Test}
    (A : Choice (S.map f) a) (x) :
    (c.gauge T f).val a x =
      (c.chord j).law.trans ((T.one _).cmp ((T.one _).place a) A) x *
        (c.map f).here A x := by
  have := (c.map f).covariant (T.one _) ((T.one _).place a) A (𝟙 _) x
  rw [Chord.run_id, locMap_id, ContinuousMap.id_apply, map_one, mul_one] at this
  erw [Chord.law_trans, eq_inv_mul_iff_mul_eq]
  exact this

theorem gauge_unit (a : (S.chart i).model.Test) (x) :
    (c.gauge T (𝟙 i)).val a x =
      (c.chord i).law.trans ((S.pseudo T).unit a) x := by
  have := c.resolve T (𝟙 i) (.unit (S.map_id i) a) x
  rw [here_unit, mul_one] at this
  exact this

theorem gauge_mult (f : i ⟶ j) (g : j ⟶ l) (h) (e : f ≫ g = h)
    (a : (S.chart i).model.Test) (x) :
    (c.gauge T h).val a x =
      (c.chord l).law.trans ((S.pseudo T).mult f g e a) x *
        ((c.gauge T g).val (((S.pseudo T).map f).obj a) x *
          M.send g ((c.gauge T f).val a x)) := by
  have := c.resolve T h (.composite (S.comp_of_eq e)
    ((T.one _).place a) ((T.one _).place _)) x
  rw [c.here_mult e] at this
  exact this

end Chords
end OAI.NumberTheory.Langlands.FundamentalCurve.Record.System
