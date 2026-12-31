module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Coax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark.Peg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Pivot

/-!
# Exchange sheets

The geometry construction below will use one noisy sheet.
In particular specializing its errors to zero gives a Coax.
Attenuating instead gives a sheet that specializes to that Coax,
yet allows solving at every permitted valued-field point.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {m : ℕ}


/-- Universally open. -/
def Fans {k : Type} [CommRing k] {U X : Space k} (g : U ⟶ X) : Prop :=
  ∀ ⦃V W : Space k⦄ ⦃f : V ⟶ X⦄ ⦃a : W ⟶ V⦄ ⦃b : W ⟶ U⦄,
    IsPullback a b f g → IsOpenMap (ptMap a)

/--
A sheet over a model and the error space. Two **full** raw datum maps.
-/
structure Airlock (r : S.Rattle) (A : Ordnance S) {m : ℕ}
    (M : Model (Layer.plain S m) A.T) where
  U : Space R.k
  over : U ⟶ M.space ×ₛ S.inputs
  x : U ⟶ S.atlas ⊤
  y : U ⟶ r.dst.atlas ⊤

namespace Airlock

variable {A : Ordnance S} {r : S.Rattle} {M : Model (Layer.plain S m) A.T}
  (c : r.Airlock A M) {o : r.Spark A}

def t : c.U ⟶ R.line := c.over ≫ prod.fst .. ≫ M.flexBase

def error : c.U ⟶ S.inputs := c.over ≫ prod.snd ..

structure Good (o : r.Spark A) : Prop where
  affine : IsAffine c.U
  charted : Charted c.U
  broad : Fans c.over
  cover {B} (z : (M.space ×ₛ S.inputs).obj B) (p : PrimeSpectrum B) :
    M.param.val z.1 ∈ p.asIdeal →
      Near p fun f => ∃ u, c.over.app u = (M.space ×ₛ S.inputs).map f z
  kindled {B} (u : c.U B) : o.Kindled (c.t.app u) (c.error.app u)
  pin {B} (u : c.U B) (z : r.Hot) :
    (z.burr (l := ⊤) (by simp) (core.proj R.p _ (o.peg z (c.t.app u)))
      ((S.page ⊤).app (c.x.app u))).IsPrincipal
  left {B} (u : c.U B) :
    (S.forget le_top).app (c.x.app u) = (M.map.app (c.over.app u).1).2
  joins {B} (u : c.U B) :
    r.Joins (A.T.nudge A.N 0 (c.t.app u) (c.error.app u)) (c.x.app u) (c.y.app u)

/-- Error zero. -/
def zero {T : Trait S} (M : Model (Layer.plain S m) T) : M.space ⟶ M.space ×ₛ S.inputs :=
  prod.lift (𝟙 _) {
    app := fun _ => 0
    naturality := by intro _ _ f _; funext i; exact (map_zero (core.map R.p f).hom).symm
  }

def coax : r.Coax M where
  U := pb (zero M) c.over
  src := pb.fst ..
  y := pb.snd .. ≫ c.y ≫ r.dst.forget le_top

lemma Good.coax_cover {c : r.Airlock A M} (h : c.Good o) :
    M.param.ZarNear c.coax.src := by
  intro B x p hp
  refine (h.cover ((zero M).app x) p hp).mono ?_
  rintro C f ⟨u,hu⟩
  exact ⟨⟨(_,u), ((zero M).naturality f x).trans hu.symm⟩,rfl⟩

def inlet : c.coax.U ⟶ c.U := pb.snd ..

variable {B : R.Alg}

lemma inlet_t (u : c.coax.U B) :
    c.t.app (c.inlet.app u) = c.coax.t.app u :=
  congrArg (fun v : M.space B × S.inputs B => M.flexBase.app v.1) u.2.symm

lemma inlet_error (u : c.coax.U B) :
    c.error.app (c.inlet.app u) = 0 := congrArg Prod.snd u.2.symm

variable {c}

lemma Good.inlet_x (h : c.Good o) (u : c.coax.U B) :
    (S.forget le_top).app (c.x.app (c.inlet.app u)) = c.coax.x.app u := by
  rw [h.left]
  exact congrArg (fun v => (M.map.app v.1).2) u.2.symm

lemma Good.inlet_joins (h : c.Good o) (u : c.coax.U B) :
    r.Joins (A.T.input.app (c.coax.t.app u))
      (c.x.app (c.inlet.app u)) (c.y.app (c.inlet.app u)) := by
  have g := h.joins (c.inlet.app u)
  erw [c.inlet_t,c.inlet_error,A.T.nudge_zero] at g
  exact g

lemma Good.coax_joins (h : c.Good o) (u : c.coax.U B) :
    r.Joins (A.T.input.app (c.coax.t.app u)) (c.coax.x.app u) (c.coax.y.app u) := by
  rw [← h.inlet_x]
  exact (h.inlet_joins u).forget le_top

variable (c)

def idle {T : Trait S} (M : Model (Layer.plain S m) T) :
    M.space ×ₛ S.inputs ⟶ M.space ×ₛ S.inputs where
  app z := (z.1, attenuate (R.margin 0 (M.flexBase.app z.1)) z.2)
  naturality f z := Prod.ext rfl (by
    change attenuate (R.margin 0 (M.flexBase.app (M.space.map f z.1))) _ =
      S.inputs.map f (attenuate _ _)
    erw [M.flexBase.naturality, map_attenuate, R.map_margin]
    rfl)

/-- Attenuated sheet over model plus error input. -/
def bed : Space R.k := pb (idle M) c.over

def site : c.bed ⟶ M.space ×ₛ S.inputs := pb.fst ..

def visitor : c.bed ⟶ c.U := pb.snd ..

lemma wake (a : c.bed B)
    (hz : M.flexBase.app (c.site.app a).1 = (0 : R.Coord B)) :
    ∃ u, c.coax.src.app u = (c.site.app a).1 ∧ c.inlet.app u = c.visitor.app a := by
  refine ⟨⟨((c.site.app a).1,c.visitor.app a), Eq.trans ?_ a.2⟩,rfl,rfl⟩
  change (_, (0 : S.inputs B)) =
    ((c.site.app a).1,attenuate (R.margin 0 (M.flexBase.app (c.site.app a).1)) (c.site.app a).2)
  rw [hz,R.margin_zero,zero_attenuate]
  rfl

variable {c}

/-- Solve Joins at adjusted parameters on the attenuated sheet. -/
lemma Good.visit [IsLocalRing B] (h : c.Good o) (z : M.space B)
    (hz : ¬ IsUnit (M.param.val z)) (e : S.inputs B) :
    ∃ a, c.site.app a = (z,e) ∧
      (S.forget le_top).app (c.x.app (c.visitor.app a)) = (M.map.app z).2 ∧
      r.Joins (A.T.adjust A.N (M.flexBase.app z) e)
        (c.x.app (c.visitor.app a)) (c.y.app (c.visitor.app a)) := by
  obtain ⟨u,hu⟩ := (h.cover ((idle M).app (z,e)) (IsLocalRing.closedPoint B) hz).localRing
  rw [Space.map_id] at hu
  refine ⟨⟨((z,e),u),hu.symm⟩,rfl,?_,?_⟩
  · change (S.forget _).app (c.x.app u) = _
    rw [h.left,hu]; rfl
  · have j := h.joins u
    change r.Joins (A.T.nudge A.N 0 (M.flexBase.app (c.over.app u).1)
      (c.over.app u).2) _ _ at j
    rw [hu] at j
    erw [← A.T.nudge_margin _ 0]
    exact j

end Airlock
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
