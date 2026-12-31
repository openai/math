module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dresser
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar

/-!
# A criterion for the two-stage crest comparison: drifting vectors

To lift a dresser, it need not be possible to make a natural choice
of the resulting Spar point, nor to operate over nonlocal rings.
It suffices that

* at the specific activation parameter, and after local specialization of
  the coefficient ring, one can lift at the active q, with the expected
  effect on raw base, and with vector transformed by a *fixed algebraic
  rule* taking dresser and source point plus auxiliary vector over the base. The rule is required to be
  natural (on arbitrary points even outside activation).
* the same vector transformation rule holds pointwise on the meromorphic
  branches of the Crest.

We also take as input the collar-compatible choice of friend (Mate).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}

open Space

/-- A point-defining vector transformation, as a function of dresser, source and additional vector. -/
abbrev Drift (Y : Deck O σ) :=
  S.dresser O.level ×ₛ Y.space ×ₛ R.meadow σ ⟶ R.meadow σ

variable {A : R.Alg}

def Bases (_Y : Deck O σ) :=
  R.line ×ₛ S.atlas O.level ×ₛ R.meadow σ

def rawBase (Y : Deck O σ) : Y.space ⟶ S.atlas O.level :=
  Y.map ≫ O.base

def bases (Y : Deck O σ) : Y.space ⟶ Y.Bases :=
  prod.lift Y.t (prod.lift Y.rawBase Y.vec)

namespace Drift

def bases (d : Y.Drift) :
    S.dresser O.level ×ₛ Y.space ×ₛ R.meadow σ ⟶ Y.Bases where
  app z := (Y.t.app z.2.1, z.1.fits.act (Y.rawBase.app z.2.1), d.app z)
  naturality φ z := Prod.ext (Y.t.naturality ..) (Prod.ext (by
    change (z.1.fits.map φ).act (Y.rawBase.app (Y.space.map φ z.2.1)) =
      (S.atlas _).map φ (z.1.fits.act _)
    rw [Y.rawBase.naturality, Actor.Fits.map_act]) (d.naturality ..))

/-- Ability to lift the active dressers in local coefficient extensions. -/
def Loft (ct : Y.Activation r C) (d : Y.Drift) (P : Y.Spar) : Prop :=
  ∀ (A : R.Alg) [PerfectRing A R.p] [IsLocalRing A]
    (φ : F.ring ⟶ A), IsLocalHom φ.hom →
    ∀ x : Y.space A, core.proj R.p _ (Y.t.app x) = φ ct.t →
      ∀ a : S.dresser O.level A, a.src = S.inputs.map φ ct.q →
        ∀ w, ∃ p : P.space A, P.src.app p = x ∧ P.actor p = a.actor ∧
          Y.rawBase.app (P.tgt.app p) = a.fits.act (Y.rawBase.app x) ∧
          Y.vec.app (P.tgt.app p) = d.app (a,x,w)

lemma Loft.bases {d : Y.Drift} {P : Y.Spar} (h : Loft ct d P)
    [PerfectRing A R.p] [IsLocalRing A] (φ : F.ring ⟶ A) (hl : IsLocalHom φ.hom)
    (x : Y.space A) (hx : core.proj R.p _ (Y.t.app x) = φ ct.t)
    (a : S.dresser O.level A) (ha : a.src = S.inputs.map φ ct.q) (w : R.meadow σ A) :
    ∃ y, P.Connects x y a.actor ∧ Y.bases.app y = d.bases.app (a,x,w) := by
  obtain ⟨p,rfl,k,raw,vec⟩ := h _ φ hl x hx a ha w
  exact ⟨_, ⟨p, rfl, rfl, k⟩, Prod.ext (congrArg (·.app p) P.time) (Prod.ext raw vec)⟩

end Drift

variable {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}

namespace Chart.Arc

/-- A dresser that can be used to compare with this spot. -/
structure Dressed (x : j.Arc ct U δ) (z : x.Spot) (f : C.Framed)
    (a : S.dresser O.level F.osc.bar) : Prop where
  src : a.src = S.inputs.map F.admitBar ct.q
  transfer : ∃ m, (x.path.evalTune z).Transfer (Scene.Tune.ofFramed f).mer m ∧
    a.actor = changeWB O.level m

variable {x : j.Arc ct U δ} {z : x.Spot} {f : C.Framed} {a : S.dresser O.level F.osc.bar}

lemma Dressed.raw (h : x.Dressed z f a) (t : W.Stone) (v : F.Vec σ) :
    (S.atlas O.level).map F.admitBar (Y.rawBase.app (ct.pt t f v)) =
      a.fits.act (Y.rawBase.app (x.spot z)) := by
  rcases a with ⟨q,a,hqa⟩
  obtain ⟨rfl,m,hm,rfl⟩ := h
  obtain ⟨_,he⟩ := hm.raw_act ct.scene O.level
  change (S.atlas _).map _ (O.base.app (Y.map.app _)) =
    hqa.act (O.base.app (Y.map.app _))
  rw [(ct.arrived _ _ _).layer.data, raw_at_spot, he, f.raw_mer_bar, (S.forget _).naturality]

variable (x) in
lemma t_bar :
    core.proj R.p _ (Y.t.app (x.spot z)) = F.admitBar ct.t := by
  rw [spot, Y.t.naturality]
  change (core.map _ _ ≫ core.proj R.p _) (Y.t.app x.point) = _
  rw [core.map_proj]
  change (F.eval z).bar ((core.proj R.p _) (Y.t.app _)) = _
  rw [point, x.param]
  exact (F.eval z).app.commutes _

end Chart.Arc

namespace Chart.Arc
variable (x : j.Arc ct U δ) (z : x.Spot) (f : C.Framed) (v : F.Vec σ)

/-- Pointwise drift compatibility. -/
def Wind (d : Y.Drift) : Prop :=
  ∀ a, x.Dressed z f a → ∃ w : R.meadow σ F.ring, ∀ i,
    core.proj R.p _ (d.app (a, x.spot z, (R.meadow σ).map F.admitBar w) i) =
      F.admitBar (v i)

lemma Wind.bases {d : Y.Drift} (hw : x.Wind z f v d) (t : W.Stone)
    (a) (ha : x.Dressed z f a) :
    ∃ w : R.meadow σ F.ring, Y.Bases.map F.admitBar (Y.bases.app (ct.pt t f v)) =
      d.bases.app (a,x.spot z,(R.meadow σ).map F.admitBar w) := by
  obtain ⟨w,k⟩ := hw _ ha
  refine ⟨w, ?_⟩
  have p := (ConcreteCategory.bijective_of_isIso (core.proj R.p F.osc.bar)).1
  refine Prod.ext ?_ (Prod.ext (ha.raw t v) (funext fun i => ?_))
  · apply p
    change (core.map _ F.admitBar ≫ core.proj _ _) (Y.t.app (ct.pt t f v)) =
      core.proj _ _ (Y.t.app (x.spot z))
    rw [core.map_proj, t_bar]
    exact congrArg F.admitBar (ct.param t f v)
  · apply p
    change (core.map _ F.admitBar ≫ core.proj _ _) (Y.vec.app (ct.pt t f v) i) =
      core.proj _ _ (d.app (a,x.spot z,(R.meadow σ).map F.admitBar w) i)
    rw [core.map_proj, k i]
    exact congrArg F.admitBar ((ct.arrived t f v).vec i)

end Chart.Arc

lemma Valid.bases_inj_generic (hv : Y.Valid) {x y : Y.space A}
    (ht : ∀ p, point (Y.t.app x) p ∈ R.generic)
    (e : Y.bases.app x = Y.bases.app y) : x = y := by
  have h : O.forget.app (Y.map.app x) = O.forget.app (Y.map.app y) :=
    congrArg (fun p : Y.Bases A => (p.1,p.2.1)) e
  apply hv.iso.unique_app
  · intro p
    rw [Set.mem_preimage, Layer.generic, Set.mem_preimage]
    rw [ptMap_point, ptMap_point]
    exact ht p
  refine Prod.ext (hv.layer.iso.unique_app ?_ h) (congrArg (·.2.2) e)
  intro p
  rw [Set.mem_preimage]
  rw [ptMap_point]
  exact ht p

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
