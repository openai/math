module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Suit
public import OAI.NumberTheory.Langlands.WireSys.Fuze.LiftFan
public import OAI.NumberTheory.Langlands.WireSys.FanMore

/-!
# Active legs of horizontal transport

Source always rank-only. A look is a potential target (e.g. one width).
Legs are canonical, parametrized by passive specializations.

Here we lift them through the common battery and show triangle laws
at the level of the corresponding active passive-with-battery fan.
This is one step below triangle laws for following active tracks;
these will use the fact that the source is wholly covered by its
active wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

open WireSys Emission Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y Z : WireSys B.N} [Reamp.{0}]

/-- A chosen view, with an amplification setup. -/
structure Look (M : PackOn book B.N.op) (Y : WireSys B.N) where
  y : Tailor Y
  v : y.a.View
  shine : Shine M (y.special v)

/-- Fixed global knobs for the horizontal layers. -/
structure Hallway (M : PackOn book B.N.op) (g : Foundry B S) where
  seed : Ω.Region
  test : Ω.Region
  shop : g.Shop

namespace Hallway

variable (h : Hallway M g) (z : Look M Y)

abbrev actor := z.y.actor h.shop

abbrev year : Year B.N.op (B.script S Y) := (h.actor z).year z.v

abbrev buttons : (h.year z).Buttons := (h.actor z).buttons z.v

abbrev years {J : Type} (w : J → Look M Y) :
    Years B.N.op ((B.script S Y).theme J) :=
  fun j => h.year (w j)

abbrev pass {J : Type} (w : J → Look M Y) : (h.years w).Buttons :=
  fun j => h.buttons (w j)

/-- The look of a horizontal layer. -/
@[instance_reducible] def look (d : RankDress X.op M) : Look M X where
  y := d.tailor h.seed h.test
  v := ()
  shine := d.shine

/-- Looking good in this hallway. -/
structure Keyed : Prop where
  key : z.y.Key h.shop
  seed : z.shine.ρ.region h.seed ≤ z.y.seed

end Hallway

namespace Look

variable (z : Look M Y)

abbrev sys : WireSys B.N.op := (z.y.port z.v).sys
abbrev special : Y.op.Spec z.sys := z.y.special z.v

/-- Specialization between active wire systems. -/
abbrev leg (d : RankDress X.op M) (p : X.Spec Y) :
    d.port.sys.Spec z.sys :=
  d.direct_full.liftSpec z.shine.amp (z.shine.step.comp p.op)

end Look

abbrev Route (I J : Type) (X Y : WireSys B.N) :=
  Fuze (fun _ : I => X) (fun _ : J => Y)

namespace Route

variable {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
  {b : U.Branch V} {c : V.Branch W}
variable {f : Route I J X Y} {q : Route J K Y Z} {r : Route I K X Z}
  (h : Hallway M g)

/-- Active route over a passive route. -/
abbrev legs (p : Route I J X Y) (d : RankDress X.op M) (w : J → Look M Y) :
    Fuze (fun _ : I => d.port.sys) (fun j => (w j).sys) :=
  fun i j => (w j).leg d (p i j)

theorem triangle (d : RankDress X.op M) (e : RankDress Y.op M) (w : K → Look M Z)
    (H : Fuze.Triangle b c f q r) :
    Fuze.Triangle b c (f.legs d (fun _ => h.look e)) (q.legs e w) (r.legs d w) :=
  (H.op.post fun k => (w k).shine.step).amp
    (fun _ => d.direct_full) (fun _ => e.direct_full) (fun k => (w k).shine.amp)

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'} {b' : U'.Branch V'}
  {u : I' → I} {v : J' → J} {f' : Route I' J' X Y}

theorem twin (d : RankDress X.op M) (w : J → Look M Y)
    (H : Fuze.Twin b b' u v f f') :
    Fuze.Twin b b' u v (f.legs d w) (f'.legs d (w ∘ v)) :=
  (H.op.post fun j => (w j).shine.step).amp
    (fun _ => d.direct_full) (fun j => (w j).shine.amp)

theorem leg_self (d : RankDress X.op M) {p : X.Spec X}
    (hp : ∀ A (x : X.pred A), p.sp x = x) (A) (a : d.port.sys.pred A) :
    ((h.look d).leg d p).sp a = a :=
  Fuze.amp_id d.direct_full (e := p.op) (by
    intro E e
    obtain ⟨x, rfl⟩ := (X.toOp E).surjective e
    exact (p.op_sp x).trans (congrArg (X.toOp E) (hp _ x))) _ _

/--
Licensing: from `Clear`, both passive clarity and (via common
battery) active clarity. Keys are separate.
-/
def Clear (p : Route I J X Y) (b : U.Branch V) (w : J → Look M Y) : Prop :=
  (p.op.post fun j => (w j).special).Real b

omit [Reamp] in
theorem Clear.passive {w : J → Look M Y} (H : f.Clear b w) : f.Real b :=
  Fuze.Real.op_iff.mp (Fuze.Real.of_post H)

theorem look_clear (d : RankDress Y.op M) (hf : f.Real b) :
    f.Clear b (fun _ => h.look d) :=
  (Fuze.Real.op_iff.mpr hf).post (fun _ => d.direct.base)

omit [Reamp]

theorem triangle_clear {w : K → Look M Z}
    (H : Fuze.Triangle b c f q r) (hf : f.Real b) (hq : q.Clear c w) :
    r.Clear (b.trans c) w :=
  (H.op.post fun k => (w k).special).real (Fuze.Real.op_iff.mpr hf) hq

theorem twin_clear {w : J → Look M Y} (H : Fuze.Twin b b' u v f f') :
    f'.Clear b' (w ∘ v) ↔ ∀ᶠ i in U'.f,
      Crystal (b.over (u i)) (fun j => (w j).special.comp (f (u i) j).op) :=
  (H.op.post fun j => (w j).special).real_iff

/-- Add actual widths after a passive angle. -/
theorem widen (hf : f.Real b) (w : K → Look M Y)
    (H : ∀ᶠ j in V.f, Crystal (c.over j) (fun k => (w k).special)) :
    Clear (fun i k => f i (c.base k)) (b.trans c) w :=
  (Fuze.Triangle.of_exact (.of_forall fun _ _ _ => rfl)).real
    (Fuze.Real.op_iff.mpr hf)
    (show Fuze.Real (fun _ k => (w k).special) c from H)

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Couture
