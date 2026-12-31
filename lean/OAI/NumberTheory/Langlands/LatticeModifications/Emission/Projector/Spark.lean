module

public import OAI.NumberTheory.Langlands.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Place.Lit
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool

/-! # Paired strips -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
open Filter PIT
open scoped Ac

section
variable {C D : Ac.{0}} [Abel D] [Measured D]

def twin (F : AF C D) : AF.Pairs F F where
  rel := Eq
  map _ := rfl
  seq := congrArg₂ _
  add := congrArg₂ _
  rank := congrArg _

def castPairs {F G : AF C D} (e : F = G) (p : AF.Pairs F F) : AF.Pairs G G :=
  e ▸ p

end

variable [Serre.Available.{0}]

private theorem cast_dawn {I : Type} {U : UFrame I} {B : I → Heart}
    {C : Ac.{0}} {E E' : AF C (Heart.step U B).C}
    (e : E = E') (p : AF.Pairs E E)
    {X Y X' Y' : C} {S T : ∀ i, (B i).C}
    (x : Heart.Clasp E X S) (y : Heart.Clasp E Y T)
    (a : X = X') (b : Y = Y') {f g}
    (h : p.rel (x.dawn y f) (x.dawn y g)) :
    (castPairs e p).rel ((x.changeLeft e a).dawn (y.changeLeft e b) f)
      ((x.changeLeft e a).dawn (y.changeLeft e b) g) := by
  subst E' X' Y'
  exact h

variable {K : Ac.{0}} [Tensor K] {I J : Type}
    {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}

abbrev Twins (P : Projector x y b) :=
  ∀ i h, AF.Pairs (P.scope.foot i h).lens.E (P.scope.foot i h).lens.E

variable {P : Projector x y b} (k : P.Twins) (h : P.Plugged)

open Classical in
def Twins.batch : h.flash.Batch := fun i =>
  if hi : P.scope.good i then castPairs (h.flash_eq i hi).symm (k i hi) else twin _

namespace Strip
variable {u : P.Band}
    {p q r : Batch x.M.N} {p' q' r' : Batch y.M.N}
    (s : Strip u p p') (t : Strip u q q') (w : Strip u r r')

def Lit (f g : MX y.M p' q') : Prop :=
  ∀ᶠ i in x.U.f, ∀ hi : u.atRow i, ∃ a c,
    (u.foot i hi).grade.MatGleam (k i _) (s.pkt i hi) (t.pkt i hi) a c ∧
    (∀ᶠ j in (b.over i).f, a j ≍ f.val j (y.v.mask j)) ∧
    ∀ᶠ j in (b.over i).f, c j ≍ g.val j (y.v.mask j)

variable {k s t} {f g : MX y.M p' q'}

theorem Lit.place (l : Lit k s t f g) :
    Flash.Place.Lit (k.batch h) (s.place h) (t.place h) (y.v.map f) (y.v.map g) := by
  filter_upwards [l,u.large] with i li hi
  obtain ⟨a,c,d,ha,hc⟩ := li hi
  unfold Flash.Place.Midd
  rw [s.place_row h i hi, t.place_row h i hi, Twins.batch, dite_eq_left (u.good i hi)]
  have z : (k i _).rel
      ((s.clasp i hi).dawn (t.clasp i hi) fun j => y.v.mapRow j (a j))
      ((s.clasp i hi).dawn (t.clasp i hi) fun j => y.v.mapRow j (c j)) := d.fire
  refine ⟨_,_,cast_dawn _ _ _ _
    (congrArg (x.v.objRow i) (s.left i hi)) (congrArg (x.v.objRow i) (t.left i hi)) z,?_,?_⟩
  · filter_upwards [s.right i hi,t.right i hi,ha] with j hs ht m
    exact y.v.map_heq j f hs ht m
  · filter_upwards [s.right i hi,t.right i hi,hc] with j hs ht m
    exact y.v.map_heq j g hs ht m
-- same HEq lemma as for Trades

section heq
variable {B : Bench} {R : Graded B.N Grade}
variable {p₁ p₂ q₁ q₂ r₁ r₂ : Pkt B.N Grade}
variable {a : Mat R B.A p₁ q₁} {c : Mat R B.A p₂ q₂}

omit [Serre.Available] in
private theorem khwl (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂) (h : a ≍ c) :
    a.wl r₁ ≍ c.wl r₂ := by subst hp hq hr h; rfl

omit [Serre.Available] in
private theorem khwr (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂) (h : a ≍ c) :
    a.wr r₁ ≍ c.wr r₂ := by subst hp hq hr h; rfl

end heq

theorem Lit.wl (l : Lit k s t f g) :
    Lit k (w.mul s) (w.mul t) (f.wl r') (g.wl r') := by
  filter_upwards [l] with i li
  intro hi
  obtain ⟨a,c,d,ha,hc⟩ := li hi
  refine ⟨_,_,d.wl (w.pkt i hi),?_,?_⟩
  · filter_upwards [s.right i hi,t.right i hi,w.right i hi,ha] with j hs ht hw m
    exact khwl hs ht hw m
  · filter_upwards [s.right i hi,t.right i hi,w.right i hi,hc] with j hs ht hw m
    exact khwl hs ht hw m

theorem Lit.wr (l : Lit k s t f g) :
    Lit k (s.mul w) (t.mul w) (f.wr r') (g.wr r') := by
  filter_upwards [l] with i li
  intro hi
  obtain ⟨a,c,d,ha,hc⟩ := li hi
  refine ⟨_,_,d.wr (w.pkt i hi),?_,?_⟩
  · filter_upwards [s.right i hi,t.right i hi,w.right i hi,ha] with j hs ht hw m
    exact khwr hs ht hw m
  · filter_upwards [s.right i hi,t.right i hi,w.right i hi,hc] with j hs ht hw m
    exact khwr hs ht hw m

end Strip

variable (c d : Grain (fun _ : I => K))
    (f g : y.Arrow (rep b.base c) (rep b.base d))

abbrev shot (b : x.U.Branch y.U)
    (f : y.Arrow (rep b.base c) (rep b.base d)) :=
  b.slice (fun i j => (y.rod j).entry (c.atom i) (d.atom i)) f.shoot

def Shines : Prop :=
  ∀ᶠ i in x.U.f, ∀ h : P.scope.good i,
    (P.scope.foot i h).grade.EntGleam (k i h)
      ((P.scope.foot i h).atom (c.atom i)) ((P.scope.foot i h).atom (d.atom i))
      (shot c d b f i) (shot c d b g i)

set_option backward.isDefEq.respectTransparency.types false in
theorem shines_lit (u : P.Band) (l : Shines k c d f g) :
    Strip.Lit k (u.seed c) (u.seed d) f.shoot.mx g.shoot.mx := by
  filter_upwards [l] with i li
  intro h
  refine ⟨(fun j _ _ => shot c d b f i j), (fun j _ _ => shot c d b g i j),
    fun _ _ => li (u.good i h), ?_, ?_⟩
  all_goals
    filter_upwards [b.back i] with j he
    subst i
    simp only [shot,UFrame.Branch.slice_base]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
