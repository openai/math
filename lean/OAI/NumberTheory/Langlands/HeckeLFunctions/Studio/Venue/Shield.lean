module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Separates
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk.WarmApart
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue.Valid.VenueProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Dispatch

/-!
# Arrow level criterion for separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue

open FundamentalCurve Shadow Scope
open scoped Ac ENNReal

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {k : Type} [Field k]
  {U : Studio T k} {n : ℕ}

variable (V : U.Venue S n)

def Light {X Y} (f : S.A X Y) : Prop :=
  ∃ g, U.Back g ∧ V.P.Tracks f g

abbrev obj (w : V.D.pool.Word) := w.objAt (C := S.cat) Subtype.val

def Lit (w : V.D.pool.Word) (x : V.D.m.Rˣ) : Prop :=
  ∃ e : IsoA (V.obj w) (V.obj w),
    V.Light e.hom ∧ V.Light e.inv ∧ V.D.put w e.hom = x

def Shield : Prop :=
  ∀ i {w w' : V.D.pool.Word} {x y}, Disjoint w.rows w'.rows →
    V.Lit w x → V.Lit w' y → (V.D.F (V.r.beam i)).Apart (V.D.s (V.r.beam i)) x y

namespace Valid
variable {V} (u : U.Valid) (v : V.Valid) {a : v.hall.Action} (l : a.Law)
include u l

private lemma read {w : U.pool.Word} {x} (hx : a.axes.Reads w.rows x) :
    ∃ f : S.A (U.obj w) (U.obj w),
      V.Light f ∧ V.D.put (V.plan.relabel w) f = x := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨g,f,hg,hf,_,e⟩ := (v.hall_valid u).read_word u l.toSync (w := w) y hy
  exact ⟨f, ⟨g,hg,hf⟩, e⟩

private lemma lit {w : U.pool.Word} {x : V.D.m.Rˣ}
    (hx : a.axes.Reads w.rows x) (hx' : a.axes.Reads w.rows (x⁻¹ : V.D.m.Rˣ)) :
    V.Lit (V.plan.relabel w) x := by
  obtain ⟨f,hf,ef⟩ := v.read u l (w := w) hx
  obtain ⟨g,hg,eg⟩ := v.read u l (w := w) hx'
  refine ⟨⟨f,g,?_,?_⟩, hf, hg, ef⟩
  all_goals
    apply v.family.all.good.inj (V.plan.relabel w)
    erw [v.family.all.good.seq]
    refine Eq.trans ?_ (v.family.all.good.aid _).symm
  · exact (congrArg₂ (· * ·) eg ef).trans x.inv_val
  · exact (congrArg₂ (· * ·) ef eg).trans x.val_inv

omit u in
private lemma rat {I x} (hx : a.axes.Reads I x) : a.axes.s.rat x := by
  obtain ⟨f,_,rfl⟩ := hx; exact l.law.rat f

theorem separates (hs : V.Shield) : a.axes.Separates := by
  intro I J x y h hx hx' hy hy'
  refine v.family.apart (v.rat l hx) (v.rat l hy) fun i => ?_
  obtain ⟨w,rfl⟩ := U.pool.exists_word I
  obtain ⟨w',rfl⟩ := U.pool.exists_word J
  exact hs i (w := V.plan.relabel w) (w' := V.plan.relabel w') h
    (v.lit u l hx hx') (v.lit u l hy hy')

end Valid

end OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue
