module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Reprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Climbing: Syntax and tape compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}

variable {U : UFrame I} {F G : Face} {m n : S.Records}
variable {p : x.Buttons} {s : ℕ → ℕ}

theorem Primed.sound (h : Primed U p s F m) : ∀ᶠ i in U.f, (m i).Sound :=
  h.age.choose_spec.sound

theorem Primed.stocks (h : Primed U p s F m) : x.Stocks U p :=
  h.age.choose_spec.stocks

theorem Rise.follow (r : Rise U F m G n) (h : Primed U p s G n) :
    Follow (m.station U F) (n.station U G) id where
  tendsto := tendsto_id
  kits := (r.larger.and h.sound).mono fun _ v => Tray.kit_mono v.2.names v.1.sub
  face := r.face
  slots := r.slots
  batch := le_rfl
  pad := rfl

/-- Trays-locally identical gears. -/
def Collars (x : Years K S) (U : UFrame I) (m n : S.Records) :=
  ∀ᶠ i in U.f, ((x.machine m).R i).Covers ((x.machine n).R i) (m.kit i).tokens

theorem Rise.collars (r : Rise U F m G n) (h : Primed U p s F m)
    (k : Primed U p s G n) : Collars x U m n := by
  filter_upwards [r.larger,h.stocks,h.sound,k.sound] with i e s a b
  exact s.covers _ _ a b e

abbrev Homes (x : Years K S) (U : UFrame I) (m : S.Records) (a : Batch (x.machine m).N) :=
  ∀ᶠ i in U.f, (a i).Housed (m.kit i).tokens

variable {a b : Batch (x.machine m).N}

lemma homes_shoal {w} (h : Shoal (m.station U F) w a) : Homes x U m a := by
  obtain ⟨_,_,v⟩ := h.width
  filter_upwards [v,h.allowed.valid] with i v g j
  rw [← (v j).1]
  exact Housed.deg ((a.subset_use _ _).trans g)

lemma homes_swell {w y d c} (h : Swell (x.machine m) (m.station U F) w a y d c) :
    Homes x U m a := by
  filter_upwards [h.marked.term,h.marked.allowed.valid] with i v g j
  rw [← (v j).1]
  exact Housed.deg ((a.subset_use _ _).trans g)

def TapeClone (x : Years K S) (U : UFrame I) (m n : S.Records)
    {a b} (f : Tape (x.machine m) a b) (g : Tape (x.machine n) a b) :=
  ∀ᶠ i in U.f, (f.val i).Twin (g.val i)

namespace Collars
variable (c : Collars x U m n)
include c

theorem climbs (h : Homes x U m a) : climbs x m n U a := by
  filter_upwards [h,c] with i ha cov
  exact Viewer.same_obj (M := x.machine m) (R := (x.machine n).R) (x.viewer m) cov ha

theorem clone (ha : Homes x U m a) (hb : Homes x U m b)
    (f : Tape (x.machine m) a b) : ∃ g, TapeClone x U m n f g := by
  refine ⟨fun i => (f.val i).clone _, ?_⟩
  filter_upwards [c,ha,hb] with i e g k
  exact Mat.twin_clone _ e g k

omit c in
private lemma jump {A : Ac} {X X' Y Y' : A}
    {u : Mor X Y} {v : Mor X' Y'} (e : ArrowEq u v) :
    u ≫ₐ ULPlan.jump _ _ = ULPlan.jump _ _ ≫ₐ v := by
  cases e
  simp

variable [Serre.Available.{0}]

theorem square (ha : Homes x U m a) (hb : Homes x U m b)
    {f g} (t : TapeClone x U m n (a := a) (b := b) f g) :
    mealMap U (x.lamp m) f ≫ₐ (climb (c.climbs hb)).hom =
      (climb (c.climbs ha)).hom ≫ₐ mealMap U (x.lamp n) g := by
  apply ULPlan.rankedJump_square (c.climbs ha) (c.climbs hb)
  filter_upwards [c,ha,hb,t] with i e g k t
  apply jump
  exact (Machine.same_fire (M := x.machine m) (R := (x.machine n).R) e g k t).map _

end Collars

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
