module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Flow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Label

/-!
# Labelling the flow quotient
-/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

/-- Discrete group underlying a group. -/
def Disc (G : Type) := G

namespace Disc
variable {G : Type} [Group G]

instance : Group (Disc G) := inferInstanceAs (Group G)
instance : TopologicalSpace (Disc G) := ⊥
instance : DiscreteTopology (Disc G) := ⟨rfl⟩

def of : G ≃* Disc G := MulEquiv.refl G
end Disc
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k]
variable {C : Type} [SmallCategory C] (P : Pseudo k C) {i j l : C}

namespace Label

variable {P} {G : C → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  (L : P.Label G)
variable {H : Type} [Group H] (t : Flow C H)

/-- Time acts trivially on groups. -/
def Stable : Prop := ∀ (i : C) (x : H) (g), L.forward (t.time i x) g = g

namespace Extend

variable [∀ i, IsTopologicalGroup (G i)]
variable {X Y Z : (P.orbit t i).Test}
open Orbit
variable (s : L.Stable t)

/-- Transport on the orbit node. -/
def val (a : X ⟶ Y) : C(X.base.space, G i × Disc H) :=
  (L.lab ((Orbit.total P t i).map a)).prodMk (.const _ (Disc.of (tag P t a)⁻¹))

@[simp]
theorem val_fst (a : X ⟶ Y) (x) :
    (val L t a x).1 = L.lab ((Orbit.total P t i).map a) x := rfl

@[simp]
theorem val_snd (a : X ⟶ Y) (x) :
    (val L t a x).2 = Disc.of (tag P t a)⁻¹ := rfl

omit [∀ i, IsTopologicalGroup (G i)] in
theorem forward_total (s : L.Stable t) (a : X ⟶ Y) (x) :
    L.forward ((Orbit.total P t i).map a).idx x = x := by
  change L.forward (_ : i ⟶ i) x = x
  rw [idx]; exact s _ _ _

def transport (s : L.Stable t) (i) : TransLaw (P.orbit t i) (G i × Disc H) where
  trans := val L t
  trans_id X x := by
    apply Prod.ext
    · simp
      rfl
    · simp [tag]
  trans_comp a b x := by
    apply Prod.ext
    · rw [Prod.fst_mul, val_fst, DisplayMap.map_comp, lab_comp, locMap_map,
          val_fst, val_fst]
      congr 1
      exact forward_total L t s _ _
    · simp

def fwd (f : i ⟶ j) : (G i × Disc H) →ₜ* (G j × Disc H) where
  toFun p := (L.forward f p.1, p.2)
  map_mul' _ _ := Prod.ext (map_mul _ _ _) rfl
  map_one' := Prod.ext (map_one _) rfl
  continuous_toFun := ((L.forward f).continuous.comp continuous_fst).prodMk continuous_snd

@[simp]
theorem lab_edge (f : i ⟶ j) (X) (x) :
    L.lab (edge P t f X) x = ((L.gauge f).val (up P t X) x)⁻¹ :=
  L.lab_shift ..

@[simp]
theorem locMap_edge (f : i ⟶ j) (X) (x) : locMap (edge P t f X) x = x := by simp [locMap]


theorem frame_eq (s : L.Stable t) (f : i ⟶ j) (a : X ⟶ Y) (x) :
    (L.gauge f).val (up P t X) x * L.forward f (val L t a x).1 =
      (val L t (Orbit.map P t f a) x).1 * (L.gauge f).val (up P t Y) (locMap a x) := by
  have e := congrArg (fun b => L.lab b x) (edge_map f a)
  dsimp only at e
  rw [lab_comp, forward_total L t s, locMap_edge, lab_comp,
    locMap_map, lab_edge, lab_edge, edge_idx] at e
  change ((L.gauge f).val (up P t X) x)⁻¹ * (val L t (Orbit.map P t f a) x).1 =
    L.forward f (val L t a x).1 * ((L.gauge f).val (up P t Y) (locMap a x))⁻¹ at e
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq] at e
  exact e.symm

def frame (f : i ⟶ j) :
    ((transport L t s i).push (fwd L f)).Hom
      ((transport L t s j).pull (Orbit.onMap P t f)) where
  val X := ((L.gauge f).val (up P t X)).prodMk (.const _ 1)
  natural a x := Prod.ext (frame_eq L t s f a x) (by
    change 1 * Disc.of (tag P t a)⁻¹ = Disc.of (tag P t (Orbit.map P t f a))⁻¹ * 1
    rw [tag_map, one_mul, mul_one])

theorem val_incl {A B : (P.obj i).Test} (a : A ⟶ B) (x) :
    val L t ((Orbit.incl P t i).map a) x = ((L.T i).trans a x, 1) :=
  Prod.ext (L.lab_incl ..) (by simp)

theorem unit_fst (X) (x) :
    (val L t (Orbit.unit P t (i := i) X) x).1 = (L.T i).trans (P.unit (up P t X)) x :=
  congrArg Prod.fst (val_incl ..)

theorem mult_fst (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X) (x) :
    (val L t (Orbit.mult P t f g e X) x).1 = (L.T l).trans (P.mult f g e (up P t X)) x :=
  congrArg Prod.fst (val_incl ..)

end Extend

variable [∀ i, IsTopologicalGroup (G i)]

open Extend Orbit

/-- Label on the flow quotient. -/
def flowLabel (s : L.Stable t) : (P.flowQuot t).Label (fun i => G i × Disc H) where
  T := transport L t s
  forward := fwd L
  forward_id x := Prod.ext (L.forward_id x.1) rfl
  forward_comp f g x := Prod.ext (L.forward_comp f g x.1) rfl
  gauge := frame L t s
  gauge_id X x := Prod.ext ((L.gauge_id _ _).trans (unit_fst L t X x).symm) (by
    change 1 = (val L t (Orbit.unit P t X) x).2
    simp)
  gauge_comp {i j l} f g {h} e X x := by
    apply Prod.ext
    · change (L.gauge h).val (up P t X) x =
        (val L t (Orbit.mult P t f g e X) x).1 *
          (L.gauge g).val ((P.map f).obj (up P t X)) x *
          L.forward g ((L.gauge f).val (up P t X) x)
      rw [mult_fst]
      exact L.gauge_comp f g e _ _
    · change 1 = (val L t (Orbit.mult P t f g e X) x).2 * 1 * 1
      simp

variable (s : L.Stable t)

theorem flowLabel_incl {A B : (P.obj i).Test} (a : A ⟶ B) (x) :
    ((L.flowLabel t s).T i).trans ((Orbit.incl P t i).map a) x =
      ((L.T i).trans a x, 1) := val_incl ..

theorem flowLabel_snd {A B : (P.orbit t i).Test} (a : A ⟶ B) (x) :
    (((L.flowLabel t s).T i).trans a x).2 = Disc.of (tag P t a)⁻¹ := rfl

theorem flowLabel_shift (w : H) (X : (P.obj i).Test) (x) :
    ((L.flowLabel t s).T i).trans ((P.deck (t.time i)).shift w X) x =
      (((L.gauge (t.time i w)).val X x)⁻¹, Disc.of w⁻¹) :=
  Prod.ext (L.lab_shift ..) rfl

theorem flowLabel_forward (f : i ⟶ j) (g) :
    (L.flowLabel t s).forward f g = (L.forward f g.1, g.2) := rfl

theorem flowLabel_gauge (f : i ⟶ j) (X) (x) :
    ((L.flowLabel t s).gauge f).val X x = ((L.gauge f).val (up P t X) x, 1) := rfl

end Label
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo
