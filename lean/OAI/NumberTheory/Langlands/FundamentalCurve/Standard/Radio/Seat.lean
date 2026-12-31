module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Clear

/-!
# Raising the receiver
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k l : Type} [Field k] [Field l]
variable (C : Pseudo l Timed) [∀ i, IsPrest (C.obj i)]
variable {I J : Cof}

abbrev stageId (I : Cof) : Timed := ⟨right I⟩
abbrev post (d : Earlier J I) : stageId J ⟶ stageId I := ⟨⟨d⟩,1⟩

abbrev stage (I : Cof) : Clock l := ⟨_,inferInstance,C.deck (Shape.flow.time (stageId I))⟩
abbrev complete := stage C Cof.all

open Pseudo
abbrev dropTo (d : Earlier J I) : Link (.refl l) (stage C J) (stage C I) where
  top := (C.map (post d)).view
  arr := Orbit.map C Shape.flow (post d)
  tag := Orbit.tag_map (post d)
  base := Orbit.map_base (post d)
  comp := Orbit.map_comp (post d)
  incl := Orbit.map_incl (P := C) Shape.flow (post d)

abbrev last (I) : Link (.refl l) (stage C I) (complete C) :=
  dropTo C (Set.subset_univ _)

abbrev closePair (d : Earlier J I) :
    Cell (last C J).below (thenView (dropTo C d).below (last C I).below) :=
  let h : post d ≫ forgetPrimes I = forgetPrimes J := by
    exact Groups.Arr.ext rfl (mul_one _)
  let P := C.flowQuot Shape.flow
  { app := P.mult _ _ h
    base := P.mult_base _ _ h
    natural f := (P.mult_nat _ _ h f).symm }

variable {C}
open Monitor

theorem on_point (h : Lamps C) (p) :
    (complete C).light p = beacon C p := by
  have : ∃! U, Signal (complete C).deck p U ∧ Thin U :=
    ⟨_,⟨h.deletion.beacon p,(h.marks.2.1 p).thin⟩,
      fun _ g => (Beacon.eq_iff h.deletion ..).mp g.1⟩
  rw [Clock.light,dite_eq_left this]
  exact (Beacon.eq_iff h.deletion ..).mp this.exists.choose_spec.1

theorem fills (h : Lamps C) (I) :
    Record.Chart.Onto (C.map (forgetPrimes I)) ((complete C).keeps I) := by
  unfold Clock.keeps
  simp_rw [on_point h]
  obtain ⟨⟨-, -, -, -, g⟩,-⟩ := h.marks
  exact g I

abbrev finalGate (h : Lamps C) (I) : Link (.refl l) (stage C I) ((complete C).clear I) :=
  (last C I).lands I (fills h I).mem

theorem allowed (h : Lamps C) (I) : Onto (finalGate h I).top where
  ff := (fills h I).map
  lift X := by
    obtain ⟨x,i,e⟩ := (fills h I).lift (((complete C).panel I).obj X) X.data.property
    exact ⟨x,i.hom,e⟩

variable {D : Clock k} {e : Retag k l}
variable (r : Link e D (complete C))

set_option backward.isDefEq.respectTransparency.types false in
structure Seat (I : Cof) where
  leg : Link e (D.clear I) (stage C I)
  comparison : Cell (thenView leg.below (last C I).below)
    (thenView (e := .refl k) (e' := e) (D.noon I).below r.below)
  tag (X) : (complete C).deck.tag (comparison.app X) = 1

namespace Seat
variable {r} (s : Seat r I) (j : Seat r J)

abbrev Connection (d : Earlier J I) :=
  Cell (thenView j.leg.below (dropTo C d).below)
    (thenView (e := .refl k) (e' := e) (D.step d).below s.leg.below)

/-- Canonical: commutes with the given completion comparisons. -/
def Connects (d : Earlier J I) (c : s.Connection j d) : Prop :=
  ∀ X, (closePair C d).app (j.leg.below.obj X) ≫
    (last C I).below.map (c.app X) ≫ s.comparison.app ((D.step d).below.obj X) =
    j.comparison.app X

private abbrev outside (d : Earlier J I) :=
  ((closePair C d).symm.pre j.leg.below).trans
    (j.comparison.trans (s.comparison.symm.pre (D.step d).below))

private lemma cell_iso {X : Display k} {e : Retag k l} {Z : Display l}
    [IsPrest Z] {A B : View e X Z} (c : Cell A B) T : IsIso (c.app T) := inferInstance

private lemma join {Z : Type*} [Category* Z] {A B C D : Z} (f : A ⟶ B) (g : A ⟶ C) (h : D ⟶ C)
    [IsIso f] [IsIso h] :
    f ≫ (inv f ≫ g ≫ inv h) ≫ h = g := by simp

theorem possible (h : Lamps C) (d : Earlier J I) : ∃ c, s.Connects j d c := by
  let f := thenView j.leg.below (dropTo C d).below
  let v := thenView (D.step d).below s.leg.below
  obtain ⟨c,hc⟩ := Cell.lift (A := f) (B := v) (last C I).below
    ((last C I).ff (fills h I).map) (s.outside j d)
  refine ⟨c, fun X => ?_⟩
  rw [hc]
  let a := @join _ _ _ _ _ _ ((closePair C d).app (j.leg.below.obj X)) (j.comparison.app X)
    (s.comparison.app ((D.step d).below.obj X))
    (cell_iso (closePair C d) (j.leg.below.obj X))
    (cell_iso s.comparison ((D.step d).below.obj X))
  exact a

theorem tag_connected (d : Earlier J I) (c) (hc : s.Connects j d c) (X) :
    (stage C I).deck.tag (c.app X) = 1 := by
  have m := congrArg (complete C).deck.tag (hc X)
  have one Y : (complete C).deck.tag ((closePair C d).app Y) = 1 := rfl
  erw [Deck.tag_comp,Deck.tag_comp,j.tag,s.tag,one,mul_one,one_mul] at m
  exact ((last C I).tag _).symm.trans m

private theorem across {D : Clock l} {X Y : D.floor.Test} (V : D.site.Patch)
    (f : X ⟶ Y) (t : D.deck.tag f = 1) :
    preimage (baseMap f) (V.on (D.deck.up Y)) = V.on (D.deck.up X) := by
  let u : D.deck.up X ⟶ D.deck.up Y := D.deck.ofTag f t
  have b := D.deck.incl.base_map u
  have m := V.map u
  rw [← b] at m
  unfold u at m
  erw [Deck.incl_ofTag] at m
  exact m

theorem right_marks (h : Lamps C) (g : r.Bright) (n i) :
    (rightMarks C I n i).view s.leg.top = D.marks I n i := by
  let V := (complete C).light (n i)
  refine Display.Patch.ext fun X => ?_
  let x := (D.clear I).foot X
  have m := across V (s.comparison.app x) (s.tag x)
  rw [s.comparison.base] at m
  rw [rightMarks, ← on_point h]
  change _ = (D.light (n i)).on ((D.panel I).obj X)
  rw [← g]
  exact m.symm

end Seat

structure Reception where
  seat (I : Cof) : Seat r I
  via {J I : Cof} (d : Earlier J I) : (seat I).Connection (seat J) d
  connects {J I : Cof} (d : Earlier J I) : (seat I).Connects (seat J) d (via d)

/-- The reception is good up to stage W. -/
def Reception.Heard {r} (R : Reception (C := C) (e := e) (D := D) r) (W : Cof) : Prop :=
  ∀ I, Earlier I W →
    (R.seat I).leg.Dense ∧ ∀ n i, (rightMarks C I n i).view (R.seat I).leg.top = D.marks I n i

theorem Reception.Heard.shrink {r} {R : Reception (C := C) (e := e) (D := D) r}
    (w : R.Heard I) (d : Earlier J I) : R.Heard J :=
  fun _ b => w _ (Set.Subset.trans b d)

theorem stage_light (h : Lamps C) (I) (p) :
    (stage C I).light p = (beacon C p).view (last C I).top ∧
    ((stage C I).light p ≠ ⊤ ↔ p ∈ I.val) := by
  obtain ⟨m,s⟩ := h.seen I (S := (stage C I).deck) (fun V => (last C I).rotate V) p
  suffices e : (stage C I).light p = (beacon C p).restrict (C.map (forgetPrimes I)) from
    ⟨e,by rw [e]; exact m⟩
  unfold Clock.light
  split
  · rename_i z
    exact ((s _).mp z.exists.choose_spec).2
  · rename_i z
    symm
    by_contra n
    exact z ⟨_,(s _).mpr ⟨m.mp n,rfl⟩,fun _ k => ((s _).mp k).2⟩

theorem bright (h : Lamps C) (W) : (last C W).Bright :=
  fun p => by rw [on_point h]; exact (stage_light h W p).1.symm

theorem late (h : Lamps C) {W} (d : Earlier I W) :
    Onto ((last C W).night (bright h W) I).top where
  ff X Y := (fills h W).map (((stage C W).panel I).obj X) (((stage C W).panel I).obj Y)
  lift X := by
    let x := ((complete C).panel I).obj X
    obtain ⟨y,b,e⟩ := (fills h W).lift x (fun p hp => X.data.property p (mt (@d p) hp))
    have hy := ((last C W).keeps (bright h W) I ⟨_,y⟩).mp
      ((complete C).down I b.hom X.data.property)
    exact ⟨⟨y,hy⟩,b.hom,e⟩

variable {W : Cof} (q : Link e D (stage C W)) (g : q.Dense)

include g in
theorem detected (h : Lamps C) (p) : D.light p ≠ ⊤ ↔ p ∈ W.val := by
  unfold Link.Dense at g
  let i := Display.Patch.viewIso q.top
  rw [← q.light g, ← (stage_light h W p).2]
  change i _ ≠ _ ↔ _
  rw [← i.map_top, Ne, i.injective.eq_iff]

theorem high {W : Cof} (v : ∀ p, D.light p ≠ ⊤ ↔ p ∈ W.val) : ∀ X, D.keeps W X :=
  fun _ p hp => by rw [not_not.mp (mt (v p).mp hp)]; rfl

abbrev back : Link e D (complete C) := q.thenGo (last C W)

abbrev endSeat : Seat (back q) W where
  leg := (D.noon W).thenGo q
  comparison := {
    app _ := 𝟙 _
    base _ := baseMap_id _
    natural _ := by erw [Category.id_comp,Category.comp_id]; rfl }
  tag _ := rfl

include g in
theorem reception (h : Lamps C) :
    ∃ R : Reception (back q), R.Heard W ∧ R.seat W = endSeat q := by
  classical
  have b : (back q).Bright := fun p => by
    rw [← q.light g, ← bright h W p]
  have lifted I : ∃ s : Seat (back q) I, Earlier I W → s.leg.Dense := by
    obtain ⟨a,ha,c,t⟩ := (finalGate h I).inverse (allowed h I)
    let n := (back q).night b I
    let v := c.pre n.below
    refine ⟨{
      leg := n.thenGo a
      comparison := {
        app := v.app
        base := v.base
        natural := v.natural }
      tag X := t (n.below.obj X) }, fun d => n.go_dense a ?_ ha⟩
    exact (q.night (q.light g) I).go_dense ((last C W).night (bright h W) I)
      (q.night_dense _ I g) (late h d).dense
  let s := Function.update (fun I => (lifted I).choose) W (endSeat q)
  have top : s W = endSeat q := Function.update_self ..
  let R : Reception (back q) :=
    ⟨s,fun d => ((s _).possible (s _) h d).choose, fun _ => Exists.choose_spec _⟩
  refine ⟨R,fun I d => ⟨show (s I).leg.Dense from ?_, (s I).right_marks h b⟩,top⟩
  by_cases k : I = W
  · subst I
    have onto : Onto (D.noon W).top :=
      ⟨fun _ _ => Function.bijective_id, fun X =>
        ⟨⟨X.data,high (detected q g h) X⟩,𝟙 X,baseMap_id _⟩⟩
    rw [top]
    exact (D.noon W).go_dense q onto.dense g
  · unfold s
    rw [Function.update_of_ne k]
    exact (lifted I).choose_spec d

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
