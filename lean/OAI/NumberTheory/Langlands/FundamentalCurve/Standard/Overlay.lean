module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck

/-!
# Quotienting a pseudofunctor along a system of deck groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard


open CategoryTheory Sites

variable {C : Type} [SmallCategory C]

/-- Group system on a category. -/
structure Groups (C : Type) [SmallCategory C] where
  G : C → Type
  [group (i) : Group (G i)]
  map {i j} : (i ⟶ j) → (G i →* G j)
  id (i g) : map (𝟙 i) g = g
  comp {i j l} (f : i ⟶ j) (u : j ⟶ l) (g) : map (f ≫ u) g = map u (map f g)

attribute [instance] Groups.group

namespace Groups

variable (D : Groups C) {i j l : C}

/-- Category with added loop groups at each object (Grothendieck construction). -/
structure Total (D : Groups C) where
  obj : C

abbrev node (i : C) : D.Total := ⟨i⟩

@[ext]
structure Arr (i j : C) where
  base : i ⟶ j
  tag : D.G j

instance : SmallCategory D.Total where
  Hom x y := D.Arr x.obj y.obj
  id _ := ⟨𝟙 _,1⟩
  comp f g := ⟨f.base ≫ g.base,g.tag * D.map g.base f.tag⟩
  id_comp _ := Arr.ext (Category.id_comp _) (by simp)
  comp_id _ := Arr.ext (Category.comp_id _) (by simp [D.id])
  assoc _ _ _ := Arr.ext (Category.assoc ..) (by simp [D.comp,mul_assoc])

def lift (f : i ⟶ j) : D.node i ⟶ D.node j := ⟨f,1⟩

theorem lift_comp (f : i ⟶ j) (g : j ⟶ l) :
    D.lift f ≫ D.lift g = D.lift (f ≫ g) :=
  Arr.ext rfl (by change 1 * D.map _ 1 = _; rw [one_mul,map_one]; rfl)

def loop (i) : D.G i →* End (D.node i) where
  toFun g := ⟨𝟙 i,g⟩
  map_one' := rfl
  map_mul' g _ := Arr.ext (Category.id_comp _).symm (congrArg (g * ·) (D.id ..).symm)

end Groups

namespace Overlay

open Pseudo
variable {D : Groups C} {k : Type} [CommRing k] {P : Pseudo k D.Total} {i j l : C}

/-- Abbreviations for objects indexed by nodes. -/
abbrev test (P : Pseudo k D.Total) (i) := (P.obj (D.node i)).Test
abbrev tot (a : test P i) := (P.incl _).obj a

variable {a : test P i} {b : test P j} {c : test P l}

def deg (u : tot a ⟶ tot b) : i ⟶ j := u.idx.base
def tag (u : tot a ⟶ tot b) : D.G j := u.idx.tag

theorem deg_comp (u : tot a ⟶ tot b) (v : tot b ⟶ tot c) :
    deg (u ≫ v) = deg u ≫ deg v := rfl
theorem tag_comp (u : tot a ⟶ tot b) (v : tot b ⟶ tot c) :
    tag (u ≫ v) = tag v * D.map (deg v) (tag u) := rfl

theorem deg_shift (f : i ⟶ j) (a : test P i) :
    deg (P.shift (D.lift f) a) = f := rfl

theorem tag_post (f : i ⟶ j) (v : tot ((P.map (D.lift f)).obj a) ⟶ tot c) :
    tag (P.shift (D.lift f) a ≫ v) = tag v := by
  change _ * D.map _ 1 = _
  rw [map_one,mul_one]
  rfl

/-- Cancel from a shift. -/
theorem cancel {f : i ⟶ j} {v w : tot ((P.map (D.lift f)).obj a) ⟶ tot c}
    (d : deg v = deg w)
    (e : P.shift (D.lift f) a ≫ v = P.shift (D.lift f) a ≫ w) : v = w := by
  have ei : v.idx = w.idx :=
    Groups.Arr.ext d (by simpa only [tag_post] using! congrArg tag e)
  obtain ⟨p,s,rfl⟩ : ∃ p s, v = arr p s := ⟨_,_,rfl⟩
  obtain ⟨t,rfl⟩ := exists_arr w (show w.idx = p from ei.symm)
  rw [shift,arr_comp_arr _ _ _ _ rfl,arr_comp_arr _ _ _ _ rfl,arr_inj,
    DisplayMap.map_id,Category.id_comp,Category.id_comp,cancel_epi] at e
  exact e ▸ rfl

theorem factor (f : i ⟶ j) (g : j ⟶ l) (w : tot a ⟶ tot c)
    (d : deg w = f ≫ g) :
    ∃ v : tot ((P.map (D.lift f)).obj a) ⟶ tot c,
      deg v = g ∧ P.shift (D.lift f) a ≫ v = w := by
  let p : D.node j ⟶ D.node l := ⟨g,tag w⟩
  have e : w.idx = D.lift f ≫ p := Groups.Arr.ext d (by
    change tag w = tag w * D.map _ 1
    rw [map_one,mul_one])
  obtain ⟨s,es⟩ := exists_arr w e
  refine ⟨arr p (inv (P.mult (D.lift f) p rfl a) ≫ s),rfl,Eq.trans ?_ es.symm⟩
  rw [shift,arr_comp_arr _ _ _ _ rfl,DisplayMap.map_id,Category.id_comp]
  exact arr_inj.mpr (IsIso.hom_inv_id_assoc ..)

/-- A presentation of the fiber over i by a deck quotient:
it embeds in total, with precisely the arrows of identity degree. -/
structure DeckAt (P : Pseudo k D.Total) (i : C) where
  deck : Deck (P.obj (D.node i)) (D.G i)
  send {a b : deck.quot.Test} :
    (a ⟶ b) → (tot (deck.up a) ⟶ tot (deck.up b))
  base {a b : _} (f : a ⟶ b) : baseMap (send f) = baseMap f
  comp {a b c : _} (f : a ⟶ b) (g : b ⟶ c) : send (f ≫ g) = send f ≫ send g
  incl {a b : _} (f : a ⟶ b) : send (deck.incl.map f) = (P.incl _).map f
  degree {a b : _} (f : a ⟶ b) : deg (send f) = 𝟙 _
  tagged {a b : _} (f : a ⟶ b) : tag (send f) = deck.tag f
  inj {a b : _} : Function.Injective (@send a b)
  surj {a b : _} (t) : deg t = 𝟙 i → ∃ f : a ⟶ b, send f = t

theorem DeckAt.id (q : DeckAt P i) (a) : q.send (𝟙 a) = 𝟙 _ :=
  (q.incl (𝟙 (q.deck.up a))).trans ((P.incl _).map_id _)

variable (P)

/-- Standard deck quotient. -/
abbrev canonical (i) : DeckAt P i where
  deck := P.deck (D.loop i)
  send f := DeckArr.total f
  base _ := rfl
  comp _ _ := rfl
  incl _ := rfl
  degree f := congrArg Groups.Arr.base (DeckArr.idx f)
  tagged f := congrArg Groups.Arr.tag (DeckArr.idx f)
  inj {a b} f g e := DeckArr.ext (by
    have eq := congrArg TotalArr.idx e
    erw [DeckArr.idx,DeckArr.idx] at eq
    exact congrArg Groups.Arr.tag eq) e
  surj t d := ⟨DeckArr.mk (tag t) t (Groups.Arr.ext d rfl),rfl⟩

/-- Trivial action. -/
abbrev trivialDeck (X : Display k) (G : Type) [Group G] [Subsingleton G] :
    Deck X G where
  Arr := (· ⟶ ·)
  unit f := f
  comp := (· ≫ ·)
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  unit_comp _ _ := rfl
  proj := baseMap
  proj_unit _ := rfl
  proj_comp := baseMap_comp
  tag' _ := 1
  tag_unit' _ := rfl
  tag_comp' _ _ := Subsingleton.elim ..
  injective := id
  lift f _ := ⟨f,rfl⟩
  move _ := DisplayMap.id _
  shift' _ _ := 𝟙 _
  iso' _ _ := ⟨𝟙 _,Category.id_comp _,Category.id_comp _⟩
  tag_shift' _ _ := Subsingleton.elim ..
  proj_shift _ _ := baseMap_id _
  natural' _ _ _ f := (Category.comp_id f).trans (Category.id_comp f).symm

abbrev same (i) [Subsingleton (D.G i)] : DeckAt P i where
  deck := trivialDeck _ _
  send f := (P.incl _).map f
  base f := (P.incl _).base_map f
  comp f g := (P.incl _).map_comp f g
  incl _ := rfl
  degree _ := rfl
  tagged _ := rfl
  inj h := (incl_map_inj ..).mp h
  surj t d := by
    obtain ⟨f,e⟩ := exists_incl_map t (Groups.Arr.ext d (Subsingleton.elim ..))
    exact ⟨f,e.symm⟩

variable {P} (Q : ∀ i, DeckAt P i)

abbrev node (i) := (Q i).deck.quot
abbrev incl (i) := (Q i).deck.incl
abbrev up (x : (node Q i).Test) := (Q i).deck.up x

abbrev into (i) : DisplayMap (node Q i) P.total where
  data x := (tot (up Q x)).data
  map' := (Q i).send
  map_id' := (Q i).id
  map_comp' := (Q i).comp
  base_map' := (Q i).base

variable (f : i ⟶ j)

abbrev push (x : (node Q i).Test) : (node Q j).Test :=
  (incl Q _).obj ((P.map (D.lift f)).obj (up Q x))

abbrev shift (x : (node Q i).Test) :
    tot ((Q i).deck.up x) ⟶ tot ((Q j).deck.up (push Q f x)) :=
  P.shift (D.lift f) (up Q x)

variable {x y z : (node Q i).Test}

theorem ext {w : (node Q j).Test} (u v : push Q f x ⟶ w)
    (e : shift Q f x ≫ (Q j).send u = shift Q f x ≫ (Q j).send v) : u = v :=
  (Q j).inj (cancel (((Q j).degree u).trans ((Q j).degree v).symm) e)

theorem square_ex (u : x ⟶ y) :
    ∃ v : push Q f x ⟶ push Q f y,
      shift Q f x ≫ (Q j).send v = (Q i).send u ≫ shift Q f y := by
  obtain ⟨t,d,e⟩ := factor f (𝟙 _) ((Q i).send u ≫ shift Q f y) (by
    erw [deg_comp,DeckAt.degree,deg_shift]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨v,rfl⟩ := (Q j).surj (a := push Q f x) (b := push Q f y) t d
  exact ⟨v,e⟩

def run (u : x ⟶ y) := (square_ex Q f u).choose

@[reassoc]
theorem square (u : x ⟶ y) :
    shift Q f x ≫ (Q j).send (run Q f u) = (Q i).send u ≫ shift Q f y :=
  (square_ex Q f u).choose_spec

theorem base_shift (x) : baseMap (shift Q f x) = 𝟙 x.base := shift_base ..

theorem run_id (x) : run Q f (𝟙 x) = 𝟙 _ := by
  apply ext Q f; rw [square,DeckAt.id,DeckAt.id,Category.id_comp,Category.comp_id]

theorem run_comp (u : x ⟶ y) (v : y ⟶ z) :
    run Q f (u ≫ v) = run Q f u ≫ run Q f v := by
  apply ext Q f
  rw [square,DeckAt.comp,DeckAt.comp,square_assoc,square,Category.assoc]

theorem run_base (u : x ⟶ y) : baseMap (run Q f u) = baseMap u := by
  have h := congrArg baseMap (square Q f u)
  erw [baseMap_comp,baseMap_comp,DeckAt.base,DeckAt.base,base_shift,base_shift] at h
  exact h

theorem run_incl {a b : test P i} (u : a ⟶ b) :
    run Q f ((Q i).deck.incl.map u) =
      (Q j).deck.incl.map ((P.map (D.lift f)).map u) := by
  apply ext Q f
  erw [square,DeckAt.incl,DeckAt.incl]
  exact shift_nat _ _

theorem tag_run (u : x ⟶ y) :
    (Q j).deck.tag (run Q f u) = D.map f ((Q i).deck.tag u) := by
  have e := congrArg tag (square Q f u)
  erw [tag_post,DeckAt.tagged,tag_comp,DeckAt.tagged] at e
  exact e.trans (one_mul _)

abbrev map : DisplayMap (node Q i) (node Q j) where
  data x := (push Q f x).data
  map' := run Q f
  map_id' := run_id Q f
  map_comp' := run_comp Q f
  base_map' := run_base Q f

abbrev unit (x : (node Q i).Test) : push Q (𝟙 _) x ⟶ x :=
  (incl Q i).map (P.unit (up Q x))

variable (g : j ⟶ l) {h : i ⟶ l}

abbrev upstairs {f : i ⟶ j} {g : j ⟶ l} (e : f ≫ g = h) :
    D.lift f ≫ D.lift g = D.lift h :=
  (D.lift_comp ..).trans (congrArg D.lift e)

abbrev mult (e : f ≫ g = h) (x) :
    push Q h x ⟶ push Q g (push Q f x) :=
  (incl Q _).map (P.mult _ _ (upstairs e) (up Q x))

@[reassoc] theorem shift_unit (x : (node Q i).Test) :
    shift Q (𝟙 _) x ≫ (Q i).send (unit Q x) = 𝟙 _ := by
  erw [DeckAt.incl]; exact P.shift_unit _

@[reassoc] theorem shift_shift (e : f ≫ g = h) (x) :
    shift Q f x ≫ shift Q g _ = shift Q h x ≫ (Q l).send (mult Q f g e x) := by
  erw [DeckAt.incl]; exact P.shift_comp_shift _ _ _ _

theorem unit_nat (u : x ⟶ y) :
    run Q (𝟙 _) u ≫ unit Q y = unit Q x ≫ u := by
  apply ext Q (𝟙 _)
  rw [DeckAt.comp,DeckAt.comp,square_assoc,shift_unit,shift_unit_assoc,Category.comp_id]

theorem mult_nat (e : f ≫ g = h) (u : x ⟶ y) :
    run Q h u ≫ mult Q f g e y = mult Q f g e x ≫ run Q g (run Q f u) := by
  apply ext Q h
  rw [DeckAt.comp,DeckAt.comp,square_assoc, ← shift_shift,← shift_shift_assoc,
    square,square_assoc]

theorem unit_left (x) :
    mult Q (𝟙 _) f (Category.id_comp _) x ≫ run Q f (unit Q x) = 𝟙 _ := by
  apply ext Q f
  rw [DeckAt.comp,DeckAt.id,← shift_shift_assoc,square,shift_unit_assoc,Category.comp_id]

theorem unit_right (x) :
    mult Q f (𝟙 _) (Category.comp_id _) x ≫ unit Q _ = 𝟙 _ := by
  apply ext Q f
  rw [DeckAt.comp,DeckAt.id,← shift_shift_assoc,shift_unit]

theorem assoc {m} (u : l ⟶ m)
    {p q r} (ep : f ≫ g = p) (eqn : g ≫ u = q) (el : p ≫ u = r)
    (er : f ≫ q = r) (x) :
    mult Q p u el x ≫ run Q u (mult Q f g ep x) =
      mult Q f q er x ≫ mult Q g u eqn _ := by
  apply ext Q r
  rw [DeckAt.comp,DeckAt.comp,← shift_shift_assoc,square,← shift_shift_assoc,
    ← shift_shift_assoc, ← shift_shift]

theorem iso_incl {a b : test P i} (v : a ⟶ b) [IsIso v] :
    IsIso ((incl Q i).map v) :=
  inferInstanceAs (IsIso ((incl Q i).functor.map v))

/-- Quotient pseudofunctor. -/
abbrev pseudo : Pseudo k C where
  obj := node Q
  map := map Q
  unit := unit Q
  mult := mult Q
  unit_base _ := ((incl Q _).base_map _).trans (P.unit_base _)
  mult_base _ _ _ _ _ := ((incl Q _).base_map _).trans (P.mult_base ..)
  unit_iso x := iso_incl Q (P.unit (up Q x))
  mult_iso _ _ _ e x := iso_incl Q (P.mult _ _ (upstairs e) (up Q x))
  unit_nat := Overlay.unit_nat Q
  mult_nat f g _ e _ _ u := Overlay.mult_nat Q f g e u
  unit_left := Overlay.unit_left Q
  unit_right := Overlay.unit_right Q
  assoc f g h := Overlay.assoc Q f g h

end Overlay
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
