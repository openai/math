module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Calendar
public import OAI.NumberTheory.Langlands.DG.Stem.Perform

/-!
# Transport of a single test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false

open Month

abbrev studio (U : UFrame I) (A B : I → Heart) :=
  Stem.studio U.f (harbor U A).C (harbor U B).C

def script (U : UFrame I) (e : Test A B) : (studio U A B).Obj :=
  fun i => op (e i)

variable {e d : Test A B}

lemma script_neg (p : Paid U e) (q : Paid U d) :
    (studio U A B).NoNeg (script U e) (script U d) :=
  Stem.noNeg ((p.exact.and q.exact).mono fun _ h => op_nn h.1 h.2)

abbrev Cue (e d : Test A B) := ∀ i, AT (e i) (d i)

def action (U : UFrame I) (g : Cue e d) : script U e ⟶ script U d :=
  pack _ _ fun i => opMap (g i)

lemma year_action (g : Cue e d) :
    ∀ᶠ i in U.f, year (action U g) i = opMap (g i) := year_pack ..

variable [RoofLaw]

abbrev start (U : UFrame I) (A B : I → Heart) :=
  Stem.eval U.f (harbor U A).C (harbor U B).C

abbrev actor (U : UFrame I) (e : Test A B) : (yard U A ⇉ yard U B).Obj :=
  (start U A B).h.obj (script U e)

def make (U : UFrame I) (g : Cue e d) : actor U e ⟶ actor U d :=
  (start U A B).h.map (action U g)



def link (e : Test A B) (X : (yard U A).Obj) (i) :
    ((actor U e).ob X) i ⟶ (op (e i)).ob (X i) :=
  (reads _ _ _).step (script U e) X i

lemma link_iso (e : Test A B) (X : (yard U A).Obj) :
    ∀ᶠ i in U.f, IsIso (link e X i) :=
  (reads _ _ _).iso (script U e) X

lemma link_follows : Follows e (actor U e).ob :=
  fun X => (link_iso e X).mono fun i _ => ⟨asIso (link e X i)⟩

lemma link_map (e : Test A B) {X Y : (yard U A).Obj} (f : X ⟶ Y) :
    ∀ᶠ i in U.f, year ((actor U e).h.map f) i ≫ link e Y i =
      link e X i ≫ (op (e i)).h.map (year f i) :=
  (reads _ _ _).right (script U e) f

lemma link_make (g : Cue e d) (X : (yard U A).Obj) :
    ∀ᶠ i in U.f, year (atV (make U g) X) i ≫ link d X i =
      link e X i ≫ atV (opMap (g i)) (X i) := by
  filter_upwards [(reads _ _ _).left (action U g) X, year_action (U := U) g] with i h k
  rw [Director.l_self,k] at h
  exact h

open Classical in
def mask (e : Test A B) (X : Month U A) :
    (actor U e).ob ((seed U A).obj X) ⟶ (seed U B).obj ((read e).obj X) :=
  pack _ _ fun i => if h : (e i).Exact then
    link e ((seed U A).obj X) i ≫ ((mark h).read (X.val i)).inv else 0

lemma year_mask (X : Month U A) :
    ∀ᶠ i in U.f, ∀ h : (e i).Exact, year (mask e X) i ≫ ((mark h).read _).hom =
      link e ((seed U A).obj X) i := by
  unfold mask
  refine (year_pack _ _ _).mono fun i w h => (congrArg (· ≫ _) w).trans ?_
  rw [dite_eq_left h]
  exact (Category.assoc ..).trans
    ((congrArg (_ ≫ ·) (((mark h).read (X.val i)).inv_hom_id)).trans (Category.comp_id _))

set_option backward.isDefEq.respectTransparency.types false in
lemma mask_iso (p : Paid U e) (X : Month U A) : IsIso (mask e X) := by
  apply iso_of_year
  filter_upwards [year_mask (e := e) X,p.exact,link_iso e ((seed U A).obj X)] with i w h k
  rw [← w h] at k
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (((mark h).read (X.val i)).hom) _ k

omit [RoofLaw] [Db.Law] in
private lemma splice {C : Type} [Category.{0} C] {X Y X' Y' A B : C}
    {u : X ⟶ A} {v : Y ⟶ B} {f : X ⟶ Y} {g : X' ⟶ Y'} {k : A ⟶ B}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {i : X' ≅ A} {j : Y' ≅ B}
    (p : x ≫ i.hom = u) (q : y ≫ j.hom = v)
    (e : f ≫ v = u ≫ k) (h : g ≫ j.hom = i.hom ≫ k) : f ≫ y = x ≫ g := by
  rw [← cancel_mono j.hom, Category.assoc,q,e,Category.assoc,h,← Category.assoc,p]

lemma mask_nat (p : Paid U e) {X Y} (f : X ⟶ Y) :
    (actor U e).h.map ((seed U A).map f) ≫ mask e Y =
      mask e X ≫ (seed U B).map ((read e).map f) := by
  apply Stem.ext
  filter_upwards [year_comp ((actor U e).h.map ((seed U A).map f)) (mask e Y),
    year_comp (mask e X) ((seed U B).map ((read e).map f)), year_mask (e:=e) X, year_mask (e:=e) Y,
    p.exact,link_map e ((seed U A).map f), year_seed f, year_seed ((read e).map f),
    ink_read e f] with i a b x y h k w u v
  rw [a,b,u,v]
  rw [w] at k
  exact splice (x h) (y h) k ((mark h).nat (ink f i))

def masks (p : Paid U e) :
    seed U A ⋙ (actor U e).h ≅ read e ⋙ seed U B :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ (mask e X) (mask_iso p X))
    (fun f => mask_nat p f)

lemma mask_make (p : Paid U e) (q : Paid U d) (g : Cue e d) (X : Month U A) :
    atV (make U g) ((seed U A).obj X) ≫ mask d X =
      mask e X ≫ (seed U B).map ((wave g).app X) := by
  apply Stem.ext
  filter_upwards [year_comp (atV (make U g) ((seed U A).obj X)) (mask d X),
    year_comp (mask e X) ((seed U B).map ((wave g).app X)),year_mask (e:=e) X,year_mask (e:=d) X,
    p.exact,q.exact,link_make g ((seed U A).obj X), year_seed ((wave g).app X),ink_wave g X]
    with i a b x y h j k u v
  rw [a,b,u,v]
  exact splice (x h) (y j) k (op_edge h j (g i) (X.val i))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
