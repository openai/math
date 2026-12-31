module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Chord
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Harvest

/-!
# Hop actions on lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}

namespace Chord

variable {E : (P : Permission G.Z) → VP (A.D P)}

/-- Restrict an action separately checked on shift arrows. -/
def sub (c : A.Chord (fun P => asSys (E P))) (S : ∀ P, VSub (E P))
    (h : ∀ {P Q} (f : P ⟶ Q) X {x}, x ∈ (S Q).on ((A.shift f).obj X) →
      c.map (.across f X) x ∈ (S P).on X) :
    A.Chord (fun P => asSys (S P).pre) where
  map i := (c.map i).restrict fun _ => c.stable (S := fun P X => (S P).on X)
    (fun u => (S _).res u) h i
  up _ _ := Subtype.ext (c.up ..)
  comp _ _ _ := Subtype.ext (c.comp ..)

end Chord

namespace Hop

/-- The decoration arrow. -/
def dec (i : A.Hop X Y) : ((A.U P).dec X).test ⟶ ((A.U Q).dec Y).test :=
  ((A.move i.f).mapping X).arrow ≫ ((A.U Q).family.hom i.lift.choose).arrow

lemma base_dec (i : A.Hop X Y) : baseMap i.dec = i.b := by
  unfold dec
  rw [baseMap_comp]
  exact (Category.id_comp _).trans i.lift.choose_spec

lemma up_dec {X' : (A.D P).Test} (u : X ⟶ X') :
    (up u).dec = ((A.U P).family.hom u).arrow :=
  Deco.arrow_ext (base_dec _)

lemma across_dec (f : P ⟶ Q) (X : (A.D P).Test) :
    (across f X).dec = ((A.move f).mapping X).arrow :=
  Deco.arrow_ext (base_dec _)

lemma thenDo_dec (i : A.Hop X Y) (j : A.Hop Y Z) :
    (i.thenDo j).dec = i.dec ≫ j.dec := by
  apply Deco.arrow_ext
  rw [base_dec,baseMap_comp,base_dec,base_dec]
  rfl

end Hop

variable (A)

/-- Pulled back from decoration. -/
def dec (T : VP (Deco.display k)) :
    A.Chord (fun P => asSys (decPull T (A.U P).family)) where
  map i := resm T i.dec
  up u x := congrArg (fun z => resm T z x) (Hop.up_dec u)
  comp i j x := (resm_comp_apply T i.dec j.dec x).symm.trans
    (congrArg (fun z => resm T z x) (Hop.thenDo_dec i j).symm)

lemma dec_across (T : VP (Deco.display k)) (f : P ⟶ Q) (X : (A.D P).Test) (x) :
    (A.dec T).map (.across f X) x = (decMor T (A.move f).mapping).app X x :=
  congrArg (fun z => resm T z x) (Hop.across_dec f X)

def ds : A.Chord (fun P => asSys (A.U P).ds) :=
  A.dec _

lemma ds_across (f : P ⟶ Q) (X : (A.D P).Test) (x) :
    A.ds.map (.across f X) x = (A.move f).d.app X x :=
  A.dec_across _ f X x

variable [HaveOmega k]

def ker : A.Chord (fun P => asSys (A.U P).ext.A) :=
  Chord.sub A.ds (fun P => (A.U P).ext.asub) fun f X x hx => by
    rw [A.ds_across]
    exact ((A.move f).cmp.onA.app X ⟨x,hx⟩).prop

lemma ker_fit (f : P ⟶ Q) :
    Chord.Fits (V := fun P => (asSys (A.U P).ext.A).single 0)
      A.ker f (asHom (A.move f).cmp.onA.hom) :=
  fun X x => Subtype.ext (A.ds_across f X x.val).symm

lemma mapOne_id (x) : (A.move (𝟙 P)).cmp.mapOne x = x :=
  Subtype.ext ((A.ker_fit _).id x.val)

lemma mapOne_comp (f : P ⟶ Q) (g : Q ⟶ R) (x) :
    (A.move (f ≫ g)).cmp.mapOne x = (A.move f).cmp.mapOne ((A.move g).cmp.mapOne x) :=
  Subtype.ext ((A.ker_fit f).comp (A.ker_fit g) (A.ker_fit _) x.val)

def low : A.Chord (fun P => (A.leaf P).trial.A) :=
  Chord.sub A.ds (fun P => (A.U P).red.asub) fun f X x hx => by
    rw [A.ds_across]
    exact ((A.move f).redcmp.onA.app X ⟨x,hx⟩).prop

lemma low_fit (f : P ⟶ Q) :
    Chord.Fits (V := fun P => (A.leaf P).trial.A.single 0)
      A.low f (asHom (A.move f).redcmp.onA.hom) :=
  fun X x => Subtype.ext (A.ds_across f X x.val).symm

variable (G H)

def relabel {P Q : Permission G.Z} (f : P ⟶ Q) :
    Tens Q.n H × Q.Dvs G.Pt →ₗ[ℝ] Tens P.n H × P.Dvs G.Pt :=
  (H.pullTens f.sub).toLinearMap.prodMap (G.divPull f)

variable {G H} [G.DivPull]

lemma relabel_id (x) : relabel G H (𝟙 P) x = x :=
  Prod.ext (DFunLike.congr_fun H.pullTens_id x.1)
    (DFunLike.congr_fun (G.divPull_id P) x.2)

lemma relabel_comp (f : P ⟶ Q) (g : Q ⟶ R) (x) :
    relabel G H f (relabel G H g x) = relabel G H (f ≫ g) x :=
  Prod.ext (DFunLike.congr_fun (H.pullTens_comp g.sub f.sub).symm x.1)
    (DFunLike.congr_fun (G.divPull_comp f g).symm x.2)

def ambient : A.Chord (fun P => asSys (vpProd (vpConst (A.D P)
    (Tens P.n H × P.Dvs G.Pt)) (A.U P).ds)) where
  map i := (relabel G H i.f).prodMap (A.ds.map i)
  up u x := Prod.ext (relabel_id x.1) (A.ds.up u x.2)
  comp i j x := Prod.ext (relabel_comp _ _ x.1) (A.ds.comp i j x.2)

def mid : A.Chord (fun P => (A.leaf P).trial.M) :=
  Chord.sub A.ambient (fun P => (A.U P).red.lsub (A.leaf P).label) fun {P Q} f X x hx => by
    change (relabel G H _ x.1,A.ds.map (.across f X) x.2) ∈ _
    rw [A.ds_across]
    exact (((A.transport f).lo (A.ready Q) (A.ready P)).app X ⟨x,hx⟩).prop

lemma mid_val (A : Album k G H) {X : (A.D P).Test} {Y : (A.D Q).Test}
    (i : A.Hop X Y) (x) :
    (A.mid.map i x).val = (relabel G H i.f x.val.1,A.ds.map i x.val.2) := rfl

lemma mid_across (f : P ⟶ Q) (X : (A.D P).Test) (x) :
    A.mid.map (.across f X) x = ((A.transport f).lo (A.ready Q) (A.ready P)).app X x :=
  Subtype.ext ((A.mid_val _ x).trans ((congrArg
    (Prod.mk (relabel G H (Hop.across f X).f x.val.1)) (A.ds_across f X x.val.2)).trans
      ((A.transport f).lo_val (A.ready Q) (A.ready P) X x).symm))

variable {A}

lemma mid_i (i : A.Hop X Y) (x) :
    A.mid.map i ((A.leaf Q).trial.i.app Y x) =
      (A.leaf P).trial.i.app X (A.low.map i x) :=
  Subtype.ext (Prod.ext (map_zero (relabel G H i.f)) rfl)

lemma p_mid (i : A.Hop X Y) (x) :
    (A.leaf P).trial.p X (A.mid.map i x) =
      relabel G H i.f ((A.leaf Q).trial.p Y x) := rfl

omit [G.DivPull] [HaveOmega k] in
lemma domain (A : Album k G H) (f : P ⟶ Q) {x} (hx : x ∈ (A.leaf Q).domain) :
    relabel G H f x ∈ (A.leaf P).domain :=
  (A.transport f).domain hx

lemma solve_across (f : P ⟶ Q) (X : (A.D P).Test) (x : (A.leaf Q).domain) :
    A.mid.map (.across f X) ((A.ready Q).solve.y _ x) =
      (A.ready P).solve.y X ⟨_,A.domain f x.prop⟩ := by
  rw [A.mid_across]
  exact (A.transport f).solve (A.ready Q) (A.ready P) X x

lemma mid_solve (i : A.Hop X Y) (x) :
    A.mid.map i ((A.ready Q).solve.y Y x) =
      (A.ready P).solve.y X ⟨_,A.domain i.f x.prop⟩ := by
  obtain ⟨u,e⟩ := i.factor
  conv_lhs => rw [e,← A.mid.comp,A.mid.up,(A.ready Q).solve.natural]
  exact solve_across i.f X x

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
