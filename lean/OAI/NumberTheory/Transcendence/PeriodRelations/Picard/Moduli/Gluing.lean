module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Components

/-!
# Gluing pieces

Directly produce the gluing data and use the sheaf property.
This completes representability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

variable {X : SchFT k} {T U V : Base k}

open Base Fam

namespace Atlas
variable (A : Atlas X)

abbrev pairs := ∀ i j, Overlap (A.P i) (A.P j)

variable {A} (d : A.pairs) (i j l : A.I)

def flip : (d i j).site ⟶ (d j i).site :=
  ((d j i).lift _ _ (d i j).eqn.symm).choose

@[reassoc] theorem flip_p : flip d i j ≫ (d j i).p = (d i j).q :=
  ((d j i).lift _ _ (d i j).eqn.symm).choose_spec.1

theorem flip_self : flip d i i = 𝟙 _ :=
  cancel_right (d i i).p (by
    rw [Category.id_comp, flip_p]
    exact (A.P i).monic _ _ (d i i).eqn.symm)

theorem iso_self : IsIso (d i i).p.left := by
  obtain ⟨a,e,_⟩ := (d i i).lift (𝟙 _) (𝟙 _) rfl
  exact ⟨a.left,
    (cancel_mono (d i i).p.left).mp (by
      rw [Category.assoc,← Over.comp_left,e,Over.id_left, Category.comp_id, Category.id_comp]),
    congrArg Over.Hom.left e⟩

abbrev triple := pb (d i j).p (d i l).p
abbrev tf := fstBase (d i j).p (d i l).p
abbrev ts := sndBase (d i j).p (d i l).p

def marks : Fam X (triple d i j l) :=
  pull (tf d i j l ≫ (d i j).p) (A.P i).fam

theorem monic_marks : Monic (marks d i j l) := by
  intro U f g e
  have : Mono (tf d i j l).left :=
    inferInstanceAs (Mono (pullback.fst (d i j).p.left (d i l).p.left))
  rw [marks,← pull_comp,← pull_comp,← Category.assoc,← Category.assoc] at e
  exact cancel_right (tf d i j l) (cancel_right (d i j).p ((A.P i).monic _ _ e))

theorem rotate : ∃ r : triple d i j l ⟶ triple d j l i,
    r ≫ ts d j l i = tf d i j l ≫ flip d i j := by
  obtain ⟨a,e,-⟩ := (d j l).lift (tf d i j l ≫ (d i j).q) (ts d i j l ≫ (d i l).q) (by
    rw [pull_comp,pull_comp,← (d i j).eqn,← (d i l).eqn,← pull_comp,← pull_comp]
    exact congrArg (fun f => pull f (A.P i).fam) (Base.sq _ _))
  obtain ⟨r,-,w⟩ := Base.lift (f := (d j l).p) (g := (d j i).p)
    a (tf d i j l ≫ flip d i j) (by rw [e,Category.assoc,flip_p])
  exact ⟨r,w⟩

def spin := (rotate d i j l).choose

theorem pull_spin : pull (spin d i j l) (marks d j l i) = marks d i j l := by
  have s : spin d i j l ≫ ts d j l i = _ := (rotate d i j l).choose_spec
  have w : tf d j l i ≫ (d j l).p = ts d j l i ≫ (d j i).p := Base.sq _ _
  rw [marks,w,← pull_comp,← Category.assoc,s,Category.assoc,flip_p,
    pull_comp,← (d i j).eqn,← pull_comp]
  rfl

theorem cycle : spin d i j l ≫ spin d j l i ≫ spin d l i j = 𝟙 _ :=
  monic_marks d i j l _ _ (by rw [pull_id,pull_comp,pull_comp,pull_spin,pull_spin,pull_spin])

def data : Scheme.GlueData where
  J := A.I
  U i := (A.P i).site.left
  V p := (d p.1 p.2).site.left
  f i j := (d i j).p.left
  f_id := iso_self d
  f_open i j := (d i j).imm
  t i j := (flip d i j).left
  t_id i := congrArg Over.Hom.left (flip_self d i)
  t' i j l := (spin d i j l).left
  t_fac i j l := congrArg Over.Hom.left (rotate d i j l).choose_spec
  cocycle i j l := congrArg Over.Hom.left (cycle d i j l)

structure Cone (d : A.pairs) where
  B : Base k
  map (i : A.I) : (A.P i).site ⟶ B
  [imm (i : A.I) : IsOpenImmersion (map i).left]
  pb (i j : A.I) : IsPullback (d i j).p.left (d i j).q.left (map i).left (map j).left
  covers (x : B.left) : ∃ i, x ∈ Set.range (map i).left

def leg : (A.P i).site.left ⟶ (data d).glued := (data d).ι i

theorem leg_pb : IsPullback (d i j).p.left (d i j).q.left (leg d i) (leg d j) := by
  rw [← flip_p,Over.comp_left]
  exact IsPullback.of_isLimit ((data d).vPullbackConeIsLimit i j)

theorem cone_of {Y : Scheme.{0}} (leg : ∀ i, (A.P i).site.left ⟶ Y)
    (op : ∀ i, IsOpenImmersion (leg i))
    (pb : ∀ i j, IsPullback (d i j).p.left (d i j).q.left (leg i) (leg j))
    (cov : ∀ x : Y, ∃ i, x ∈ Set.range (leg i)) : Nonempty (Cone d) := by
  let W : Y.OpenCover := {
    I₀ := A.I, X i := (A.P i).site.left, f := leg
    mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨cov,op⟩ }
  let h := W.glueMorphisms (fun i => (A.P i).site.hom)
    (fun i j => by
      obtain ⟨l,a,b⟩ := (pb i j).exists_lift (pullback.fst (W.f i) (W.f j)) (pullback.snd _ _)
        pullback.condition
      rw [← a,← b,Category.assoc,Category.assoc,Over.w,Over.w])
  have w (i) : leg i ≫ h = _ := W.ι_glueMorphisms _ _ i
  exact ⟨{ B := base h, map i := Over.homMk (leg i) (w i)
           imm := op, pb := pb, covers := cov }⟩

theorem cone : Nonempty (Cone d) :=
  cone_of d (leg d) ((data d).ι_isOpenImmersion) (leg_pb d) (data d).ι_jointly_surjective

namespace Cone
attribute [instance] imm
variable {d} (C : Cone d)

def cover : Cover C.B where
  I := A.I
  obj i := (A.P i).site
  j := C.map
  covers := C.covers

instance : LocallyOfFiniteType C.B.hom := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  exact IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) C.cover.cover
    (fun i => by
      change LocallyOfFiniteType ((C.map i).left ≫ _)
      erw [Over.w]
      exact (A.P i).lft)

theorem compare (i j : A.I) (f : T ⟶ (A.P i).site) (g : T ⟶ (A.P j).site) :
    f ≫ C.map i = g ≫ C.map j ↔ pull f (A.P i).fam = pull g (A.P j).fam := by
  constructor
  · intro e
    obtain ⟨r,a,b⟩ := (C.pb i j).exists_lift _ _ (congrArg Over.Hom.left e)
    let l : T ⟶ (d i j).site := Over.homMk r (by
      rw [← Over.w (d i j).p, ← Category.assoc, a, Over.w])
    have ea : l ≫ (d i j).p = f := by ext : 1; exact a
    have eb : l ≫ (d i j).q = g := by ext : 1; exact b
    rw [← ea,← eb,pull_comp,pull_comp,(d i j).eqn]
  · intro e
    obtain ⟨l,rfl,rfl⟩ := (d i j).lift f g e
    ext : 1
    simp only [Over.comp_left, Category.assoc, (C.pb i j).w]

open Filter

theorem locally (f : T ⟶ C.B) (b : T.left) :
    ∀ᶠ n : Nbd T b in atTop, ∃ (i : A.I) (g : _), g ≫ C.map i = n.j ≫ f := by
  obtain ⟨i,hi⟩ := C.covers (f.left b)
  obtain ⟨m,hm⟩ := Nbd.small (f.left ⁻¹ᵁ (C.map i).left.opensRange) (x:=b) hi
  filter_upwards [eventually_ge_atTop m] with n hn
  exact ⟨i, openLift _ _ (by
    rintro _ ⟨x,rfl⟩
    exact hm (hn (Set.mem_range_self x)))⟩

theorem monic (s : Fam X C.B) (e : ∀ i, pull (C.map i) s = (A.P i).fam) : Monic s := by
  intro T f g h
  refine hom_ext _ _ fun b => ?_
  obtain ⟨n,⟨i,a,ea⟩,j,b',eb⟩ := ((C.locally f b).and (C.locally g b)).exists
  use n
  rw [← ea,← eb,C.compare,← e,← e,← pull_comp,← pull_comp,ea,eb,pull_comp,pull_comp,h]

theorem represents [IsProjective X.π] [IsIntegral (Fiber X)] (z : Point X) :
    ∃ s : Fam X C.B, ∀ {T : Base k} (x : Fam X T), ∃! f, pull f s = x := by
  obtain ⟨s,e⟩ := C.cover.glue z (fun i => (A.P i).fam) (fun i j f g => (C.compare i j f g).mp)
  change ∀ i, pull (C.map i) s = _ at e
  have m : Monic s := C.monic s e
  use s
  intro T x
  refine existsUnique_of_exists_of_unique (Monic.fit m z (fun b => ?_))
    (fun f g hf hg => m f g (hf.trans hg.symm))
  obtain ⟨i,n,f,h⟩ := A.covers x b
  exact ⟨n,f ≫ C.map i,by rw [pull_comp,e]; exact h⟩

end Cone

end Atlas

theorem represented [QC.CohFinite.{0}] [IsAlgClosed k]
    [ConnectedSpace X.X] [Smooth X.π] [IsProjective X.π] :
    Nonempty (ModuliSpace X) := by
  obtain ⟨z,E,⟨t⟩⟩ := seed (X:=X)
  let A := E.piece.atlas t
  have : IsIntegral (Fiber X) := fiber_integral
  let d : A.pairs := fun _ _ => (overlap z _ _).some
  obtain ⟨C⟩ := Atlas.cone d
  obtain ⟨s,h⟩ := C.represents z
  obtain ⟨L,rfl⟩ := rep s
  refine ⟨⟨C.B,L,?_, inferInstance⟩⟩
  intro T M
  obtain ⟨f,e,u⟩ := h (ofLine M)
  exact ⟨f, Fam.eq_iff.mp e.symm, fun g w => u g (Fam.eq_iff.mpr w).symm⟩

theorem atPt_fst (t : star k ⟶ T) : atPt X t ≫ fst X T = 𝟙 _ := pullback.lift_fst ..
theorem atPt_snd (t : star k ⟶ T) : atPt X t ≫ snd X T = X.π ≫ t.left := pullback.lift_snd ..

theorem atPt_comp (t : star k ⟶ T) (f : T ⟶ U) :
    atPt X (t ≫ f) = atPt X t ≫ act X f := by
  apply pullback.hom_ext
  · rw [atPt_fst,Category.assoc,act_fst,atPt_fst]
  · rw [atPt_snd,Category.assoc,act_snd,← Category.assoc (atPt ..),
      atPt_snd,Over.comp_left,Category.assoc]

namespace Fam
variable (X)

theorem fiber_eq {L M : (prod X (star k)).Line} :
    ofLine L = ofLine M ↔ L.Isomorphic M := by
  refine ⟨fun h => ?_,of_iso⟩
  obtain ⟨N,e⟩ := Fam.eq_iff.mp h
  rwa [single N,map_one,mul_one] at e

/-- k-fiber class. -/
def asPic : Fam X (star k) →+ Pic X :=
  (QuotientGroup.map _ _ (atPt X (𝟙 _)).lineMap (by
    rintro L ⟨N,e⟩
    rw [single N,map_one] at e
    obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp e.symm
    rw [mul_one]
    exact ⟨_,(Scheme.Hom.lineMap_principalLine _ _).symm⟩)).toAdditive

theorem asPic_def (L) :
    asPic X (ofLine L) = cl X ((atPt X (𝟙 _)).lineMap L) := rfl

theorem asPic_bijective : Function.Bijective (asPic X) := by
  constructor
  · intro a b h
    obtain ⟨L,rfl⟩ := rep a
    obtain ⟨M,rfl⟩ := rep b
    rw [asPic_def,asPic_def,cl_eq] at h
    have := h.pull (fst X (star k))
    rw [← line_comp,← line_comp,show fst X (star k) ≫ atPt X (𝟙 _) = 𝟙 _ by
      rw [← cancel_mono (fst X (star k)),Category.assoc,atPt_fst,
        Category.comp_id,Category.id_comp],line_id,line_id] at this
    exact of_iso this
  · intro a
    obtain ⟨L,rfl⟩ := cl_surjective X a
    exact ⟨ofLine ((fst X (star k)).lineMap L), by rw [asPic_def,← line_comp,atPt_fst,line_id]⟩

variable {X}
theorem asPic_pull (t : star k ⟶ T) (L : (prod X T).Line) :
    asPic X (pull t (ofLine L)) = cl X ((atPt X t).lineMap L) := by
  rw [pull_ofLine,asPic_def,← line_comp,← atPt_comp,Category.id_comp]

end Fam

namespace ModuliSpace

attribute [instance] lft

variable (S : ModuliSpace X)

theorem universal_rep (x : Fam X T) : ∃! f, pull f (ofLine S.universal) = x := by
  obtain ⟨L,rfl⟩ := rep x
  obtain ⟨f,e,u⟩ := S.represents L
  exact ⟨f,(Fam.eq_iff.mpr e).symm, fun g w => u g (Fam.eq_iff.mp w.symm)⟩

/-- Points over any base. -/
def classify : (T ⟶ S.P) ≃ Fam X T where
  toFun f := pull f (ofLine S.universal)
  invFun x := (S.universal_rep x).exists.choose
  left_inv _ := (S.universal_rep _).unique (S.universal_rep _).exists.choose_spec rfl
  right_inv _ := (S.universal_rep _).exists.choose_spec

theorem classify_comp (f : T ⟶ U) (g : U ⟶ S.P) :
    S.classify (f ≫ g) = pull f (S.classify g) := pull_comp f g (ofLine S.universal)

/-- k-points. -/
def points : (star k ⟶ S.P) ≃ Pic X :=
  S.classify.trans (Equiv.ofBijective _ (asPic_bijective X))

theorem points_asPic (f : star k ⟶ S.P) : S.points f = asPic X (S.classify f) := rfl

theorem points_cl (f : star k ⟶ S.P) : S.points f = cl X (member X S f) :=
  asPic_pull ..

theorem points_member (L : X.X.Line) : ∃! f, L.Isomorphic (member X S f) := by
  simp only [← cl_eq,← points_cl]
  obtain ⟨f,e⟩ := S.points.surjective (cl X L)
  exact ⟨f,e.symm,fun g h => S.points.injective (h.symm.trans e.symm)⟩

end ModuliSpace

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
