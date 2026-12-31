module

public import OAI.NumberTheory.Langlands.Hyper.Post
public import OAI.NumberTheory.Langlands.Hyper.Acyclic
import OAI.NumberTheory.Langlands.Hyper.H.Zero
import OAI.NumberTheory.Langlands.Hyper.Grade.Projection

/-!
# Quasi-isomorphisms of coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {A : Sys k C}


variable {V W : Coeff k C} {L : Sys k C} {i : ℤ}

namespace Cycle

/-- Isomorphism on (local) cohomology, allowing arbitrary shift.
Conditions written on total cycles; finite homogeneous decompositions
in our module convention. -/
structure Quasi (J : GrothendieckTopology C) (f : Cycle V W i) : Prop where
  mono {X} (x y) : (V.dg X).d x = 0 → f.app X x = (W.dg X).d y →
    Loc J fun Y u => ∃ z, (V.dg Y).d z = V.res u x
  epi {X} (y) : (W.dg X).d y = 0 →
    Loc J fun Y u => ∃ x z, (V.dg Y).d x = 0 ∧ f.app Y x - (W.dg Y).d z = W.res u y

lemma Quasi.acyclic {f : Cycle V W 0} (h : f.Quasi J) : Acyclic J f.fiber := by
  rintro X ⟨x,y⟩ d
  rw [fiber_d] at d
  change ((V.dg X).d x, f.app X x - (W.dg X).d y) = (0,0) at d
  obtain ⟨dx,e⟩ := Prod.mk.inj d
  rw [sub_eq_zero] at e
  refine (h.mono x y dx e).bind ?_
  rintro Y u ⟨x',dx'⟩
  refine (h.epi (W.res u y - f.app Y x') ?_).mono ?_
  · rw [map_sub,W.d_res, f.comm,dx', ← f.natural,e,sub_self]
  rintro Z v ⟨a,b,da,db⟩
  refine ⟨(a + V.res v x',b), ?_⟩
  rw [fiber_d]
  refine Prod.ext ?_ ?_
  · change (V.dg Z).d (a + V.res v x') = V.res (v ≫ u) x
    rw [map_add,V.d_res,dx',da,zero_add,V.res_comp]
  · change f.app Z (a + V.res v x') - _ = W.res (v ≫ u) y
    rw [map_add,← f.natural,add_sub_right_comm,db,map_sub,sub_add_cancel,W.res_comp]

variable {f : Cycle V W 0}

/-- Homotopy pullback lifts roofs. -/
private lemma lift_roof (h : f.Quasi J) (R : Res J L)
    (g : Cycle R.toCoeff W 0) :
    ∃ S : Res J L, ∃ a : S.Map R, ∃ x : Cycle S.toCoeff V 0, (f.pre x - g.pre a.hom).Null := by
  let p : Cycle (V.prod R.toCoeff) W 0 :=
    f.pre (V.fst _) - g.pre (V.snd _)
  let t : Cycle p.fiber R.toCoeff 0 := (V.snd _).pre p.fiberFst
  let x : Cycle p.fiber V 0 := (V.fst _).pre p.fiberFst
  have hg : ∀ X a b c, (p.fiber.dg X).d ((a,b),c) =
      (((V.dg X).d a, (R.dg X).d b),f.app X a - g.app X b - (W.dg X).d c) :=
    fun _ _ _ _ => rfl
  let S : Res J L := {
    toCoeff := p.fiber
    ε := R.ε.pre t
    surj := by
      intro X v
      refine (R.surj v).bind ?_
      rintro Y u ⟨b,db,hb⟩
      refine (h.epi (g.app Y b) (by rw [g.comm,db,map_zero])).mono ?_
      rintro Z w ⟨a,c,da,dc⟩
      refine ⟨((a,R.res w b),c),?_,?_⟩
      · rw [hg,da,R.d_res,db,map_zero, sub_right_comm,dc,g.natural,sub_self]; rfl
      · change R.ε.app _ (R.res _ _) = _
        rw [← R.ε.natural,hb,L.res_comp]
    acyclic := by
      rintro X ⟨⟨a,b⟩,c⟩ d hb
      rw [hg] at d
      obtain ⟨dab,dc⟩ := Prod.mk.inj d
      obtain ⟨da,db⟩ := Prod.mk.inj dab
      refine (R.acyclic b db hb).bind ?_
      rintro Y u ⟨b',db'⟩
      refine (h.acyclic (V.res u a, W.res u c + g.app Y b') ?_).mono ?_
      · rw [fiber_d,V.d_res,da,map_zero,map_add,W.d_res,g.comm,db',← g.natural,
          ← f.natural,← map_add, ← map_sub]
        have : f.app _ a - ((W.dg _).d c + g.app _ b) = 0 := by
          rw [add_comm, ← sub_sub]
          exact dc
        rw [this,map_zero]
        rfl
      rintro Z v ⟨⟨z,w⟩,dzw⟩
      rw [fiber_d] at dzw
      change _ = (V.res v (V.res u a), W.res v (W.res u c + g.app Y b')) at dzw
      obtain ⟨dz,dw⟩ := Prod.mk.inj dzw
      refine ⟨((z,R.res v b'),w),?_⟩
      rw [hg,R.d_res,db',dz, sub_right_comm,dw,map_add,g.natural,add_sub_cancel_right,
        ← V.res_comp,← R.res_comp,← W.res_comp]; rfl
  }
  exact ⟨S,⟨t,fun _ _ => rfl⟩,x,p.fiber_null⟩

variable [CharZero k]

private lemma degree_zero_surj (h : f.Quasi J)
    {y : H J L W} (hy : (H.gr J L W).Homog 0 y) : ∃ x, H.post f x = y := by
  obtain ⟨R,g,rfl⟩ := H.exists_roof hy
  obtain ⟨S,a,x,hx⟩ := lift_roof h R g
  refine ⟨H.roof S x,?_⟩
  rw [H.post_roof, ← H.roof_refine a]
  exact sub_eq_zero.mp ((map_sub ..).symm.trans hx.roof_zero)

private lemma degree_zero_inj (h : f.Quasi J)
    {x : H J L V} (hx : (H.gr J L V).Homog 0 x) (e : H.post f x = 0) : x = 0 := by
  obtain ⟨R,g,rfl⟩ := H.exists_roof hx
  rw [H.post_roof,H.roof_eq_zero] at e
  obtain ⟨S,a,ha⟩ := e
  change (f.comp (g.pre a.hom)).Null at ha
  obtain ⟨j,hj⟩ := ha.lift
  have hp : g.pre a.hom = f.fiberFst.comp j :=
    Cycle.ext fun _ _ => (hj ..).symm
  rw [← H.roof_refine a,hp]
  refine (H.post_roof f.fiberFst S j).symm.trans ?_
  rw [h.acyclic.eq_zero (H.roof S j),map_zero]

omit [CharZero k] in
private lemma up_injective (V : Coeff k C) (j : ℤ) :
    Function.Injective (H.post (J := J) (L := L) (V.up j)) :=
  Function.LeftInverse.injective (g := H.post (V.down j)) (fun x => by
    rw [H.post_post, H.post_congr (g := Cycle.id V) (neg_add_cancel _) (fun _ _ => rfl), H.post_id])

omit [CharZero k] in
private lemma up_surjective (V : Coeff k C) (j : ℤ) :
    Function.Surjective (H.post (J := J) (L := L) (V.up j)) :=
  fun x => ⟨H.post (V.down j) x, by
    rw [H.post_post, H.post_congr (g := Cycle.id _) (add_neg_cancel _) (fun _ _ => rfl), H.post_id]⟩

omit [CharZero k] in
private lemma square {g : Cycle V W i} (h : g.Quasi J) (a b : ℤ) (e : a = b+i) :
    ∃ f : Cycle (V.raise a) (W.raise b) 0, f.Quasi J ∧
      ∀ x : H J L V, H.post f (H.post (V.up a) x) = H.post (W.up b) (H.post g x) := by
  exact ⟨(((W.up b).comp g).comp (V.down a)).cast (by rw [← e, add_neg_cancel]),
    ⟨h.mono,h.epi⟩,fun x => by
      rw [H.post_post,H.post_post]
      exact LinearMap.congr_fun (H.post_congr ((zero_add a).trans e) (fun _ _ => rfl)) x⟩

theorem Quasi.bijective {g : Cycle V W i} (h : g.Quasi J) :
    Function.Bijective (H.post (J := J) (L := L) g) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr (fun x e => (H.gr J L V).proj_ext ?_)
    intro j
    rw [map_zero]
    obtain ⟨f,hf,hs⟩ := square (L := L) h (-j) (-j-i) (by rw [sub_add_cancel])
    apply up_injective V (-j)
    rw [map_zero]
    have hx := (H.degree_post (V.up (-j))).homog ((H.gr J L V).homog_proj j x)
    rw [add_neg_cancel] at hx
    refine degree_zero_inj hf hx ?_
    rw [hs, ← (H.degree_post g).proj,e,map_zero,map_zero]
  · intro y
    induction y using (H.gr J L W).induction with
    | homog j y hy =>
      obtain ⟨f,hf,hs⟩ := square (L := L) h (-j+i) (-j) rfl
      have hy' := (H.degree_post (W.up (-j))).homog hy
      rw [add_neg_cancel] at hy'
      obtain ⟨x,e⟩ := degree_zero_surj hf hy'
      obtain ⟨v,rfl⟩ := up_surjective _ _ x
      exact ⟨v,up_injective W (-j) ((hs _).symm.trans e)⟩
    | add _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨x+y,map_add _ _ _⟩

end Cycle
end OAI.NumberTheory.Langlands.Hyper
