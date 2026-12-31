module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Shawm
import OAI.NumberTheory.Langlands.AG.Dense

/-!
# Offset-action linearization for vertical divisors
Vertical fees live on the model of the nominal tags. Here we consider
their actual deployment for the allowed tags, with any offsets, on the
same model with reframing via the offset action. `Pennon` means linearized
action on the same line with the same restriction over the special fiber.
In `Wall.Cloth` we show it is automatic in use.

Cocycle follows on reduced rings (we use perfect tests) since it holds
both on the special fiber and away.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {N : Precision S}
  {M : Model O T} {A B : R.Alg}

namespace FlexLift

structure Edge (s : M.FlexLift N) (e : S.inputs A) (a : S.Actor O.level A)
    (x y : M.space A) : Prop where
  fits : a.Fits (T.adjust N (M.flexBase.app x) e)
  ends : s.lift x e a fits = y

namespace Edge
variable {s : M.FlexLift N} {e : S.inputs A} {a : S.Actor O.level A} {x y : M.space A}

lemma t (h : s.Edge e a x y) : M.flexBase.app y = M.flexBase.app x := by
  rw [← h.ends,FlexLift.t]

lemma val (h : s.Edge e a x y) : M.param.val y = M.param.val x :=
  congrArg (core.proj R.p A).hom h.t

lemma map (h : s.Edge e a x y) (f : A ⟶ B) :
    s.Edge (S.inputs.map f e) (Actor.map f a) (M.space.map f x) (M.space.map f y) :=
  ⟨by erw [M.flexBase.naturality,← T.map_adjust]; exact h.fits.map _,
    (s.natural f x e a h.fits).symm.trans (congrArg _ h.ends)⟩

lemma comp {z} {b} [IsReduced A] (v : M.Valid) (h : s.Edge e a x y)
    (i : s.Edge e b y z) : s.Edge e (b*a) x z := by
  obtain ⟨ha,rfl⟩ := h
  have hb : b.Fits (T.adjust N (M.flexBase.app x) e) := by
    have := i.fits
    rwa [s.t] at this
  exact ⟨hb.mul ha,(s.mul x e v _ _ hb ha).trans i.ends⟩

lemma fits_sp (h : s.Edge e a x y) (hx : M.flexBase.app x = (0 : R.Coord A)) :
    a.Fits (M.input.app x) := by
  rw [input_eq,hx,T.input_zero]
  have := h.fits
  rwa [hx,T.adjust_at_zero] at this

lemma special (h : s.Edge e a x y) (hx : M.flexBase.app x = (0 : R.Coord A)) :
    M.gd.Edge ⟨x,a,h.fits_sp hx⟩ x y :=
  ⟨rfl,(s.special x e a h.fits hx).symm.trans h.ends⟩

end Edge
end FlexLift

structure Pennon (s : M.FlexLift N) (L : VLine M.param) where
  act {A : _} {x y : M.space A} {e a} (h : s.Edge e a x y) :
    L.line.val.sheaf.obj x →ₗ[A] L.line.val.sheaf.obj y
  bij {A : _} {x y : M.space A} {e a} (h : s.Edge e a x y) : Function.Bijective (act h)
  natural {A B : _} {x y : M.space A} {e a} (h : s.Edge e a x y) (f : A ⟶ B) (u) :
    L.line.val.sheaf.map f rfl (act h u) = act (h.map f) (L.line.val.sheaf.map f rfl u)
  frame {A : _} {x y : M.space A} {e a} (h : s.Edge e a x y) (hx hy) :
    act h (L.frame x hx).vec = (L.frame y hy).vec
  special {A : _} {x y : M.space A} {e a} (h : s.Edge e a x y) (hx) :
    act h = L.line.sheaf.act (h.special hx)

namespace Pennon

variable {s : M.FlexLift N} {L : VLine M.param} (P : Pennon s L)

lemma ext_field [IsReduced A] {X : Space R.k} {E : QC X} (h : E.IsBundle)
    {x : X A} {u v : E.obj x}
    (e : ∀ {K : Type} [Field K] [Algebra R.k K] (f : A ⟶ CommAlgCat.of R.k K),
      E.map f rfl u = E.map f rfl v) : u = v := by
  let z : ((QC.pull (ofPoint x)).obj E).Sec := {
    eval f := E.map f rfl (u-v)
    naturality := by
      rintro _ _ f _ g rfl
      exact E.map_map .. }
  have zz (p) : p ∈ z.zeroSet := by
    induction p using Pt.inductionField with
    | point K f =>
      rw [z.zeroSet_field]
      exact (QC.map_sub' ..).trans (sub_eq_zero.mpr (e f))
  have a : E.map (𝟙 _) rfl (u-v) = 0 :=
    z.eval_zero_of_fiber (h.pull _) (𝟙 _) (fun _ => zz _)
  apply sub_eq_zero.mp
  rw [← E.map_id x (u-v)]
  suffices ∀ (y) (h : X.map (𝟙 _) x = y), E.map (𝟙 _) h (u-v) = 0 from this ..
  rintro _ rfl
  exact a

private lemma cycle_field {K : Type} [Field K] [Algebra R.k K]
    {x y z : M.space (CommAlgCat.of R.k K)} {e a b c}
    (h : s.Edge e a x y) (i : s.Edge e b y z) (j : s.Edge e c x z)
    (eq : c = b * a) (u) :
    P.act i (P.act h u) = P.act j u := by
  by_cases g : M.param.val x = 0
  · have hx : M.flexBase.app x = (0 : R.Coord (CommAlgCat.of R.k K)) :=
      Rattle.proj_injective_domain _ (g.trans (map_zero (core.proj _ _).hom).symm)
    rw [P.special h hx,P.special i (h.t.trans hx),P.special j hx]
    apply L.line.sheaf.act_act
    exact Reframe.Arrow.ext rfl eq.symm
  · have hx : IsUnit (M.param.val x) := (isUnit_iff_ne_zero (G₀ := K)).mpr g
    have hy : IsUnit (M.param.val y) := by rwa [h.val]
    have hz : IsUnit (M.param.val z) := by rwa [j.val]
    rw [← (L.frame x hx).coeff_smul_vec u,map_smul,map_smul,map_smul,
      P.frame h hx hy,P.frame i hy hz,P.frame j hx hz]

lemma comp [IsReduced A]
    {x y z : M.space A} {e a b c}
    (h : s.Edge e a x y) (i : s.Edge e b y z) (j : s.Edge e c x z)
    (eq : c = b * a) (u) :
    P.act i (P.act h u) = P.act j u := by
  refine ext_field L.line.isLine.isBundle ?_
  intro K _ _ f
  rw [P.natural,P.natural,P.natural]
  apply P.cycle_field
  rw [eq,map_mul]

lemma one [IsReduced A] {x : M.space A} {e} (h : s.Edge e 1 x x) (u) :
    P.act h u = u :=
  (P.bij h).1 (P.comp h h h (one_mul _).symm u)

end Pennon
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
