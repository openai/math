module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Overfly
public import OAI.NumberTheory.Langlands.AG.VDivBare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon.Unfurl
import OAI.NumberTheory.Langlands.AG.QC.DenseTest

/-!
# Deploying a bare refinement pull

When permissions refine (here phrased by existence of an alignment),
even an isomorphism of bare vertical lines across a model map is
equivariant in deployment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T T' : Trait S}
  {M : Model O T} {X : Model P T'} {N N' : Precision S}
  {A : R.Alg} {u : M.Map X}
  {L : VLine M.param} {K : VLine X.param}
  {s : M.FlexLift N} {r : X.FlexLift N'}

namespace Pennon

variable (P₀ : Pennon s L)

private lemma wave {x y : M.space A} {e a} (h : s.Edge e a x y)
    {B} (f : A ⟶ B) {u v d b} (i : s.Edge d b u v)
    (hx : M.space.map f x = u) (hy : M.space.map f y = v)
    (hd : S.inputs.map f e = d) (hb : Actor.map f a = b) (l) :
    P₀.act i (L.line.val.sheaf.map f hx l) =
      L.line.val.sheaf.map f hy (P₀.act h l) := by
  subst u v d b
  exact (P₀.natural h f l).symm

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Stream

def sends :
    (QC.pull (start M N)).obj L.line.val.sheaf ⟶ (QC.pull (finish s)).obj L.line.val.sheaf where
  app x := P₀.act (edge s x)
  app_add _ := map_add _
  app_smul _ := map_smul _
  naturality := by
    rintro _ _ x _ f rfl
    exact wave _ _ _ _ _ _ rfl rfl

def sendsAlong [LandAPI S] [ChartedAPI R.k] (Q : Pennon r K)
    (s : M.FlexLift N) (p : u.Pairing N N') (v : M.Valid) (w : X.Valid) :
    (QC.pull (start M N ≫ u.map)).obj K.line.val.sheaf ⟶
      (QC.pull (finish s ≫ u.map)).obj K.line.val.sheaf where
  app x := Q.act (p.jumps s r v w x)
  app_add _ := map_add _
  app_smul _ := map_smul _
  naturality := by
    rintro _ _ x _ f rfl
    exact wave _ _ _ _ _ _ (p.second.naturality ..).symm (Actor.lower_map ..).symm

end Pennon

namespace Map

structure BareIso (u : M.Map X) (L : VLine M.param) (K : VLine X.param) where
  g : L.line.val.sheaf ≅ (QC.pull u.map).obj K.line.val.sheaf
  frame {A : _} (x : M.space A) hx :
    g.hom.app x (L.frame _ hx).vec = (K.frame _ (u.far x hx)).vec

lemma bareIso (h : VDiv.bare L.div = VDiv.barePull u.far K.div) :
    Nonempty (BareIso u L K) := by
  erw [VDiv.bare, VDiv.barePull, VDiv.barePull, VDiv.pull_div, VDiv.pull_div] at h
  obtain ⟨i,e⟩ := (VLine.div_eq_iff ..).mp h
  exact ⟨⟨(EQC.forget _).mapIso i, @e⟩⟩

lemma bareIso_fee (u : M.Map X)
    (b : Function.Surjective (VDiv.bare (t := M.param)))
    (j : Function.Injective (VDivR.bare (t := M.param)))
    (f : VDivR X.param →ₗ[ℝ] VDivR M.param)
    (eq : ∀ d, VDivR.bare (f d) = VDivR.barePull u.far d) (K : VLine X.param) :
    ∃ L, Nonempty (BareIso u L K) ∧ RealCoeff.of L.div = f (RealCoeff.of K.div) := by
  obtain ⟨d,e⟩ := b (VDiv.barePull u.far K.div)
  induction d with
  | div L =>
    refine ⟨L,bareIso e,j ?_⟩
    rw [VDivR.bare_of,eq,VDivR.barePull_of,e]

namespace BareIso

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Stream

variable (c : BareIso u L K) (P₀ : Pennon s L) (Q : Pennon r K)

private lemma unit {x y : M.space A} {e a d b} (h : s.Edge e a x y)
    (i : r.Edge d b (u.map.app x) (u.map.app y)) (hx : IsUnit (M.param.val x)) (l) :
    c.g.hom.app y (P₀.act h l) = Q.act i (c.g.hom.app x l) := by
  have hy : IsUnit (M.param.val y) := by rwa [h.val]
  erw [← (L.frame _ hx).coeff_smul_vec l,map_smul,c.g.hom.app_smul,
    c.g.hom.app_smul,map_smul (Q.act i), P₀.frame _ hx hy,c.frame,c.frame,
    Q.frame _ _ (u.far y hy)]
  rfl

end BareIso

variable [LandAPI S] [ChartedAPI R.k] (v : M.Valid) (w : X.Valid)
include v w

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Stream

lemma BareIso.comm (c : BareIso u L K) (P₀ : Pennon s L) (Q : Pennon r K)
    (p : u.Pairing N N') :
    P₀.sends ≫ (QC.pull (finish s)).map c.g.hom =
      (QC.pull (start M N)).map c.g.hom ≫ Q.sendsAlong s p v w := by
  refine QC.hom_ext_dense (deep v).1 ((K.line.isLine.isBundle.pull u.map).pull (finish s))
    ((deep v).2.mono ?_)
  intro t
  induction t using Pt.inductionField with
  | point D x =>
    rw [Set.mem_preimage,ptMap_point,Pairing.field_generic]
    exact fun h => ⟨_,x,⊥,rfl,c.unit P₀ Q _ _ h⟩

variable [IsReduced A] {x y : M.space A} {e d : S.inputs A} {a : S.Actor O.level A}

lemma rides (refine_ : Nonempty (u.Pairing N N'))
    (h : s.Edge e a x y)
    (eq : T.adjust N (M.flexBase.app x) e =
      T'.adjust N' (X.flexBase.app (u.map.app x)) d) :
    r.Edge d (Actor.lower u.layer.le a) (u.map.app x) (u.map.app y) := by
  obtain ⟨p⟩ := refine_
  obtain ⟨hx,rfl⟩ := h
  exact Pennon.variable_offset w r ((p.agrees ⟨(x,e),a,hx⟩).symm.trans eq)
    (p.jumps s r v w ⟨(x,e),a,hx⟩)

lemma BareIso.rides (c : BareIso u L K) (P₀ : Pennon s L) (Q : Pennon r K)
    (refine_ : Nonempty (u.Pairing N N'))
    (h : s.Edge e a x y)
    (i : r.Edge d (Actor.lower u.layer.le a) (u.map.app x) (u.map.app y)) (l) :
    c.g.hom.app y (P₀.act h l) = Q.act i (c.g.hom.app x l) := by
  obtain ⟨p⟩ := refine_
  obtain ⟨hx,rfl⟩ := h
  rw [Pennon.twin i Q Q (p.jumps s r v w ⟨(x,e),a,hx⟩)]
  exact congrArg (fun g => g.app ⟨(x,e),a,hx⟩ l) (BareIso.comm v w c P₀ Q p)

end Map
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Map

open _root_.CategoryTheory AG Space Shape _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Stream Polynomial

variable {R : Roster} {S : Shape R} {O P : Layer S} {T T' : Trait S}
  {M : Model O T} {Y : Model P T'} {N N' : Precision S}

private lemma aeval_power {A : R.Alg} (t : R.Coord A) (p : R.k[X]) (n) :
    aeval t (Precision.power p n) = Precision.power (aeval t p) n := by
  cases n <;> simp [Precision.power]

private def output (a b : S.Panel → R.k[X]) : R.line ×ₛ S.inputs ⟶ S.inputs where
  app {A} x j :=
    aeval (show R.Coord A from x.1) (a j) + aeval (show R.Coord A from x.1) (b j) * x.2 j
  naturality {A} _ f x := by
    funext j
    let g := (core.map R.p f).hom
    change aeval (g x.1) _ + aeval (g x.1) _ * g (x.2 j) = g _
    erw [aeval_algHom_apply,aeval_algHom_apply, map_add, map_mul]

lemma permission (u : M.Map Y) (e : ℕ+) (he : u.layer.e = e)
    (h : ∀ j, Precision.power (X ^ (e : ℕ)) (N' j) ∣ T.q j - (T'.pow e).q j)
    (k : ∀ j, Precision.power ((X : R.k[X]) ^ (e : ℕ)) (N' j) ∣ Precision.power X (N j)) :
    Nonempty (u.Pairing N N') := by
  choose a ha using h
  choose b hb using k

  refine ⟨⟨prod.lift (start M N ≫ M.flexBase) (error M N) ≫ output a b,?_⟩⟩
  intro A x
  rw [u.travel,he]
  funext j
  let t : R.Coord A := M.flexBase.app x.src.1
  let v := x.src.2 j
  change T.eval t j + Precision.power t (N j) * v =
    T'.eval (t ^ (e : ℕ)) j + Precision.power (t ^ (e : ℕ)) (N' j) *
      (aeval t (a j) + aeval t (b j) * v)
  rw [← T'.eval_pow]
  have ea := congrArg (aeval t) (ha j)
  have eb := congrArg (aeval t) (hb j)
  simp only [map_sub,map_mul,aeval_power,map_pow,aeval_X] at ea eb
  rw [eb,mul_assoc,mul_add,← add_assoc]
  exact congrArg (· + _) ((sub_eq_iff_eq_add'.mp ea))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Map
