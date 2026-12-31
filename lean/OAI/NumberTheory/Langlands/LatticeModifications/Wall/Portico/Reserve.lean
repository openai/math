module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningAPI.Lining
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Shawm

/-!
# Deploying arrows on a Portico cover

Equivariance under offset actions is tested by the raw data and the
special-fiber action. Given equivariance, pulled vertical lines retain
their transport.

As in Offset we test action identities on reduced rings (in application:
perfect tests).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico

open AG Space _root_.CategoryTheory Shape Model

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {N : Precision S} {N' : Precision S'} {U : Space R.k}
  {M : Model O T} {M' : Model O' T'} {src : U ⟶ M.space} (P : Portico M M' src)
  {s : M.FlexLift N} {s' : M'.FlexLift N'}
  {A : R.Alg}

/-- Nominal arrow with prescribed actors. -/
def Honored (x y : U A) (a : S.Actor O.level A) (b : S'.Actor O'.level A) : Prop :=
  ∃ c, (M.gd.restrict src).Edge c x y ∧ c.val.actor = a ∧ (P.map.arr.app c).actor = b

/-- Only check `Honored` on restrictions to the special fiber. -/
def Reserved (x y : U A) (a : S.Actor O.level A) (b : S'.Actor O'.level A) : Prop :=
  ∀ {B} (f : A ⟶ B),
  M.flexBase.app (src.app (U.map f x)) = (0 : R.Coord B) →
  P.Honored (U.map f x) (U.map f y) (Actor.map f a) (Actor.map f b)


variable {x y : U A} {a : S.Actor O.level A} {b : S'.Actor O'.level A} {e : S.inputs A}

lemma conveys [IsReduced A] [LiningAPI R] (v : M'.Valid)
    (h : s.Edge e a (src.app x) (src.app y)) (r : P.Reserved x y a b)
    (d : S'.inputs A) (hb : b.Fits (T'.adjust N' (M.flexBase.app (src.app x)) d))
    (raw : hb.act (O'.base.app (M'.map.app (P.tgt.app x))) =
      O'.base.app (M'.map.app (P.tgt.app y))) :
    s'.Edge d b (P.tgt.app x) (P.tgt.app y) := by
  have hf : b.Fits (T'.adjust N' (M'.flexBase.app (P.tgt.app x)) d) := by rwa [P.base]
  let z := s'.lift _ d b hf
  have t : M'.flexBase.app z = M.flexBase.app (src.app x) := (s'.t ..).trans (P.base _)
  have sp {B} (f : A ⟶ B)
      (e : R.line.map f (M'.flexBase.app z) = (0 : R.Coord B)) :
      M'.space.map f z = M'.space.map f (P.tgt.app y) := by
    obtain ⟨c,hc,-,ha⟩ := r f (by rwa [src.naturality,M.flexBase.naturality,← t])
    have hx := hc.push P.map
    unfold z
    rw [s'.natural,s'.special]
    · exact (M'.act.act_congr ha.symm ((P.tgt.naturality ..).symm.trans hx.src.symm)).trans
        (hx.tgt.trans (P.tgt.naturality ..))
    · rwa [M'.flexBase.naturality,P.base,← t]
  refine ⟨hf,offset_ext v (LiningAPI.ext v.layer (Prod.ext (t.trans
    ((P.base y).trans h.t).symm) ?_) ?_) sp⟩
  · change O'.base.app (M'.map.app z) = _
    unfold z
    erw [s'.over,O'.base_lift]
    exact (Actor.Fits.act_congr _ (by rw [P.base])).trans raw
  · intro K f _ he
    rw [← M'.map.naturality,← M'.map.naturality,sp f he]


section Pennons
variable {L : VLine M.param} {L' : VLine M'.param}

lemma send {u v : M.space A} {B : R.Alg} {w z : M.space B}
    (f : A ⟶ B) (h : s.Edge e a u v)
    (i : M.space.map f u = w) (j : M.space.map f v = z) :
    s.Edge (S.inputs.map f e) (Actor.map f a) w z := i ▸ j ▸ h.map f

lemma watch (p : Pennon s L) {u v : M.space A} {B : R.Alg} {w z : M.space B}
    (f : A ⟶ B) (h : s.Edge e a u v)
    (i : M.space.map f u = w) (j : M.space.map f v = z) (ℓ) :
    L.line.val.sheaf.map f j (p.act h ℓ) = p.act (send f h i j) (L.line.val.sheaf.map f i ℓ) := by
  subst w z
  exact p.natural h f ℓ

lemma special (p : Pennon s L) {u v : M.space A} (h : s.Edge e a u v)
    (hu : M.flexBase.app u = (0 : R.Coord A))
    {c} (i : M.gd.Edge c u v) (hc : c.actor = a) : p.act h = L.line.sheaf.act i := by
  have : c = (⟨u,a,h.fits_sp hu⟩ : M.gd.arr A) := Reframe.Arrow.ext i.src hc
  subst c
  exact p.special h hu

variable (p : Pennon s L) (q : Pennon s' L')
  (g : ((EQC.pull (M.gd.restrictMap src)).obj L.line.sheaf ⟶
    (EQC.pull P.map).obj L'.line.sheaf))
  (hg : ∀ {A} (x : U A) hx hy,
    g.hom.app x (L.frame (src.app x) hx).vec = (L'.frame (P.tgt.app x) hy).vec)
include hg

private lemma at_point {d}
    (h : s.Edge e a (src.app x) (src.app y))
    (i : s'.Edge d b (P.tgt.app x) (P.tgt.app y))
    (k : IsUnit (M.param.val (src.app x)) ∨
      (M.flexBase.app (src.app x) = (0 : R.Coord A) ∧ P.Honored x y a b)) (ℓ) :
    g.hom.app y (p.act h ℓ) = q.act i (g.hom.app x ℓ) := by
  rcases k with hx | ⟨hx,c,hc,a',b'⟩
  · have hy : IsUnit (M.param.val (src.app y)) := by rwa [h.val]
    have hx' : IsUnit (M'.param.val (P.tgt.app x)) :=
      (congrArg IsUnit (congrArg (core.proj R.p A).hom (P.base x))).mpr hx
    have hy' : IsUnit (M'.param.val (P.tgt.app y)) := by rwa [i.val]
    erw [← (L.frame _ hx).coeff_smul_vec ℓ,map_smul,g.hom.app_smul,g.hom.app_smul,
      map_smul (q.act i),
      p.frame h hx hy,hg x hx hx',hg y hy hy',q.frame i hx' hy']
    rfl
  · rw [special p h hx (hc.push (M.gd.restrictMap src)) a',
      special q i ((P.base x).trans hx) (hc.push P.map) b']
    exact g.app_act hc _


/-- A comparison of vertical lines on the cover is still equivariant after deployment. -/
lemma carried [IsReduced A] {d}
    (h : s.Edge e a (src.app x) (src.app y))
    (i : s'.Edge d b (P.tgt.app x) (P.tgt.app y))
    (r : P.Reserved x y a b) (ℓ) :
    g.hom.app y (p.act h ℓ) = q.act i (g.hom.app x ℓ) := by
  refine Pennon.ext_field (L'.line.isLine.isBundle.pull P.tgt) ?_
  intro K _ _ f
  refine (g.hom.naturality f rfl (p.act h ℓ)).symm.trans ?_
  let hp := send f h (src.naturality ..).symm (src.naturality ..).symm
  let iq := send f i (P.tgt.naturality ..).symm (P.tgt.naturality ..).symm
  have lh := watch p f h (src.naturality ..).symm (src.naturality ..).symm ℓ
  have rh := watch q f i (P.tgt.naturality ..).symm (P.tgt.naturality ..).symm (g.hom.app x ℓ)
  refine (congrArg (g.hom.app (U.map f y)) lh).trans ((at_point P p q g hg hp iq ?_ _).trans
    ((congrArg (q.act iq) (g.hom.naturality f (x := x) rfl ℓ)).trans rh.symm))
  · by_cases e : M.param.val (src.app (U.map f x)) = 0
    · have hx : M.flexBase.app (src.app (U.map f x)) = (0 : R.Coord (.of R.k K)) :=
        Rattle.proj_injective_domain _ (e.trans (map_zero (core.proj _ _).hom).symm)
      exact .inr ⟨hx,r _ hx⟩
    · exact .inl ((isUnit_iff_ne_zero (G₀ := K)).mpr e)

end Pennons
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico

