module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wheel
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-!
Crossing raised wheel.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Reframe.Equivariant
open Shape
variable {R : Roster} {S : Shape R} {X Y : Space R.k}
variable {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs} {l : ℕ∞}
variable {P : Reframe l q} {Q : Reframe l r} {f : X ⟶ Y}

def turnstile (e : P.Equivariant Q f) : Q.gd.Action f where
  act a x h := P.act a.actor x (by
    change a.src = _ at h
    rw [← e.inputs, ← h]
    exact a.fits)
  app_act a x h := (e.act ..).trans (Q.act_congr rfl h.symm)
  act_map _ _ _ _ := (P.map_act ..).symm
  act_id _ _ _ := P.act_one _
  act_comp a b x h hx := (P.act_mul _ _ _ (by
    change a.src = _ at hx
    rw [← e.inputs, ← hx]
    exact Q.fits_left h) _)

end Reframe.Equivariant

namespace Shape
open Filter
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartDimAPI R.k] [CourtyardAPI R.k] [S.Tidy] [S.River]

variable [S.Hall] [OrbitLow R.p R.k R.n R.E] [SceneAPI R.k]
variable {l : ℕ} [NeZero l]

section
open Race
variable {X : Space R.k} {q : X ⟶ S.inputs} {P : Reframe l q} {f : X ⟶ S.atlas l}
variable (e : P.Equivariant (S.atlasAct l) f)
variable (c : Charted X) (d : DimLE X (S.overhead l)) [IrreducibleSpace X.Pt]
variable (x x' : X (baseAlg R.k)) (y y' : S.atlas ⊤ (baseAlg R.k))
variable (hy : (S.forget le_top).app y = f.app x)
variable (hy' : (S.forget le_top).app y' = f.app x')
include c d hy hy'

lemma rally {m : ℕ} (g : (l : ℕ∞) ≤ m) :
    ∃ a, ∃ h : Actor.Fits a 0,
      (S.forget (m:=m) le_top).app (h.act y) = (S.forget le_top).app y' ∧
      P.act (Actor.lower le_top a) x (by rw [← e.inputs]; exact h.lower _) = x' := by
  have : NeZero m := ⟨by exact_mod_cast ((show 0 < (l : ℕ∞) by exact_mod_cast NeZero.pos l).trans_le g).ne'⟩
  let Q := e.turnstile.pull (S.forgetMap g)
  have b := (River.forget (S:=S) g).base (pb.isPullback f _).flip
  let Z := pb f (S.forget g)
  let z : Z (baseAlg R.k) := ⟨(x,(S.forget le_top).app y), hy.symm.trans (forget_forget ..).symm⟩
  let z' : Z (baseAlg R.k) := ⟨(x',(S.forget le_top).app y'), hy'.symm.trans (forget_forget ..).symm⟩
  have : IrreducibleSpace Z.Pt := (irreducibleSpace_def _).mpr
    ⟨⟨ratPt z, Set.mem_univ _⟩, b.breeze.preimage PreirreducibleSpace.isPreirreducible_univ⟩
  obtain ⟨⟨⟨a,u⟩,hx⟩,hs,ht⟩ := S.wheel (b.charted c) ((b.dim c (by omega)).mpr d)
    ((Reframe.fresh (S.atlasAct m)).action Q) Q.cart z z'
  change u = z at hs
  subst u
  change Q.act a z hx = z' at ht
  have ha := congrArg (fun w => w.val.1) ht
  have hu : (S.gd m).tgt.app a = (S.forget le_top).app y' := congrArg (fun w => w.val.2) ht
  obtain ⟨r,w,aw⟩ := arrow_surj (by exact_mod_cast NeZero.pos m) a
  have eq : Actor.lower le_top (token ⊤ r) = a.actor := by rw [← aw,lower_token]; rfl
  refine ⟨_,r.fits ⊤,?_,?_⟩
  · rw [Actor.Fits.forget_act]
    refine Eq.trans ?_ hu
    exact (S.atlasAct m).act_congr (k:=a.fits) eq
      (show (S.forget le_top).app y = a.src from hx.symm)
  · have k : (Actor.lower g a.actor).Fits (q.app x) := by
      rw [← e.inputs]
      exact a.fits.lower _
    change P.act _ x k = x' at ha
    refine Eq.trans ?_ ha
    apply P.act_congr _ rfl
    exact (Actor.lower_lower _ le_top g).symm.trans (congrArg (Actor.lower g) eq)

variable [ClosedMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [BasicMarkAPI R.p R.k R.n R.E]

variable [S.OrbitLaw]

lemma orbit_round :
    ∃ a, ∃ h : Actor.Fits a 0,
      h.act y = y' ∧ P.act (Actor.lower le_top a) x (by rw [← e.inputs]; exact h.lower _) = x' := by
  obtain ⟨b,rfl⟩ := S.wheel_badge c d ((Reframe.fresh (S.atlasAct l)).action e.turnstile)
    e.turnstile.cart x y hy
  obtain ⟨m,r⟩ := OrbitLaw.align b l
  obtain ⟨a,h,w,t⟩ := S.rally e c d x x' b.data y' hy hy' (m:=max l m)
    (by exact_mod_cast le_max_left l m)
  have g : (S.forget (m:=m) le_top).app (h.act b.data) = (S.forget le_top).app y' := by
    have n : (m:ℕ∞) ≤ (max l m : ℕ) := by exact_mod_cast le_max_right l m
    rw [← forget_forget _ le_top n,w,forget_forget]
  have triv (w : S.Actor ⊤ (baseAlg R.k)) (r : w.Fits 0) (hw : w = 1)
      (x : S.atlas ⊤ (baseAlg R.k)) : r.act x = x := by subst w; exact Actor.Fits.act_one 0 x
  obtain ⟨p,k,q,s⟩ := r (h.inv.act y') (by
    rw [Actor.Fits.forget_act,← g, ← Actor.Fits.forget_act h.inv, ← Actor.Fits.act_mul]
    rw [triv _ _ (inv_mul_cancel _)]
    rfl)
  refine ⟨_, h.mul k, ?_, ?_⟩
  · rw [Actor.Fits.act_mul h k,q,← Actor.Fits.act_mul]
    exact triv _ _ (mul_inv_cancel _) y'
  · refine Eq.trans ?_ t
    apply P.act_congr _ rfl
    rw [map_mul,s,mul_one]

end

variable [ClosedMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [BasicMarkAPI R.p R.k R.n R.E]

theorem crossingLaw [S.OrbitLaw] : S.CrossingLaw := by
  constructor
  intro l _ X c d _ q P f e
  exact fun x x' y y' hy hy' => S.orbit_round e c d x x' y y' hy hy'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
