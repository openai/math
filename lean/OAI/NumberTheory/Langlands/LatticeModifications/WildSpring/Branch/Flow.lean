module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Pipe.PipeFee
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-!
# Sufficient agreement of fees under ramification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

variable {T U V : Trait S} {d : Trickle b O}
  {X : Model O T} {Y : Model O U} {Z : Model O V}
  {D : VDivR X.param} {E : VDivR Y.param} {F : VDivR Z.param}

def Buff (D : VDivR X.param) (w : S.Panel → ℝ) : Prop :=
  X.special.hrz w - X.cl D ∈ X.special.gd.weak

lemma Buff.pull {f : O.Map O} {w} (m : Special.Map f Y.special X.special)
    (he : EPicR.pull m.gdMap (X.cl D) = Y.cl E) (h : Buff D w) : Buff E w := by
  have eq : EPicR.pull m.gdMap (X.special.hrz w) = Y.special.hrz w := by
    by_cases n : (1:ℕ∞) ≤ O.level
    · exact m.pull_hrz n w
    simp [Special.hrz,n]
  rw [Buff,← eq,← he,← map_sub]
  exact GD.weak_pull m.gdMap h

structure Flows (d : Trickle b O) (D : VDivR X.param) (E : VDivR Y.param) : Prop where
  weak {w} : Buff D w → Buff E w
  turn (C : ValEnv R.k) (y : Y.space C.R) (hc : b.Clear (Y.flexBase.app y)) (hy : Y.param.val y ≠ 0) :
    ∃ (x : X.space C.R) (hx : X.param.val x ≠ 0), X.map.app x = d.tip (Y.map.app y) hc ∧
      VDivR.eval C x hx D = VDivR.eval C y hy E

lemma Pipe.Acts.flows [VNearAPI R.k] {Y : Model O (b.trait T)} {P : Pipe d X Y}
    (a : P.Acts) (D : VDivR X.param) : ∃ E : VDivR Y.param, Flows d D E := by
  obtain ⟨E,g⟩ := a.streams D
  refine ⟨_,fun {_} => Buff.pull a.special g.cl, fun C y hc hy => ?_⟩
  change (above Y).val ⟨y,hc⟩ ≠ 0 at hy
  exact ⟨_,P.away.ne C hy,P.square ⟨y,hc⟩,(g.eval C ⟨y,hc⟩ _ _).symm⟩

namespace Flows

lemma post (g : Flows d D E) (wk : ∀ {w}, Buff E w → Buff F w)
    (total : ∀ (C : ValEnv R.k) (z : Z.space C.R) (hz : Z.param.val z ≠ 0),
      ∃ (y : Y.space C.R) (hy : Y.param.val y ≠ 0), Y.map.app y = Z.map.app z ∧
        VDivR.eval C y hy E = VDivR.eval C z hz F) :
    Flows d D F := by
  refine ⟨fun hw => wk (g.weak hw), fun C z hc hz => ?_⟩
  obtain ⟨y,hy,q,e⟩ := total C z hz
  have hc' : b.Clear (O.t.app (Y.map.app y)) := by rw [q]; exact hc
  obtain ⟨x,hx,i,m⟩ := g.turn C y hc' hy
  exact ⟨x,hx,i.trans (d.tip_congr q),m.trans e⟩

lemma effective (g : Flows d D E) (rows : Y.param.Rows)
    (hd : VDivR.Effective D) : VDivR.Effective E := by
  suffices h : ∀ t : Y.param.Touch, 0 ≤ t.eval E from rows.effective (fun i => h _)
  intro t
  have n : ¬ IsUnit (Y.param.val t.x) := fun u =>
    one_ne_zero (t.norm.symm.trans (t.A.val_isUnit u))
  obtain ⟨x,hx,-,e⟩ := g.turn t.A t.x (b.clear_local n) t.hx
  exact (hd.eval_nonneg ..).trans e.le

end Flows

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
