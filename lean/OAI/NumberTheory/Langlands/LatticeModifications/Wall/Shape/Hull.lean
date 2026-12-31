module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hawse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer

/-! # Comparing new chart readings -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} {S : Shape R} {F : R.Alg}

section Close
variable {m l : ℕ∞}

lemma buzzer_close (hl : 0 < l) (a b : (S.gd l).arr F)
    (e : ∀ i, (a.actor i).2 = (b.actor i).2) :
    buzzer hl a = buzzer hl b := by
  obtain ⟨r,h⟩ := Race.token_surj hl _ a.fits
  obtain ⟨s,h'⟩ := Race.token_surj hl _ b.fits
  rw [buzzer_eq _ _ _ h, buzzer_eq _ _ _ h']
  rw [← h, ← h'] at e
  exact Pilot.signal_congr e

lemma run_close (k : S.Fits m l) {x y : S.atlas l F} {v}
    (h : Rattle.Haul 0 x y v) (e : ∀ i, (v i).2 = 1) :
    (S.run k).app x = (S.run k).app y := by
  let a : (S.gd l).arr F := ⟨x,v,h.fits⟩
  let b := (S.gd l).id.app x
  have r : (S.runMap k).arr.app a = (S.runMap k).arr.app b := by
    apply S.traffic_ext
    · rw [GD.Map.src, GD.Map.src, show (S.gd l).src.app b = x from GD.src_id ..]
      rfl
    · rw [run_bell, run_bell]
      exact congrArg (R.short k.spare).arr.app (buzzer_close _ _ _ e)
  rw [show y = (S.gd l).tgt.app a from h.act.symm,← GD.Map.tgt, r, GD.Map.tgt]
  rw [show (S.gd l).tgt.app b = x from GD.tgt_id ..]

end Close
namespace Rattle

variable {r : S.Rattle} {A : Ordnance S}
  {M : Model (Layer.plain S 1) A.T} {B : Ordnance r.dst} {l q : ℕ}

abbrev Roll.look (p : r.Roll A M B l q) : p.port ⟶ r.dst.atlas q :=
  p.arch.sp ≫ (B.trivial _).special.base

namespace Beacon

variable {o : r.Spark A} [ChartedAPI R.k] (b : Beacon o)
  (ab : r.Match A B) (pos : 1 ≤ q) (ok : q+3 ≤ l)

lemma cut_look {n} (h : 1 ≤ n) (i : n ≤ l) {m : ℕ∞} (k : m ≤ n) (j : m ≤ q)
    (x : (b.roll ab pos ok).port F) :
    (r.dst.forget k).app ((b.cut h i).y.app x.val.2) =
      (r.dst.forget j).app ((b.roll ab pos ok).look.app x) := by
  let y := ((b.air (h.trans i)).coax.y.app x.val.2)
  change (r.dst.forget k).app ((r.dst.forget (ENat.natCast_le_natCast.mpr i)).app y) =
    (r.dst.forget j).app ((r.dst.forget (ENat.natCast_le_natCast.mpr (b.roll ab pos ok).ge)).app y)
  rw [forget_forget,forget_forget]

variable {B' : Ordnance r.dst} {n q' : ℕ} (ab' : r.Match A B') (pos' : 1 ≤ q') (ok' : q'+3 ≤ n)

lemma same_look {m : ℕ∞} (k : r.dst.Fits m q)
    (i : l ≤ n) (j : (q : ℕ∞) ≤ q')
    (x : (b.roll ab pos ok).port F) (y : (b.roll ab' pos' ok').port F)
    (hxy : x.val.1 = (b.M.hawse (b.roll ab pos ok).one_le i).app y.val.1) :
    (r.dst.run k).app ((b.roll ab pos ok).look.app x) =
      (r.dst.run k).app ((r.dst.forget j).app ((b.roll ab' pos' ok').look.app y)) := by
  let h := (b.roll ab pos ok).one_le
  let X := b.cut h le_rfl
  let G := b.M.spool h
  let z := G.spIncl.app x.val.1
  have hz : z = X.src.app x.val.2 := by
    change G.spIncl.app x.val.1 =
      (b.M.stair h le_rfl).app ((b.roll ab pos ok).src.app x.val.2)
    rw [Model.stair_self]
    exact x.2
  have hz' : z = (b.cut h i).src.app y.val.2 := by
    dsimp only [z]
    rw [hxy]
    exact congrArg (b.M.stair h i).app y.2
  have s : q + (2 : ℕ∞) ≤ l := by exact_mod_cast show q + 2 ≤ l by omega
  obtain ⟨v,u,g⟩ := b.along ab h le_rfl i s x.val.2 y.val.2 (G.gd.id.app z)
    ((G.gd.src_id _).trans hz) ((G.gd.tgt_id _).trans hz')
  have in0 : B.T.input.app ((b.cut h le_rfl).t.app x.val.2) = 0 := by
    change B.T.input.app (G.flexBase.app (X.src.app x.val.2)) = 0
    rw [← hz]
    unfold z
    rw [G.foyer_zero]
    exact B.T.eval_zero
  rw [in0,
    b.cut_look ab pos ok h le_rfl _ le_rfl x, forget_refl,
    b.cut_look ab' pos' ok' h i _ j y] at g
  change r.Rivets ((Actor.lower (le_self_add.trans s)) 1) v at u
  rw [map_one] at u
  exact run_close k g (fun w => (u.close w).symm)

end Beacon
end Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
