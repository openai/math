module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame

/-!
# Cask for installing a heated header

Removing the level threshold that depends on the destination body.
Also removing validity hypotheses on the ordnance:
these ingredients are produced by geometry, not measurement.
`CaskAPI` will imply `FlameAPI` under the body contract.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R}

namespace Model.RattleVisit

variable {F : FieldOver R.toGround} {t : unitBall F.K} {p : Pilot S F}
  {O : Layer S} {T : Trait S} {M : Model O T} {z : M.space F.ring}

lemma ne (h : M.RattleVisit t p z) (ht : 0 < -Real.log ‖t‖) :
    M.farm.param.val z ≠ 0 := by
  rw [show M.farm.param.val z = (t : F.ring) from h.param]
  change t ≠ 0
  rintro rfl
  simp at ht

/-- Evaluation on an arc, in absolute units. -/
def record (h : M.RattleVisit t p z) (ht : 0 < -Real.log ‖t‖) :
    VDivR M.farm.param →ₗ[ℝ] ℝ :=
  (-Real.log ‖t‖) • VDivR.eval (F.valEnv ht) z (h.ne ht)

lemma record_fee {A : Ordnance S} {g : A.Heat} {X : A.Cell O}
    (hx : g.On X) {z : X.M.space F.ring}
    (v : X.M.RattleVisit t p z) (ht : 0 < -Real.log ‖t‖) (d) :
    v.record ht (hx.fee d) = (v.post hx.map hx.unit).record ht d :=
  congrArg ((-Real.log ‖t‖) • ·)
    (VDivR.eval_pull _ (v.ne ht) hx.farmMap.gdMap hx.farmMap.away d)

lemma record_eq {D : Setting R} {r : Reading D O} {s}
    (u : ∃! x, M.Arrived r t p s x)
    (v : M.Arrived r t p s z) (ht : 0 < -Real.log ‖t‖) :
    v.rattleVisit.record ht = M.measure r t p s :=
  (measure_spec ht u v).symm

end Model.RattleVisit

namespace Shape.Rattle

/-- Core of a flame independent of its level threshold. -/
structure Cask (r : S.Rattle) (A : Ordnance S) where
  M : Model (Layer.plain S 1) A.T
  stamp : r.Hot → EStamp M.gd
  dye : (S.Panel → ℝ) →ₗ[ℝ] VDivR M.farm.param

namespace Cask

open Exchange

variable {A : Ordnance S} {r : S.Rattle} (c : r.Cask A)

/-- Install the header at this level threshold. -/
def flame (m : ℕ) : r.Flame A where
  M := c.M
  min := m
  dye := c.dye
  stamp := c.stamp

/-- Needle supply at all sufficiently large levels for a given target. -/
def Stocks (m n : ℕ) : Prop :=
  ∃ (hm : 1 ≤ m) (d : Darning (c.M.spool hm).farm r.dst n),
    (c.M.spool hm).Valid ∧
    d.Valid (fun w => EPicR.pull (c.M.spoolMap hm).special.gdMap
      ((c.flame 0).price (w ∘ r.perm))) ∧ r.Traverses A d

/-- All ingredients for the availability of a header; does not rely on recuts.
Active voltage read on **any** arc, not just admissible measurement sites. -/
structure Nice : Prop where
  polarized : c.M.Polarized
  loose : c.M.Loose A.N
  quiet {w} : r.Unheated w → c.dye w = 0
  cool : (∀ i, (r.tip i).info = none) → c.M = A.trivial _
  unary (z : r.Hot) : r.Solo z.i z.a → ∃ d : Drape c.M, d.e = c.stamp z
  volts ⦃F⦄ ⦃C : Scene S F⦄ ⦃D : Scene r.dst F⦄ ⦃t⦄ :
    A.Active C t → r.Agrees C D → ∀ (x : C.Framed) (z) (h : c.M.RattleVisit t x.pilot z),
      ∃ (y : D.Framed) (d : r.Hot → Square R.n R.E F.W),
        r.Tied x.strings y.strings ∧ (∀ i : r.Hot, i.Sashed x.strings y.strings (d i)) ∧
        ∀ ht w, h.record ht (c.dye w) = ∑ i : r.Hot, i.toll C (d i) w
  separated ⦃F⦄ ⦃C : Scene S F⦄ ⦃t⦄ : A.Active C t → r.Open C
  stocks : ∀ n, 0 < n → ∃ m, c.Stocks m n
  layer (n) : (Layer.plain r.dst n).Valid
  rolls {B : Ordnance r.dst} : r.Match A B →
    ∀ n, 0 < n → ∀ᶠ m in atTop, ∃ p : r.Roll A c.M B m n, p.Fair (c.flame 0)

lemma cold_width (cold : ∀ i, (r.tip i).info = none) (w : S.Panel → ℝ)
    (h : r.dst.PartialWidth (w ∘ r.perm.symm)) : S.PartialWidth w := by
  let s : S.Rattle := ⟨fun _ => .refl _⟩
  have e : r = s := Rattle.ext (funext fun i => (r.tip i).eq_refl (cold i))
  subst r
  have eq : w ∘ s.perm.symm = w := by
    funext ⟨i,j⟩
    cases j <;> rfl
  rw [eq] at h
  exact h

end Cask
end Shape.Rattle

class CaskAPI (R : Roster) : Prop where
  exists_nice {S : Shape R} (r : S.Rattle) (A : Ordnance S) :
    ∀ o : r.Spark A, o.Valid → ∃ c : r.Cask A, c.Nice

namespace Ordnance.Heat

variable {A : Ordnance S} {h : A.Heat} {O : Layer S} {X : A.Cell O}

/-- Passing through the underlying model at high level also passes through
its level raise. -/
lemma On.spool (hx : h.On X) {m : ℕ} (lo : 1 ≤ m) (hi : m ≤ O.level) :
    ∃ a : X.M.Map (h.M.spool lo),
      a.layer = O.forgetPlain hi ∧
      X.M.act.Equivariant (h.M.spool lo).act a.map := by
  let sq := h.M.spool_square lo
  let f := O.forgetPlain hi
  let g := (Layer.plain S m).forgetPlain lo
  have e : hx.map.layer = f.trans g :=
    Layer.Map.eq_plain (hx.unit.trans (one_mul _).symm)
  have w : hx.map.map ≫ h.M.map = (X.M.map ≫ f.map) ≫ g.map := by
    rw [hx.map.over,e,Category.assoc]
    rfl
  let q := sq.lift _ _ w
  have hv : X.M.act.Equivariant (h.M.spool lo).act q := by
    refine Reframe.Equivariant.of_two sq (h.M.spool_equivariant lo)
      (h.M.spool lo).equivariant ?_ ?_ f.le
    · rw [sq.lift_fst]
      exact hx.equivariant
    · rw [sq.lift_snd]
      exact X.M.equivariant.trans (f.reindex_equivariant rfl _)
  exact ⟨Model.toMap f q (sq.lift_snd ..) hv,rfl,hv⟩

end Ordnance.Heat

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
