module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTrim
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.ChowPoint
import OAI.NumberTheory.Langlands.AG.Rep
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
import OAI.NumberTheory.Langlands.AG.Focus
import OAI.NumberTheory.Langlands.AG.GD.Acyclic.Acyclic

/-!
# Degrees of the legend
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

variable (S) [ChernAPI R.k]

lemma degPower (i : R.I) (e : (S.profile i).Aux → ℕ) :
    (S.trimPower i e).HasDegree (∑ u, e u : ℕ) := by
  unfold Shape.trimPower
  classical
  induction Finset.univ (α := (S.profile i).Aux) using Finset.induction_on with
  | empty => simpa using Op.HasDegree.one S.auxiliary
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Nat.cast_add]
    have : (S.auxHp ⟨i,j⟩).HasDegree 1 :=
      (chern_degree (Grass.hasRank_Q ..).isBundle 1).pull _
    simpa using (this.pow (e j)).mul ih

variable [GrassChowAPI R.k] [FlatAPI R.k] [CycleAPI R.k]
  [Good (pt R.k)] [ChowPointAPI R.k]

lemma hpZero (d e : ℕ) (hd : d < e) :
    hyperplane (QC.free (pt R.k) (Fin (d+1))) ^ e = 0 := by
  let E := QC.free (pt R.k) (Fin (d+1))
  have deg : (hyperplane E).HasDegree 1 :=
    chern_degree (Grass.hasRank_Q ..).isBundle 1
  have hs : BSmooth (ProjB E).toPt d := by
    have h := grass_smooth (QC.free_hasRank (pt R.k) (Fin (d+1))) 1
    rw [show (ProjB E).toPt = Grass.π E 1 from Subsingleton.elim ..]
    simpa using h
  have : Good (ProjB E) := hs.rep (.id_horiz _)
  apply hs.duality.ext
  have h := (deg.pow e).eval hs.duality.degree
  rw [mul_one, grade_eq_bot (fun y => by have := iDim_nonneg y; omega),
    Submodule.mem_bot] at h
  exact h.trans (map_zero (Op.onClass (fundamental (ProjB E)) (𝟙 _))).symm

variable {S} [ReelBase R] [ReelLegend R] [Zariski S.auxiliary]
  [ReelTrim R] {q : Eon} {a : ℕ}

lemma faint (h : q.Valid S a)
    (i : R.I) {e : (S.profile i).Aux → ℕ} {u} (he : (S.profile i).dim u < e u)
    (x : S.Scroll i a) : h.legend i e x = 0 := by
  have : S.trimPower i e = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    rw [Shape.auxHp, ← map_pow, hpZero _ _ he, map_zero]
  rw [h.legend_power, this, EO.tint_zero]

variable
  [MarkerOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [TrayAPI R.p R.k R.n R.E]
  [MarkerOrientationLaws R.p R.k R.n R.E] [JetOrientationLaws R.p R.k R.n R.E]
  [ChainOrientationLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
  [ReelTap R]

omit [Good (pt R.k)] [ChowPointAPI R.k] [GrassChowAPI R.k] in
lemma visible (h : q.Valid S a)
    (i : R.I) (e : (S.profile i).Aux → ℕ)
    {x : S.Scroll i a} {n} (hx : x.HasDegree n) :
    EO.HasDegree (h.legend i e x)
      (n + (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ)) := by
  rw [h.legend_power, ← h.tap_petal, add_comm]
  refine EO.HasDegree.tint _ _ (EO.HasDegree.pull _ _ ?_) (degPower ..)
  erw [((h.height i).tray_acyclic ..).degree_op (palette.stable_cap _ _)
      ((h.height i).closed_cape ..), SlotLevel.op_petal]
  exact Op.HasDegree.focus
    (((bounded.pd_gradedIso (h.height i).range).degree _ _).mpr hx) _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
