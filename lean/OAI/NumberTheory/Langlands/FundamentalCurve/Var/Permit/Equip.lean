module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Cruise
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Team
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Domain

/-!
# Equipping flags
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] [RankMetric Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {n : ℕ} {F : Table T n} {G : FlagChain L n}
variable {y : Fin (n+1) → ℝ} {η δ : ℝ}

namespace Permit
variable (a : Permit P b K A Y B T income)
variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
include a

lemma bot : K.d Y ⊥ = 0 := by
  rw [a.vert,b.bot,P.glow_bot a.resident]

lemma touch_bot (p : 0 < η) : P.Touch Y B ⊥ (b.up ⊥) η := by
  rw [b.bot]
  refine ⟨.bot,by simpa [P.bot] using p.le,Book.walk_iff.mpr ?_⟩
  rw [P.glow_bot a.resident,sub_zero]
  filter_upwards [self_mem_nhdsWithin] with h (ph : 0<h)
  rw [B.legal.mass_bot,(B.swing_legal (a.pd.psd.smul ph.le)).mass_bot,sub_zero]
  exact mul_nonneg ph.le p.le

omit [RankMetric Q] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] in
lemma touch_top (p : 0 < η) : P.Touch Y B T (b.up ⊤) η := by
  refine ⟨a.formula,by simpa [a.top] using p.le,Book.walk_iff.mpr ?_⟩
  rw [← a.vert]
  filter_upwards [a.width _ p] with h hh
  unfold Book.turn at hh
  linarith only [(abs_le.mp hh).1]

lemma mats (pn : 0 < n)
    (hg : K.regular G) {C : ∀ i, G.Cell i} (hc : ∀ i, K.reg (C i).val)
    (p : 0 < η) :
    ∃ d, ∃ B' : Book g ι d, ∃ j, B.Into B' j ∧
    ∃ F : Table (T.extend j) n, ∃ c : ∀ i, F.Cell i,
      (∀ k, P.Touch Y B' (F.cut k) (b.up (G.cut k)) η) ∧
      ∀ i, P.Touch Y B' (c i).rule (b.up (C i).val) η := by
  classical

  let r := Sum.elim G.cut (fun i => (C i).val)
  let u := b.up ∘ r
  let s := Finset.univ.image u
  have hs : ∀ x ∈ s, P.Clear x := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    apply (a.reg (r i)).mp
    cases i with
    | inl k => exact hg k
    | inr i => exact hc i
  have ht : P.Clear (b.up ⊤) := by rw [← a.reg, ← G.cut_last]; exact hg _
  obtain ⟨_,B',j,hj,f,m,cap,w⟩ := Parlor.crew a.resident a.pd.psd ht s hs (fun x h => by
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h; exact b.le.mpr le_top)
    (fun _ p => a.touch_top p) p
  have ww (i) := w (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))
  have a' := a.extend hj
  let cut (k : Fin (n+1)) := if k=0 then ⊥ else
    if k=Fin.last n then T.extend j else f (b.up (G.cut k))
  have snap (k) : P.Touch Y B' (cut k) (b.up (G.cut k)) η := by
    unfold cut
    split_ifs with e e'
    · rw [e,G.cut_zero]; exact a'.touch_bot p
    · rw [e',G.cut_last]; exact a'.touch_top p
    · exact ww (.inl k)
  have ne : Fin.last n ≠ 0 := fun h => pn.ne' (congrArg Fin.val h)
  have lo : cut 0 = ⊥ := ite_eq_left rfl
  have hi : cut (Fin.last n) = T.extend j := by simp [cut,ne]

  let mark (i) := f (b.up (C i).val)
  have left (i : Fin n) : cut i.castSucc ≤ mark i := by
    unfold cut
    rw [ite_eq_right (Fin.castSucc_ne_last i)]
    split
    · exact bot_le
    · exact m (b.le.mpr (C i).lower)
  have right (i) : mark i ≤ cut i.succ := by
    unfold cut
    rw [ite_eq_right (Fin.succ_ne_zero i)]
    split
    · exact cap _
    · exact m (b.le.mpr (C i).upper)
  have mono : Monotone cut :=
    Fin.monotone_iff_le_succ.mpr (fun i => (left i).trans (right i))
  exact ⟨_,B',j,hj, ⟨cut,fun k => (snap k).formula,lo,hi,mono⟩,
    fun i => ⟨mark i,(ww (.inr i)).formula,left i,right i⟩,
    snap,fun i => ww (.inr i)⟩

lemma equip (pn : 0 < n)
    (hg : K.regular G) {C : ∀ i, G.Cell i} (hc : ∀ i, K.reg (C i).val)
    (p : 0 < η) :
    ∃ d, ∃ B' : Book g ι d, ∃ T', Permit P b K A Y B' T' income ∧
    ∃ F : Table T' n, ∃ c : ∀ i, F.Cell i,
    ∃ G', ∃ sh : F.Shows (b.dn ∘ P.view B') G',
      F.Afloat B' Y (K.rate G Y) η ∧
      Kite.Close G C G' (fun i => sh.cell (c i)) η := by
  obtain ⟨_,B',j,hj,F,c,w,t⟩ := a.mats pn hg hc p
  have a' := a.extend hj
  obtain ⟨G',sh⟩ := a'.showTable F
  refine ⟨_,B',_,a',F,c,G',sh,fun k => ?_, fun k => ?_,fun i => ?_⟩
  · rw [Kite.rate,a.vert]
    exact (w k).walk
  · rw [← sh.cut, Function.comp_apply, ← b.dist,a'.read_ret (F.inside k).2]
    exact (w k).dist
  · change rdist (C i).val (b.dn (P.view B' (c i).rule)) ≤ η
    rw [← b.dist,a'.read_ret (c i).inside.2]
    exact (t i).dist

end Permit
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
