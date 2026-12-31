module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Cell
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Splitting and classification after batteries -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable {A : Ac.{0}} [Abel A] [Tensor A] [Measured A]

inductive Ask (X Y : A)
  | identify (h : len _ X = len _ Y)
  | split (g : Mor Y X) (h : g.Epic)

variable {X Y : A}

def Granted (d : A) : Ask X Y → Prop
  | .identify _ => Nonempty (IsoA (X ⊗ₒ d) (Y ⊗ₒ d))
  | .split g _ => (g ▷ₐ d).SplitEpi

variable {T : Store.{0}} {W : Stock A T} [W.Sound] (h : W.F.Scales 1)
include h

omit [W.Sound] in
lemma qLinear : QLinear A where
  isIso_nsmul_aid X n hn := by
    apply h.faithful_one.of_map_isIso
    have k (m : ℕ) : W.F.map (m • aid X) = m • aid (W.F X) := by
      induction m with
      | zero => simp
      | succ _ ih => rw [succ_nsmul,succ_nsmul,AF.map_add,ih,AF.map_aid]
    rw [k]
    exact QLinear.isIso_nsmul_aid _ n hn

lemma lengths (r : ℝ) (hr : 0 ≤ r) : ∃ X : A, len _ X = r := by
  obtain ⟨x,hx⟩ := Stock.Sound.avail (W := W) _ hr
  exact ⟨x,(h.len_eq x).symm.trans ((W.len_eq x).trans hx)⟩

private lemma granted (a : Ask X Y) :
    ∃ z : W.arr X Y, ∀ (d : A) (u : IsoA (W.F (tUnit _)) (W.F d)) g,
      W.F.map g = W.A.openR u z → Granted d a := by
  cases a with
  | identify w =>
    have eq : len _ (W.F X) = len _ (W.F Y) := by rw [h.len_eq,h.len_eq,w]
    obtain ⟨z⟩ := Stock.Sound.rich (W := W) eq
    refine ⟨z.hom, fun d u g hg => ?_⟩
    have s : g.IsIso := by
      apply h.faithful_one.of_map_isIso
      rw [hg]
      exact (IsoA.inv_isIso _).seq (z.hom_isIso.seq (IsoA.hom_isIso _))
    exact ⟨s.iso⟩
  | split q w =>
    obtain ⟨z,hz⟩ := Stock.Sound.split (W.F.map q) (h.exact.map_epic w)
    refine ⟨z,fun d u g hg => ⟨g, h.faithful_one ?_⟩⟩
    rw [AF.map_seq,hg,← W.A.openR_passive u,← W.A.openR_seq,hz,
      W.A.openR_aid,AF.map_aid]

end

variable {K : Type}

lemma annual_grants (f : Starlight) [Fintype K] {X Y : K → f.H}
    (a : ∀ k, Ask (X k) (Y k)) :
    ∃ d, len f.H d = 1 ∧ ∀ k, Granted d (a k) := by
  choose z hz using fun k => granted f.scale (a k)
  obtain ⟨c,u,h,_,w⟩ := f.tight.spread z f.T.bank_top (fun _ => f.W.stored.supports_top _)
  exact ⟨_,(f.scale.len_eq _).symm.trans ((f.W.len_eq _).trans h),
    fun k => hz k _ u _ (w k).choose_spec⟩

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

include e in
lemma step_grants [U.CI] [Countable K] {X Y : K → f.A U}
    (a : ∀ k, Ask (X k) (Y k)) :
    ∃ d : Cell f U, ∀ k, Granted d.val (a k) := by
  choose z hz using fun k => granted e.toEcho.scales (a k)
  choose v hv using fun k => e.step.map_surjective _ _ (z k)
  obtain ⟨d,u,w⟩ := opens (x := X) (y := Y) v
  refine ⟨d,fun k => hz k d.val (d.paid e u) ((U.ranked _).map _ _ (w k).choose) ?_⟩
  rw [← hv k]
  exact (w k).choose_spec.step e

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
