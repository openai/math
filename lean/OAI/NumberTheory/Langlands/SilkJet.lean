module

public import OAI.NumberTheory.Langlands.AG.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetOrientation
public import OAI.NumberTheory.Langlands.AG.ProjB.ProjCell

public import OAI.NumberTheory.Langlands.AG.ChowEuler
import OAI.NumberTheory.Langlands.AG.QC.QSumRank
import all OAI.NumberTheory.Langlands.LatticeModifications.IsoJetElementary
import all OAI.NumberTheory.Langlands.AG.KernelHomotopy

/-!
# Smooth models under adding jet frame
-/


noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

open QC

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatBasic k] [SmoothModelAPI k] {X : Space k}

-- Parallel to `KernelHomotopy`.
variable [GrassChowAPI k] [ProjB.CellAPI]

namespace GD.LinearKernel
variable {G H : GD X} {q : Map G H (𝟙 _)} {N : QC X}

lemma silken [Zariski G.arr] [Zariski H.arr]
    [PerfectLocal p G.arr] [PerfectLocal p H.arr]
    (L : LinearKernel p q N) (hc : ZarSurj q.arr)
    (hs : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p],
      Function.Surjective (q.arr.app (A := A)))
    {n} (hr : N.HasRank n) :
    Silken p q.arr n := by
  have hd : L.d.Principal := {
    surj := hs _
    reach := fun u w => L.diff_surj (q.tgt _).symm w
    free := fun u v e he =>
      L.diff_inj e rfl (q.tgt _).symm (he.trans (L.d.self v).symm) }
  obtain ⟨h⟩ := Offset.Hull.exists L.d hc
  have hu : (QC.unit H.arr).HasRank 1 := fun _ _ => HasRank.self _
  have a := ProjB.smooth_totalMap (h.rank hc (hr.pull _)) hu (h.surjective hc)
  have b := a.base (pb.isPullback _ (Offset.one _))
  have g := (h.perfect hd).silken.comp b.silken
  rw [Nat.add_sub_cancel,zero_add] at g
  exact g

end GD.LinearKernel
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space QC _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatBasic k] [SmoothModelAPI k] [GrassChowAPI k] [ProjB.CellAPI] [TotalChowAPI k]

public lemma silk (r : ℕ) : Silken p (ends p k n E r) (jetDim n E r) := by
  have qr {X : Space k} (M : E → QC X) (h : ∀ i, (M i).HasRank (n*n)) :
      (QC.qsum M).HasRank (gaugeDim n E) := by
    let := Fintype.ofFinite E
    simpa [gaugeDim,mul_comm,pow_two,Nat.card_eq_fintype_card] using
      (QC.HasRank.qsum (n := fun _ => n*n) h)
  induction r with
  | zero =>
    rw [jetDim_zero,Nat.cast_zero]
    exact Silken.of_iso _
  | succ r ih =>
    rcases r.eq_zero_or_pos with h|hr
    · subst r
      have : Zariski (good p k n E).space := Zariski.of_openImm open_good
      have hv : (V p k n E).HasRank (gaugeDim n E) :=
        qr _ fun i => (left_rank p k n i).homObj (E := Left p k n i) (right_rank ..)
      have hg := toGood_perfect.silken.comp (open_good.bsmooth.comp hv.bsmooth).silken
      simp only [jetDim, Nat.zero_add,one_mul]
      rw [zero_add,zero_add] at hg
      exact hg
    · have s : Silken p
            (lower le_self_add : isoJet p k n E (r+1) ⟶ isoJet p k n E r)
            (gaugeDim n E) := by
        have ht : (tanBundle p k n E).HasRank (gaugeDim n E) :=
          qr _ fun i => (rankQ p k n i).homObj (E := Qb p k n i) (rankQ ..)
        refine (kernel p k n E hr).silken (lower_zarSurj _) ?_ ht
        intro A _ x
        obtain ⟨L,g,rfl⟩ := exists_pt (by exact_mod_cast hr) x
        exact ⟨_, lower_pt ..⟩
      rw [Nat.cast_succ]
      simpa [jetDim,add_mul,add_comm] using s.comp ih

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
