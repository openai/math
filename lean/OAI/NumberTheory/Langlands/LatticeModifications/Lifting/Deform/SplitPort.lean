module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Frame.Adm
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Split
public import OAI.NumberTheory.Langlands.ActionA.Internal
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Tri
import OAI.NumberTheory.Langlands.Law.Split
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.LinearCombination

/-!
# Reading a split chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

open Law

variable [Abel H] [Measured H]

private theorem rank_tri {X Y X' Y' : H} {f : Mor X Y} {g : Mor X' Y'} {b : Mor X Y'}
    (c : Cell f g) (h : c.d = c.i ≫ₐ b ≫ₐ c.p) :
    (len H).rk (tri f b g) = (len H).rk f + (len H).rk g + (len H).rk c.d := by
  let ℓ := len H
  have p : ℓ.rk (proj f b g) = ℓ.sb c.d.ker := by
    rw [Length.rk, range_proj c h, ← Length.rk, ℓ.rk_seq_monic _ c.mono, ℓ.rk_incl]
  have k : ℓ.sb (proj f b g).ker = ℓ.sb g.ker := by
    have z := congrArg ℓ.sb (ker_proj f b g)
    have m : (bip.inr : Mor X' (bip X X')).Monic := monic_split (bip.inr_snd ..)
    rw [← Length.rk, ← Length.rk, ℓ.rk_seq_monic _ (Sb.incl_monic _), ℓ.rk_seq_monic _ m,
      ℓ.rk_incl, ℓ.rk_incl] at z
    exact z
  have kp : ℓ.sb g.ker + ℓ.sb c.d.ker = ℓ.sb (tri f b g).ker := by
    rw [← k, ← p]; exact ℓ.ker_add_rk _
  have a := ℓ.rk_add c.ker
  rw [ℓ.rk_monic c.mono] at a
  have t := ℓ.ker_add_rk (tri f b g)
  rw [ℓ.bip] at t
  change ℓ.rk _ = ℓ.rk _ + ℓ.rk _ + ℓ.rk _
  linear_combination t + kp - (ℓ.ker_add_rk g) - (ℓ.ker_add_rk c.d) - a

variable [Abel A] [Measured A] [TensorMeasured A] [PortCriterion]

private theorem weak_port (real : T.IsRealizable) {n : ℕ} {F : Strict T}
    (a : Fin n → Mor F F) :
    AdmissiblePort A (len H (af F (tUnit A))) (len H (af F (tUnit A)))
      (fun D => (len H).rk (app (pencil a) D)) := by
  let x := af F (tUnit A)
  let p : Fmt H (Fin n) := ⟨x, x, fun i => app (a i) (tUnit A)⟩
  have m : T.law.mass x = len H x :=
    ((len_split H).rk_internal T (aid x)).trans ((len H).rk_aid _)
  have e (D : cat A (Fin n)) :
      T.law ⟨n, p, D⟩ = (len H).rk (app (pencil a) D) := by
    rw [app_pencil]
    apply (len_split H).sq (fromUnit F (src D)) (fromUnit F (tgt D))
    change (∑ i, T.map (app (a i) (tUnit A)) (edge D i)) ≫ₐ _ = _
    rw [Mor.sum_seq, Mor.seq_sum]
    exact Finset.sum_congr rfl (fun i _ => fromUnit_square (a i) (edge D i))
  change AdmissiblePort A (len H x) (len H x) _
  rw [← m]
  exact (show (fun D : Fmt A (Fin n) => T.law ⟨n, p, D⟩) =
    fun D => (len H).rk (app (pencil a) D) from funext e) ▸
    PortCriterion.admissible (L := T.law) real p

theorem Chart.admitted_split (real : T.IsRealizable)
    {n : ℕ} (c : Chart (Fin n) T) (s : Mor c.P c.R) (h : s ≫ₐ c.p = aid _) :
    c.toFrame.Admitted := by
  obtain ⟨B, e⟩ := c.solve s h
  let a i := tri (c.f i) (B i) (c.g i)
  have m : len H (af (bip c.F c.G) (tUnit A)) = c.mass :=
    (len H).bip _ _
  have test : (fun D => (len H).rk (app (pencil a) D)) = c.rk := by
    funext D
    let cell : Cell (app (pencil c.f) D) (app (pencil c.g) D) :=
      ⟨_, _, c.mono D, c.ker D, _, _, c.epi D, c.coker D, app c.d D⟩
    rw [pencil_tri]
    exact rank_tri cell (congrArg (fun d => app d D) e)
  rw [Frame.Admitted, ← m, ← test]
  exact weak_port real _

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
