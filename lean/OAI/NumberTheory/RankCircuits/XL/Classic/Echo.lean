module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Ear
public import OAI.NumberTheory.RankCircuits.XL.Classic.Integral
public import OAI.NumberTheory.RankCircuits.XL.Auto.Localized

/-! Send cusp forms through a p-adic detector, obtaining torsion symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
open North

namespace Music
variable {p q : Primes} {f : Music} (l : Ear p)

def echo : Music →+ Symb (Divs p) :=
  (Symb.push (listen l)).comp periods.toAddMonoidHom

theorem echo_tuning (a : ℤ_[p]) (f : Music) :
    echo l (tuning p a • f) = a • echo l f := by
  simp only [echo, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
  ext
  simp [listen_tuning]

namespace Cusp

theorem batch (hf : Cusp f) (b : Batch q) : Cusp (b.act f) := by
  rw [Batch.act_eq]; exact Cusp.sum _ fun _ _ => hf.move _

theorem hec (hf : Cusp f) (q : Primes) : Cusp (Hec q f) := hf.batch _

theorem echo_move (hf : Cusp f) (g : GA) : echo l (g • f) = g • echo l f := by
  simp [echo, hf.periods_move, Symb.push_shift]

theorem echo_batch (hf : Cusp f) (b : Batch q) : echo l (b.act f) = b.act (echo l f) := by
  simp only [Batch.act_eq, map_sum, echo_move l hf]

theorem echo_hec (hf : Cusp f) (q : Primes) : echo l (Hec q f) = Hec q (echo l f) :=
  echo_batch l hf _

theorem echo_center (hf : Cusp f) (c : Centered f) : Centered (echo l f) := by
  intro g hg
  rw [← echo_move l hf, c _ hg]

theorem echo_stable (hf : Cusp f) {U} (h : Stable q U f) : Stable q U (echo l f) := by
  intro g hg
  rw [← echo_move l hf, h _ hg]

theorem echo_fixed (hf : Cusp f) {L : Level} (h : Fixed L f) : Fixed L (echo l f) :=
  fun _ => hf.echo_stable l (h _)

theorem echo_new (hf : Cusp f) {n : ℕ} (h : New q n f) : New q n (echo l f) := by
  refine ⟨hf.echo_stable l h.stable, ?_, ?_⟩
  · unfold Lower
    rw [← hf.echo_batch, show (Hecke.lowerBatch q n).act f = 0 from h.left, map_zero]
  · unfold Lower
    rw [← hf.echo_move, ← (hf.move _).echo_batch,
      show (Hecke.lowerBatch q n).act (Wq q n • f) = 0 from h.right, map_zero]

end Cusp

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
