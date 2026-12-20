module

public import OAI.NumberTheory.ShaFiniteness.Arch.Bracket
public import OAI.NumberTheory.ShaFiniteness.Arch.TileGap
public import OAI.NumberTheory.ShaFiniteness.Direct.Spec

/-!
# Splitting by archimedean places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA NumberField Stage Obj

variable {D : Script} {S : Square D} {t : Tape S}
    {ι : Type}

def Tape.tiles (t : Tape S) [t.Register] [Fintype ι] (b : D.S ⟶ᵢ fixed ι) :
    Tiles t.Reg ι where
  e i := t.act (Op.block b i)
  ortho := t.specAction.ortho b
  sum_one := t.specAction.sum_block b

namespace Arch

namespace Paint

open Classical

def spot (v : InfinitePlace D.K) : Paint D :=
  fun z => if v = z then 1 else 0

lemma rate_spot (v : InfinitePlace D.K) : Rate (spot v) 0 := by
  intro z; unfold spot
  split
  · exact Rate.one z
  · exact Rate.zero z

lemma wet_commute_spot (v : InfinitePlace D.K) (M : Paint D) : Commute (spot v) M := by
  unfold Commute SemiconjBy
  funext z
  simp only [Pi.mul_apply, spot]
  split <;> simp

end Paint

open Paint

variable {n : ℕ} {w : ℝ} (c : Canvas t n w)
    [t.Register] [IsTotallyComplex D.K]

namespace Canvas

def prism : Tiles t.Reg (InfinitePlace D.K) where
  e v := c.bracket (spot v)
  ortho := by
    classical
    constructor
    · intro v
      rw [← c.bracket_mul (rate_spot v) (rate_spot v)]
      congr 1; funext z; by_cases h : v=z <;> simp [spot,h]
    · intro v v' h
      rw [← c.bracket_mul (rate_spot v) (rate_spot v'), ← c.bracket_zero]
      congr 1; funext z
      by_cases hz : v' = z
      · subst z; simp [spot,h]
      · simp [spot,hz]
  sum_one := by
    rw [← c.bracket_sum (fun _ _ => rate_spot _), ← c.bracket_one]
    congr 1; funext z; rw [Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [spot]
    · intro x _ h; simp [spot,h]

lemma commute_prism {M : Paint D} (h : Rate M 0) (v) :
    Commute (c.prism.e v) (c.bracket M) :=
  c.commute_bracket (rate_spot _) h (wet_commute_spot ..)

lemma act_commute_prism {f : D.R} (hf : f.Good D.n) (hp : f.Pure) (hc : f.cost D.n ≤ 0) (v) :
    Commute (t.act f) (c.prism.e v) := by
  rw [← c.bracket_wet hf hp hc]
  exact (c.commute_prism ((rate_of_good D hf).mono hc) v).symm

lemma gate_commute_prism (g v) :
    Commute (t.act (Op.gate g)) (c.prism.e v) :=
  c.commute_gate ..

lemma stable_prism {X : t.Cut} (hx : t.Cheap X) (hs : t.Sp X) (v) :
    (c.prism.e v).Stable X := c.stable_bracket hx hs _

variable [Fintype ι] (b : D.S ⟶ᵢ fixed ι)

lemma prism_commute_block (v i) : Commute (c.prism.e v) ((t.tiles b).e i) :=
  (c.act_commute_prism (Op.good_block ..) (Op.pure_block ..) (Op.cost_block ..).le v).symm

def mesh := c.prism.joint (t.tiles b) (c.prism_commute_block b)

lemma gate_commute_mesh (g : Gate) (z) :
    Commute (t.act (Op.gate g)) ((c.mesh b).e z) :=
  (c.gate_commute_prism g z.1).mul_right
    (t.act_commute (Op.rat_gate _) (Op.rat_block ..) ((Op.pure_block ..).commute g).symm)

lemma stable_mesh {X : t.Cut}
    (hx : t.Cheap X) (hs : t.Sp X) (z) :
    ((c.mesh b).e z).Stable X :=
  (c.stable_prism hx hs z.1).mul (hs (Op.good_block ..) (Op.pure_block ..))


end Canvas
end Arch
end OAI.NumberTheory.ShaFiniteness
