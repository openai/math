module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Label
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Hearth

/-!
# Making a bulb out of the year beam

Normalization, independent of root and slit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Iris Sweep Bench Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {U : UFrame I}
    {Y : I → Tokens} {y : Batch M.N} {q : Lamps M} {h : Hearth U q}

abbrev Labels (M : Machine I) (Y : I → Tokens) (y : Batch M.N) :=
  ∀ i, Label M i (Y i) (y i)

/-- The right scaling identity, hiding the arbitrary extra amplifier. -/
def Superposes (b : Labels M Y y) (g : Beam M Y)
    {hy : Fits U q y} (p : Bulb (wick h hy)) : Prop :=
  ∀ᶠ i in U.f, ∀ (w : (q i).eye.Power) (r : Source (q i).H), Stable w r →
    ∀ {X X' J} (a : IsoA X' (X ⊗ₒ J)) (K : (q i).Cut (X ⊗ₒ M.V i (Y i))),
      yard w r (fil p i) (expand w a (b i).feed.symm K) =
        yard w r (g.val i) K * (M.bench i).rank J

private lemma weighs (x : thread U M.bench) {m : ℝ}
    (h : ∀ᶠ i in U.f, (M.bench i).rank (x.1 i) = m) :
    Thread.wt x = m :=
  tendsto_nhds_unique (Thread.tendsto x) (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))

theorem superpose (h : Hearth U q) (hy : Fits U q y)
    (b : Labels M Y y) {n : I → ℝ} {m c : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => n i * (M.bench i).rank (b i).aux) U.f (𝓝 m))
    (g : Beam M Y) (hg : g.Sized U (fun i => c * n i)) :
    ∃ p : Bulb (wick h hy),
      Thread.wt p.lamp = 1 ∧ Thread.wt p.dress = (m*c)⁻¹ ∧ Superposes b g p := by
  choose Q hQ using fun i =>
    (M.bench i).has_rank _ (inv_nonneg.mpr ((M.bench i).rank_nonneg (b i).aux))
  let D : Battery M := fun i => g.D i ⊗ₒ (b i).aux ⊗ₒ Q i
  let E : Battery M := fun i => g.E i ⊗ₒ Q i
  have hJ : ∀ᶠ i in U.f, (M.bench i).rank (b i).aux * (M.bench i).rank (Q i) = 1 := by
    filter_upwards [hb.eventually_ne hm.ne'] with i ib
    rw [hQ, mul_inv_cancel₀ (right_ne_zero_of_mul ib)]
  have hD : ∀ᶠ i in U.f, (M.bench i).rank (D i) = 1 := by
    filter_upwards [hg, hJ] with i ig ij
    unfold D
    rw [Bench.rank_tensor, Bench.rank_tensor, ig.1, ij, mul_one]
  have hE : Tendsto (fun i => (M.bench i).rank (E i)) U.f (𝓝 (m*c)⁻¹) := by
    rw [mul_comm m, mul_inv]
    refine ((hb.inv₀ hm.ne').const_mul c⁻¹).congr' ?_
    filter_upwards [hg] with i ig
    unfold E
    rw [Bench.rank_tensor, ig.2, hQ, mul_inv, mul_inv, mul_assoc]
  let p : Bulb (wick h hy) :=
    { lamp := ⟨D, _, hD.mono fun _ e => e.le⟩
      dress := ⟨E, _, hE.eventually_le_const (lt_add_one _)⟩
      eta := U.spoolMor _ _ _ fun i => lamp (Q i) (b i).feed.symm (g.val i) }
  refine ⟨p, weighs _ hD, tendsto_nhds_unique (Thread.tendsto p.dress) hE, hJ.mono ?_⟩
  intro i ij w r hr X X' J a K
  exact (yard_expand w (Q i) hr a (b i).feed.symm (g.val i) K).trans (by rw [ij, mul_one])

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
