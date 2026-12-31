module

public import OAI.NumberTheory.Langlands.Search.Tile.Certify
import OAI.NumberTheory.Langlands.Search.Tile.Kits.Read
import OAI.NumberTheory.Langlands.Score.PairSuper

/-!
# Finite lower estimates

Given calibrated runs and a schedule limiting the terminal cost,
apply packing for a pair of tests. Pairing with their join sets
the meter, so dominates the gains of both.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald Packing

variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L]

namespace Meter

instance : Nonempty (Meter L) :=
  ⟨{ val := fun _ => 0
     bot := rfl
     mono := monotone_const
     lipschitz := fun h => by rw [sub_self]; exact sub_nonneg.mpr (rk_mono h)
     supermod := fun _ _ => le_rfl }⟩

variable [CutOK L]

/-- Meter for a pair of tests with common range interval. -/
structure Dual (J : Meter L) (l u : ℝ) (f g : Score L) : Prop where
  left : J.Above l u f
  right : J.Above l u g
  total : fee l u J.total = (f ⊔ g).mean / den L

private lemma delta {f g : Score L} (hf : f.L1) (hg : g.L1) (hle : f ≤ g)
    {A B} (h : A ≤ B) :
    f.pair (.ind B) - f.pair (.ind A) ≤ g.pair (.ind B) - g.pair (.ind A) := by
  rw [← Score.mean_slice hf h, ← Score.mean_slice hg h]
  exact Score.mean_monotone (hf.slice h) (hg.slice h)
    fun t => RankIcc.cut_mono _ (hle t)

lemma exists_dual {l u : ℝ} {f g : Score L} (hd : 0 < den L) (hlu : l < u)
    (hf : f.InRange l u) (hg : g.InRange l u) :
    ∃ J : Meter L, J.Dual l u f g := by
  have := sub_pos.mpr hlu
  let F := f ⊔ g
  have h : F.InRange l u := ⟨hf.1.trans le_sup_left, sup_le hf.2 hg.2⟩
  have hF : F.L1 := (Score.Bounded.l2 ⟨_, _, h⟩).l1
  let J : Meter L := {
    val := fun x => (F.pair (.ind x) - l * rk x) / (u-l)
    bot := by simp
    mono := by
      intro A B he
      have q := delta (Score.bounded_constant _).l2.l1 hF h.1 he
      simp only [Score.constant_pair, Score.mean_ind] at q
      exact div_le_div_of_nonneg_right (by linarith only [q]) this.le
    lipschitz := by
      intro A B he
      have q := delta hF (Score.bounded_constant _).l2.l1 h.2 he
      simp only [Score.constant_pair, Score.mean_ind] at q
      rw [← sub_div, div_le_iff₀ this]
      linarith only [q]
    supermod := by
      intro A B
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ this.le
      linear_combination Score.pair_ind_super hF A B + l * rk_sup_add_rk_inf A B }
  have above (v : Score L) (hv : v.InRange l u) (hle : v ≤ F) : J.Above l u v := by
    intro A B he
    rw [Score.pair_comm _ v, Score.pair_comm _ v]
    refine (delta (Score.Bounded.l2 ⟨_, _, hv⟩).l1 hF hle he).trans_eq ?_
    dsimp only [J]
    rw [← sub_div, mul_div_cancel₀ _ this.ne']
    ring
  refine ⟨J, ⟨above f hf le_sup_left, above g hg le_sup_right, ?_⟩⟩
  rw [fee, total]
  dsimp only [J]
  rw [Score.pair_ind_top, ← den]
  change _ = F.mean / _
  field_simp
  ring

end Meter

variable {S : Type} [CompleteLattice S] [Ranked S]

/-- Finite size and mesh bounds with target mass `M`, packing loss `e`
and mean allowance `d`. -/
structure Estimate [CutOK L] (P : S) (H : Score L → Score S) (f g : Score L)
    (l u M e d : ℝ) : Prop where
  size : M ≤ rk P + e
  mesh (a : ℝ) (hla : l ≤ a) (hau : a ≤ u) (k : ℕ) (hk : 0 < k) :
    rk P * (l + cutSum P (H f) l a k + cutSum P (H g) a u k -
        (f ⊔ g).mean / den L) ≤
      (u - l) * (|rk P - M| + e) + M * d

namespace Kits

/-- Existence of a paint with budget controlled by `d`. -/
def Budget (K : Kits g n k) (w : World g n L) (J : Meter L) (d : ℝ) : Prop :=
  ∃ c, c.OK ∧ (K.balance w J c (g+1) + (g+2) / Search.B n) /
    (mean g n / 2) ≤ J.total + d

variable [CutOK L] [CutOK S]
  {p : Cfg g n} {H : Score L → Score S} {K : Kits g n k} {w : World g n L}
  {F : Labels g n → Win g n → Score L}
  {J : Meter L} {r : Run g n k} {z l u d : ℝ} {f g' : Score L}

lemma Tuned.estimate (h : K.Tuned w p) (hF : w.G.Fits p F)
    (he : ExtendsLift p.Λ H (T g n ^ 3))
    (hr : r.Valid) (hz : r.z = z + r.ε) (hv : r.v = K.var)
    (ht : Tolerance g n l u r.ε)
    [Nonempty r.Batch] (room : Book.Room r)
    (hlu : l ≤ u) (hf : f.InRange l u) (hg : g'.InRange l u) (hJ : J.Dual l u f g')
    (bdg : K.Budget w J d) :
    Estimate (pool g n H F z) H f g' l u (pot r) (loss r p z l u)
      ((u-l) * d + 2 * r.ε) := by
  obtain ⟨_,hc⟩ := h.canRead ht.toFine he
  have rd : K.Ready w.c := h.kit
  obtain ⟨m,hm⟩ := rd.tickets ht.toFine hv hr
  obtain ⟨c,good,pay⟩ := bdg
  have := Book.nonempty room
  obtain ⟨B,b⟩ := h.toOK.book J good hm
  have cv := h.covers hF hc hr hz hlu ht hf hJ.left hm B
  have cv' := h.covers hF hc hr hz hlu ht hg hJ.right hm B
  refine ⟨by rw [← hm.total]; exact cv.size, ?_⟩
  intro a hla hau k hk
  have hε := hr.quality.ε_pos
  let P := pool g n H F z
  let q i := fee l u (K.bill w J B i) + 2 * r.ε
  have hq (i) : l ≤ q i :=
    le_add_of_le_of_nonneg
      (fee_mem hlu (K.bill_nonneg ..) (K.bill_le ..)).1 (by positivity)
  let μ := fee l u J.total
  have hu : μ ∈ Set.Icc l u := fee_mem hlu J.total_nonneg J.total_le
  have hpot : 0 ≤ pot r :=
    hm.total ▸ Finset.sum_nonneg fun _ _ => hm.nonneg _
  have bill : (∑ i, m i * q i) ≤ pot r * μ + pot r * ((u-l) * d + 2 * r.ε) := by
    have b' := b.trans (mul_le_mul_of_nonneg_left pay hpot)
    have eq (i) :
        m i * q i = m i * (l + 2*r.ε) + (u-l) * (m i * K.bill w J B i) := by
      unfold q fee
      ring
    simp_rw [eq, Finset.sum_add_distrib, ← Finset.sum_mul, hm.total, ← Finset.mul_sum]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left b' (sub_nonneg.mpr hlu))).trans_eq
      (by unfold μ fee; ring)
  have budget := covers_mesh hm.nonneg cv cv' hq hla hau hk
  rw [hm.total] at budget
  rw [← hJ.total]
  have s : (u-μ) * (rk P - pot r) ≤ (u-l) * |rk P - pot r| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hu.2) |>.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hu.1 u) (abs_nonneg _))
  linear_combination budget + bill + s

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
