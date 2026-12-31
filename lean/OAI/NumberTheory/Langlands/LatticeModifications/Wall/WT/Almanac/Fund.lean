module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UniformAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open Topology.Langlands

open AG AG.Space Lab Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    [ChowBM R.k] [Biv (Space R.k)]
    {p : WT.Almanac R} {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}

/-- Uniform fund: with fixed price budget for the principal width, the
same coin scheme and same tariff cost can be met for any eligible
dial. The width index type need not have bounded size. -/
def Almanac.Fund (p : Almanac R) (A : Ordnance S)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) (M : ℝ) : Prop :=
  ∀ ⦃a⦄ (x : Input S i a), ∃ U O n t, ∃ s : ℝ,
    IsCO U ∧ Patrol U O ∧ A.D.plaques.Colorable U (O \ U) ∧
    RateTag.j t = j ∧ 0 < s ∧
    ∀ {σ : Type} [Finite σ] (d : Dial S σ), d.Valid → d.Riches M →
      ∃ w, p.sign A d i j e x w ∧ w.U = U ∧ w.O = O ∧ w.sectors.card = n ∧
        w.q.dir.Cheap w.script t s (w.q.dir.old.vec 1)

namespace Almanac.Fund
variable {M : ℝ} (h : p.Fund A i j e M) (c : p.Good A) [R.Valid] (C : Canvas A.D)
include h c

lemma wide_bound {a} (x : Input S i a) (T : Tariff) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {σ : Type} [Finite σ] (d : Dial S σ), d.Valid → d.Riches M →
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
        0 < r → (∀ u, r ≤ y u) →
          ‖wide (p.sign A d i j e) μ C x‖ ≤ K * m / r ^ j := by
  obtain ⟨U,O,n,t,s,co,pal,col,tj,sp,mine⟩ := h x
  obtain ⟨K,hK,k⟩ := coin_extension R.Haar co pal col
  have nn := T.bill_nonneg t sp.le
  refine ⟨K * (n * T.bill t s), by positivity, ?_⟩
  intro σ _ d hd riches μ y m r hm f rp ry
  obtain ⟨w,hw,rfl,rfl,rfl,hs⟩ := mine d hd riches
  have H := c.room d hd i j e
  have v := H.valid _ _ hw
  have le : w.q.dir.cone.Le (r • (w.q.dir.old.vec 1)) (w.q.dir.old.vec y) := by
    unfold Le
    rw [← map_smul, ← map_sub]
    exact w.healthy.valid.safe.nn (orthant_le.mpr (show r • (1 : σ → ℝ) ≤ y from
      fun u => by simpa using ry u))
  obtain ⟨g,l,-,r⟩ := k _ (v.add hm) _ fun _ hc => v.bound f ((hs.smul rp).mono le) hc
  have u : w.Receipt μ g := fun _ co _ hc => r _ co hc.1 _ hc.2
  refine (C.norm_wider_le _).trans ?_
  rw [H.amount_eq hm x hw u]
  rw [Tariff.bill_mul,tj] at l
  exact l.trans_eq (by ring)

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma bound (z) (T : Tariff) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {σ : Type} [Finite σ] (d : Dial S σ), d.Valid → d.Riches M →
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
        0 < r → (∀ u, r ≤ y u) →
          ‖strike C (p.sign A d i j e) μ z‖ ≤ K * m / r ^ j := by
  induction z using induction_inject C with
  | g a x y =>
    obtain ⟨K,hK,b⟩ := h.wide_bound c C x T
    refine ⟨K * ‖y‖, by positivity, ?_⟩
    intro _ _ d v r _ _ _ _ t f hr hp
    rw [(c.room d v i j e).strike_inject C t]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (b d v r t f hr hp) y).trans_eq (by ring)
  | z => exact ⟨0, le_rfl, by intros; simp⟩
  | add x y b k =>
    obtain ⟨K,hK,b⟩ := b
    obtain ⟨L,hL,k⟩ := k
    refine ⟨K+L, by positivity, ?_⟩
    intro _ _ d v r _ _ _ _ t f hr hp
    rw [map_add, add_mul, add_div]
    exact (norm_add_le ..).trans (add_le_add (b d v r t f hr hp) (k d v r t f hr hp))
  | smul s x b =>
    obtain ⟨K,hK,b⟩ := b
    refine ⟨‖s‖ * K, by positivity, ?_⟩
    intro _ _ d v r _ _ _ _ t f hr hp
    rw [map_smul, norm_smul, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (b d v r t f hr hp) (norm_nonneg _)

end Almanac.Fund
end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
