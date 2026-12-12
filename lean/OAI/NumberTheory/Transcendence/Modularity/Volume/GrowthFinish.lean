module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthAug

/-! # Conclusion of volume growth

The assembly step for growth on the auxiliary deformation space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Nat (Primes)
open Arith Arith.Local Filter Pat

section Aux

variable [Packets] [Weighted] [GLq.Theory]
variable {p : Primes} {ρ : Res p} {P : Panel}
variable {F : CoeffField p} [FiniteDimensional ℚ_[p] F]
variable {m c b h s C x u : ℕ} {L : ℕ → ℕ}
variable {Q : Finset Primes} (d : Pair p u Q)

local notation "O" => integers F


variable [Fintype (Base ρ P x)] [DecidableEq (Base ρ P x)]
variable [Fintype (d.Aux ρ P x)] [Nonempty (d.Aux ρ P x)]

theorem Pair.wide {R : CNL O} {z : R} (hρ : ρ.Good) (ht : P.Tame p)
    (hx : 0 < x)
    (hd : ∀ (T : Type) [CommRing T] [IsLocalRing T] [Algebra O T],
      Dense (2*m) c (factor (2*m) c h s L) x O T → Deep R b x T)
    (hk : Reaches F x) (hz : Stable R z x)
    (hh : Cheap O ρ P h x) (hs : Loss ρ P m C s)
    (hu : depth (2*m) c h s x ≤ u)
    (hQ : Q.card = m) (hf : P.Fresh p Q)
    (S : Finset (Base ρ P x)) (hc : D x ^ 3 ≤ c * S.card)
    (hg : ∀ i ∈ S, ∀ q ∈ Q, 1 ≤ ‖(base i).gap q‖ * (p.val : ℝ)^C)
    (htr : HasTrace F L Q (d.systems ρ P x) (d.mult ρ P x)) :
    Wide b z x (d.systems ρ P x) := by
  subst m
  have ha (j : d.Aux ρ P x) := (d.samples hf hρ j).attach
  have hr (j) := (ha j).reduce
  have := tester.finite O (fun j => (ha j).continuous)
  have := tester.isLocalRing O hr
  obtain ⟨τ,hτ,hn⟩ := htr
  have hτ' : Formula _ τ := fun χ t => (hτ χ t).trans (finsum_eq_sum_of_fintype _)
  refine (hd _ ?_).wide (duality_of_trace _ τ hτ' d.mult_pos) hk z hz
  obtain ⟨y,hy⟩ := d.cheap_lift hf hh
  rw [tester.tiny_eq_maximalIdeal O hr] at hn
  have hj : Fintype.card (Slots Q) = 2 * Q.card := by simp [Slots,mul_comm]
  have hi : Function.Injective (algebraMap O (Qpbar p)) :=
    fun _ _ e => Subtype.ext (Subtype.ext e)
  refine dense_of_trace hx hj hu L τ (gaps O Q _) hn (d.recur hf hρ ht hi _ ha hτ')
    (fun i => tester.eval O _ (d.embed hf i)) (weight Q.card)
    (d.aug hf ht hρ hτ') S hc ?_ y hy
  intro i hi
  rw [eval_gaps]
  exact hs i Q rfl (hg i hi)

end Aux

theorem assemblyStep [Packets] [Weighted] [GLq.Theory]
    [MixedTate.Modular.Weight.Theory] [Counts] [PanelTraces] [Height] [CNL.VolumeLoss] :
    GrowthTheory := by
  classical
  constructor
  intro p ρ hρ P hP ho
  filter_upwards [hP.trace hρ, largeCoeff_fd p] with F htr hF
  obtain ⟨L,htr⟩ := htr
  intro b m C R hR hi hdim z
  have ht := hP.tame
  obtain ⟨A,hA⟩ := ho.cubic_lower hρ hP
  obtain ⟨h,hh⟩ := cheap (integers F) hρ ht
  obtain ⟨s,hs⟩ := loss ρ ht m C
  let c := A*C
  filter_upwards [eventually_gt_atTop 0,
    eventually_deep (2*m) c b (factor (2*m) c h s L) R hi (by push_cast; exact hdim),
    eventually_reaches (F := F), eventually_stable z] with x hx hd hk hz
  let : Fintype (Base ρ P x) := (ht.systems_finite ..).fintype
  have hbase : D x ^ 3 ≤ A * Fintype.card (Base ρ P x) := by
    rw [mul_comm, Set.fintypeCard_eq_ncard]
    exact hA _
  have : Nonempty (Base ρ P x) :=
    Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left ((show 0 < D x ^ 3 by
      unfold D; positivity).trans_le hbase))
  refine ⟨depth (2*m) c h s x + 1, Base ρ P x, inferInstance, Subtype.val, base,
    inferInstance, sample_base hρ, ?_⟩
  intro Q hQ hf hc S hS hg
  have hS' : D x ^ 3 ≤ c * S.card := by
    rw [show c = A*C from rfl, mul_assoc]
    exact hbase.trans (Nat.mul_le_mul_left A hS)
  obtain ⟨d⟩ := exists_pair hc
  let : Fintype (d.Aux ρ P x) := (ht.twSystems_finite ..).fintype
  have : Nonempty (d.Aux ρ P x) := ⟨d.embed hf Classical.ofNonempty⟩
  exact ⟨d.Aux ρ P x, inferInstance, Subtype.val, d.systems ρ P x, inferInstance,
    d.samples hf hρ,
    d.wide hρ ht hx hd hk hz (hh x hx) hs le_rfl hQ hf S hS' hg
      (htr hf _ _ _ _ fun j => (d.samples hf hρ j).attach)⟩

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
