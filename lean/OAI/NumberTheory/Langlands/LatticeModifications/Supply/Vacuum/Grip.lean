module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Ream

/-!
# Separation making ratios small
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {T : Tray} {F : Face} {m : Marker} {C : Tokens} {b : Bank} {R ε : ℝ}

def Grip (T : Tray) (F : Face) (r : RateCard) (ε : ℝ) :=
  ∀ C (m : Marker), C ⊆ T.kit.tokens → m.slots = F.slots → m.word ⊆ C →
    ∀ b : Bank, b.Fits T.kit C m → b.ratio r.scale m ≤ ε

lemma badge_legal (n : T.Names) (m : Marker) (u : m.word ⊆ T.kit.tokens)
    {s} (e : s ∈ m.slots) :
    m.badge s ∈ T.badges :=
  m.plain.badges n u (Marker.badge_mem e)

lemma grip {I : Type} {U : UFrame I} {r : I → RateCard} (n : T.Names)
    (h : T.Prices U r) (ne : F.Nonempty) (pos : 0 < ε) :
    ∀ᶠ i in U.f, Grip T F (r i) ε := by
  let d := ε / (T.kit.tokens.card + 1 : ℝ)
  have dpos : 0 < d := by unfold d; positivity
  have z : ∀ᶠ i in U.f, ∀ x ∈ T.badges, ∀ y ∈ T.badges,
      x.slot = y.slot → T.lags x y → (r i).rate x ≤ d * (r i).rate y := by
    simp only [eventually_all_finset,eventually_all]
    intro x a y b e k
    exact ((h x a y b e k).eventually (gt_mem_nhds dpos)).mono
      fun i g => ((div_lt_iff₀ ((r i).pos y)).mp g).le

  filter_upwards [z,h.sorted] with i g o C m u e a b f
  obtain ⟨s,ms⟩ : m.slots.Nonempty := e.symm ▸ Face.slots_nonempty ne
  let x j := (b.mark j).token s
  have legal j := (b.subset j).trans (f.2.1.trans u)
  have t (j) {k} (p : k ∈ m.slots) : k ∈ (b.mark j).slots := f.1.symm ▸ p
  have word j : x j ∈ b.word j := Marker.token_mem (t j ms)
  have xi : Function.Injective x :=
    fun j k e => by_contra fun d =>
      disjoint_left.mp (b.disjoint d) (word j) (e.symm ▸ word k)
  have size : b.n ≤ T.kit.tokens.card := by
    have sub : univ.image x ⊆ T.kit.tokens := image_subset_iff.mpr fun j _ => legal j (word j)
    simpa [card_image_of_injective _ xi] using card_le_card sub
  have cost j : (r i).scale.unit (b.mark j) ≤ d * (r i).scale.unit m := by
    have slots : (b.mark j).slots = m.slots := f.1
    rw [scale_eq,scale_eq,slots,←mul_prod_erase _ _ ms,←mul_prod_erase m.slots _ ms,
      ←mul_assoc]
    have X {k} (p : k ∈ m.slots) := badge_legal n (b.mark j) (legal j) (t j p)
    have Y {k} (p : k ∈ m.slots) := badge_legal n m (a.trans u) p
    have l {k} (p : k ∈ m.slots) := Tray.lags_pay
      (f.2.2 _ (b.subset j (Marker.token_mem (t j p))) _ (Marker.token_mem p))

    refine mul_le_mul (g _ (X ms) _ (Y ms) rfl (l ms))
      (Finset.prod_le_prod₀ (fun _ _ => (RateCard.pos ..).le) ?_)
      (prod_nonneg (fun _ _ => (RateCard.pos ..).le)) (mul_nonneg dpos.le (RateCard.pos ..).le)
    intro k q
    have p := (mem_erase.mp q).2
    exact o _ (X p) _ (Y p) rfl (l p)
  rw [Bank.ratio,div_le_iff₀ ((r i).scale.unit_pos _)]
  refine le_trans (sum_le_sum fun j _ => cost j) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((r i).scale.unit_pos _).le
  unfold d
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ ε]
  exact mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.mpr size) (by linarith)) pos.le


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
