module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# A pricing contract for a pair of capsules
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open CategoryTheory.Langlands

open Filter

variable [GenericKit.{0}] {I : Type*} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    {Z : I → Type*}

/-- Workers can be priced at arbitrarily small tolerance. -/
structure Contract (src res : Capsule C Z) (v : Viewport U) (H : ℝ)
    (claim : (Σ i, Z i) → ℝ → ℝ → Prop) : Prop where
  same : ∀ᶠ i in U.f, src.mass i / src.unit i = res.mass i / res.unit i
  ships (δ : ℝ) : 0 < δ → ∀ᶠ i in U.f, ∃ W e t,
    v.width i * H ≤ W ∧ W ≤ v.W i ∧
    (1 - δ) * (src.unit i / res.unit i) ≤ e ∧
    t ∈ Set.Icc 0 (δ * (v.width i * (src.unit i / res.unit i))) ∧
    Shipment (src.cut i) (res.cut i) (v.width i) W e t (fun x => claim ⟨i,x⟩)

variable {src res : Capsule C Z} {v : Viewport U} {H : ℝ}
    {claim : (Σ i, Z i) → ℝ → ℝ → Prop}


lemma Contract.offers (c : Contract src res v H claim)
    (hs : src.Valid U) (hr : res.Valid U) :
    Quote (src.book hs v) (res.book hr v) H claim := by
  refine ⟨?_, ?_⟩
  · funext z
    apply propext
    simp only [SaleBook.Writes, Capsule.book_load]
    refine exists_congr fun k => eventually_congr ?_
    filter_upwards [c.same] with i hi using by rw [hi]
  intro δ hd hd1
  obtain ⟨k,b⟩ := hr.cut_le
  let p := max 1 (k+k)
  have p1 : 1 ≤ p := le_max_left ..
  have p0 : 0 < p := zero_lt_one.trans_le p1
  filter_upwards [b,c.ships _ (div_pos hd p0)] with i b s
  obtain ⟨W,e,t,h,H',e',t',s⟩ := s
  have r := div_pos (src.unit_pos i) (res.unit_pos i)
  have w := v.width_pos i
  have low : (1-δ) * (src.unit i / res.unit i) ≤ e :=
    le_trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_self hd.le p1) _) r.le) e'
  have he : 0 ≤ e := (mul_nonneg (sub_nonneg.mpr hd1.le) r.le).trans low
  apply (s.invoice he t'.1 w.le h H' b).mono (fun _ => (res.mass_pos _).le)
  · change (1-δ) * ((v.width i * src.unit i)/(v.width i * res.unit i)) ≤ e
    rw [mul_div_mul_left _ _ w.ne']
    exact low

  · refine le_trans (mul_le_mul_of_nonneg_left (show k + k ≤ p from le_max_right ..) t'.1) ?_
    refine le_trans (mul_le_mul_of_nonneg_right t'.2 p0.le) ?_
    rw [mul_right_comm _ _ p, div_mul_cancel₀ _ p0.ne', ← mul_div_assoc]
    exact le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion

