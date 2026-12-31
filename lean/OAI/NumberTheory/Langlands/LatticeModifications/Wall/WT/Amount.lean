module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Receipt

/-!
# The calibrated amount at bounded input
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}
    [BM (Space R.k)] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {μ : (A.alcove d).Stamp}

def amount (p : Prescription A σ i) (μ : (A.alcove d).Stamp)
    (x : Input S i a) : A.D.plaques.weights →L[ℂ] ℂ :=
  Classical.epsilon fun f => ∃ w, p x w ∧ w.Receipt μ f

namespace Chamber
variable (H : Chamber A d i j e p) (t : (A.alcove d).Trusted μ)
include H t

lemma relation (x y z : Input S i a) (q : ℚ)
    (h : Negligible j e (x - (y + q • z)))
    {u v w} (hx : p x u) (hy : p y v) (hz : p z w)
    {f g k} (hf : u.Receipt μ f) (hg : v.Receipt μ g)
    (hk : w.Receipt μ k) : f = g + (q : ℂ) • k := by
  apply (H.mix _ _ _ q h hx hy hz).ext
  rintro V co c ⟨uc,vc,wc,m⟩ hs
  let s := u.sectors ∪ v.sectors ∪ w.sectors
  rw [add_apply, smul_apply, smul_eq_mul,
    hf.read (H.valid _ _ hx) t co uc (s := s)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    hg.read (H.valid _ _ hy) t co vc (s := s)
      (Finset.subset_union_right.trans Finset.subset_union_left),
    hk.read (H.valid _ _ hz) t co wc (s := s) Finset.subset_union_right,
    mul_left_comm (q : ℂ), ← mul_add, Finset.mul_sum (a := (q : ℂ)), ← Finset.sum_add_distrib]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun δ _ => (m δ).price t)

variable [R.Valid]

lemma got (x : Input S i a) :
    ∃ w, p x w ∧ w.Receipt μ (amount p μ x) := by
  refine Classical.epsilon_spec (p := fun f => ∃ w, p x w ∧ w.Receipt μ f) ?_
  obtain ⟨w,hw,-⟩ := H.supply x
  obtain ⟨f,hf⟩ := (H.valid _ _ hw).receipt t
  exact ⟨f,w,hw,hf⟩

lemma amount_eq (x : Input S i a)
    {w} (hw : p x w) {f} (hf : w.Receipt μ f) :
    amount p μ x = f := by
  obtain ⟨u,hu,h⟩ := H.got t x
  have r := H.relation t x x x 0 (.inl (by simp)) hu hw hw h hf hf
  erw [Rat.cast_zero, zero_smul ℂ f, add_zero] at r; exact r

lemma receipt (x : Input S i a)
    {w} (hw : p x w) : w.Receipt μ (amount p μ x) := by
  obtain ⟨f,hf⟩ := (H.valid _ _ hw).receipt t
  exact (H.amount_eq t x hw hf).symm ▸ hf


lemma amount_relation (x y z : Input S i a) (q : ℚ)
    (h : Negligible j e (x - (y + q • z))) :
    amount p μ x = amount p μ y + (q : ℂ) • amount p μ z := by
  obtain ⟨u,hu,hx⟩ := H.got t x
  obtain ⟨v,hv,hy⟩ := H.got t y
  obtain ⟨w,hw,hz⟩ := H.got t z
  exact H.relation t x y z q h hu hv hw hx hy hz

lemma amount_add (x y : Input S i a) :
    amount p μ (x+y) = amount p μ x + amount p μ y := by
  rw [H.amount_relation t (x+y) x y 1 (.inl (by simp)), Rat.cast_one, one_smul]

lemma amount_zero :
    amount p μ (0 : Input S i a) = 0 := by
  have h := H.amount_add t (a := a) 0 0
  rwa [add_zero, left_eq_add] at h

lemma amount_vanish {x : Input S i a} (h : Negligible j e x) :
    amount p μ x = 0 := by
  rw [H.amount_relation t x 0 0 1 (by simpa using h), H.amount_zero t, Rat.cast_one,
    one_smul, add_zero]

end Chamber
end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
