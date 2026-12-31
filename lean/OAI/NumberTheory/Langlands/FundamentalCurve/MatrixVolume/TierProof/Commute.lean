module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TierProof.Flatten
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TierProof.Reissue
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Eliminate

/-! Commute elimination with arbitrary shortenings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace TierProof

open Tip Rows

variable (L : Laws A a V)


include L in
private lemma receipt [Fintype ι] [DecidableEq ι] (hd : Herm A D) {N : ι → ℕ}
    {k : ℕ} {e : Fin k ↪ Copies N} {j : Fin k}
    (f : τ ≃ KeptBy e j) (u : κ → ι) (r : Rows n κ τ) {x : τ} (hx : f x = last e j)
    (hf : ∀ y, many N N (f y).val = Ticket.map u (r y)) (s : Sq n Unit) :
    V.v (shorten a (leaves a N D) e j s) =
      V.v (bump a (r.mat a ((D-1).submatrix u u)) x (-exitLength a s k j)) := by
  classical
  rw [← L.perm f (herm_shorten (herm_leaves hd a N) a e j s),shorten,leaves_eq,
      bump_sub f.injective hx]
  congr 2
  ext y z : 1
  simp only [mat,submatrix_apply,of_apply]
  rw [hf,hf]
  split_ifs with h h' h'
  · rfl
  · exact (h' (f.injective (Subtype.ext h))).elim
  · exact (h (by rw [h'])).elim
  · rfl

private lemma kept_split (g : κ ⊕ τ ≃ ι) {k : ℕ} {e : Fin k ↪ ι} {d : Fin k ↪ κ}
    (h : ∀ j, e j = g (.inl (d j))) (j : Fin k) :
    ∃ f : KeptBy d j ⊕ τ ≃ KeptBy e j, ∀ y, (f y).val = g (y.map Subtype.val id) := by
  let f (y : KeptBy d j ⊕ τ) : KeptBy e j :=
    ⟨g (y.map Subtype.val id), by
      simp only [h,g.injective.eq_iff]
      cases y with
      | inl y => exact fun _ he => y.property _ (Sum.inl.inj he)
      | inr y => exact fun _ he => (Sum.inr_ne_inl he).elim⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, fun _ => rfl⟩
  · intro y z h
    have he : y.map Subtype.val id = z.map Subtype.val id :=
      g.injective (congrArg Subtype.val h)
    exact Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩ he
  · rintro ⟨y,hy⟩
    obtain ⟨(z|z),rfl⟩ := g.surjective y
    · exact ⟨.inl ⟨z,fun j he => hy _ (by rw [h,he])⟩,rfl⟩
    · exact ⟨.inr z,rfl⟩

include L in
lemma commute [Fintype ι] [Fintype κ] [Fintype τ] {u : κ → ι} {v : τ → ι}
    (he : Function.Bijective (Sum.elim u v)) (hd : Herm A D)
    (pc : Pos (D.submatrix v v)) {C δ : ℝ} (hc : 0 ≤ C) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ N : ι → ℕ, (∀ i, n₀ ≤ N (v i)) →
    ∀ {k : ℕ} (e : Fin k ↪ Copies N) (d : Fin k ↪ Copies (N ∘ u)),
      (∀ j, e j = splitCopies he N (.inl (d j))) →
    ∀ j s, let q : ℝ := N (u (d j).1)
      q * (1 + -exitLength a s k j) ≤ C →
      |q * V.v (shorten a (leaves a N D) e j s) -
        factor a (D.submatrix v v) *
          (q * V.v (shorten a (leaves a (N ∘ u) (residual D u v)) d j s))|
        ≤ δ * factor a (D.submatrix v v) := by
  classical
  obtain ⟨m,hm⟩ := eliminate_layout L he (isCompact_singleton (x := D))
    (by simpa) (Fintype.card κ + (C+1)) hδ
  refine ⟨m,?_⟩
  intro N hn k e d h j s q hw
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (d j).2.isLt)
  let r : Rows n κ (KeptBy d j) := (many (N ∘ u) (N ∘ u)) ∘ Subtype.val
  let r' := r.run (N ∘ v) (N ∘ v)
  have hr : Ok A r := fun _ => Ticket.ok_basic ..
  have hr' : Ok A r' := hr.run _ _
  let x := last d j
  have hx : r x = .basic (d j).1 (Real.sqrt q)⁻¹ 1 := rfl
  have hx' : r' (.inl x) = .basic (.inl (d j).1) (Real.sqrt q)⁻¹ 1 := rfl
  obtain ⟨f,hf⟩ := kept_split (splitCopies he N) h j
  have hf' : f (.inl x) = last e j := Subtype.ext ((hf _).trans (h j).symm)
  have hd' := herm_resid hd u pc
  rw [receipt L hd f (Sum.elim u v) r' hf' (by intro y; rw [hf]; cases y <;> rfl),
      receipt L hd' (Equiv.refl (KeptBy d j)) id r (x := x) rfl (fun _ => rfl),
      rescale L ((hd.sub Herm.one).submatrix _) hr' hq hx',
      rescale L ((hd'.sub Herm.one).submatrix _) hr hq hx]
  unfold r'
  rw [← run_swap]
  exact hm D rfl hd (N ∘ v) hn _ _ (bound_swap L Subtype.val_injective _ _ _ hc hw)

end TierProof
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
