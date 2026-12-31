module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.BoxCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Selects
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Model
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.LocalPush

/-!
# Selected cost on a monic cover
Class of a chosen factor agrees with selection of the corresponding
generic components, when the remaining factor is invertible there.
Its cost is just the local multiplicity on that factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k]
variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]

lemma bound {X : Space k} {d} (h : BFlat (toPt X) d) : Bound X d := by
  have := h.rep.source
  intro x _
  rw [mem_dimLE]
  simpa [iDim_pt] using h.dim_le x

lemma abs_flat {X Y : Space k} {d} {f : X ⟶ Y} (hf : BFlat f 0) (hy : BFlat (toPt Y) d) :
    BFlat (toPt X) d :=
  (zero_add d) ▸ hf.comp hy

namespace Bin

variable [AmpleAPI] {A : CommAlgCat.{0} k} [QP (Spec A)] {p f g : Polynomial A} {d : ℕ}

lemma reward (mon : p.Monic) (mf : f.Monic) (eq : f * g = p)
    (ha : BSmooth (toPt (Spec A)) d)
    (s : Set (Spec (box p)).Pt)
    (mask : ∀ y, iDim y = (d : ℤ) →
      (form p f ∈ (ptSpec _ y).asIdeal ↔ y ∈ s) ∧
      (form p g ∈ (ptSpec _ y).asIdeal ↔ y ∉ s))
    (x : box p ⟶ baseAlg k) {u : A ⟶ baseAlg k}
    (base : into p ≫ x = u) (zero : x.hom (seed p) = 0) :
    ∃ b, Selects d s (fundamental _) b ∧
      localDegree (π p) (here x) b (fundamental _) = (tr u f).rootMultiplicity 0 := by
  have h : f ∣ p := ⟨_, eq.symm⟩
  have hp := abs_flat (bflat mon) ha.flat
  have hf := abs_flat (bflat mf) ha.flat
  have hi := (incl_closed h).bproper
  have := ha.rep.source
  have := hp.rep.source
  have := hf.rep.source
  refine ⟨push (incl h) (fundamental _), ?_, ?_⟩
  · obtain ⟨j, sq⟩ := trim_open h eq
    have ht := (openImm_toAway (form p g)).bsmooth.flat
    have := ht.rep.source
    apply selects_push hi (bound hp) (fundamental_grade hp) (fundamental_grade hf) ht
    · rw [pull_push sq.flip hi ht, pull_fund (ht.base sq.flip) hf, push_id, pull_fund ht hp]
    · intro y dy m
      rw [away_range, (mask y dy).2]; exact not_not_intro m
    · intro y dy
      exact (mask _ dy).1.mp (mem_trim h y)
  by_cases van : x.hom (form p f) = 0
  · obtain ⟨y, e⟩ := trim_lift h x van
    have seedY : y.hom (seed f) = 0 := by
      rw [← e] at zero
      rw [← trim_seed h]
      exact zero
    have baseY : into f ≫ y = u := by rw [← into_trim h, Category.assoc, e, base]
    have lift : here y ≫ incl h = here x := by rw [← e]; rfl
    rw [localDegree_push_one hi (isolated mon _) _ lift _ _ ha.duality, incl_π,
      cost_ctl (bflat mf) ha, op_cost mf y baseY seedY]
    intro z hz
    have := (incl_closed h).mono
    apply injective_ptMap (incl h)
    rw [hz, ← bpt_comp, lift]
  · rw [localDegree_push_zero hi (isolated mon _) _ _ ha.duality]
    · rw [Polynomial.rootMultiplicity_eq_zero, Nat.cast_zero]
      rw [Polynomial.IsRoot, eval_tr]
      rwa [map_form, base, zero] at van
    · rintro ⟨z, hz⟩
      exact van ((here_zero x _).mp (hz ▸ mem_trim h z))

end Bin
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
