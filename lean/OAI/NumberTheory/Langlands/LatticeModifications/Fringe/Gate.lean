module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Spark

/-!
# Reading successive line obstructions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k}

open Algebra.Langlands.Resultant
variable {p d : ℕ}

/-- At each step, a residue must vanish to continue elimination.
No coherence on failures required. -/
def Gate (p : ℕ) (L : Fin d → Line X) (Bad : Dot X → Prop) : Prop :=
  ∃ R : (x : Dot X) → (Fin d → k) → (i : Fin d) → (L i).sheaf.obj x → Prop,
    (∀ x v i, ∀ a b, R x v i a → R x v i b → a = b) ∧
    (∀ x, Bad x ↔ ∃ v, v ≠ 0 ∧ ∀ i, R x v i 0) ∧
    (∀ q : X.Pt, ∃ (c : Chart X) (e : ∀ i, (L i).Frame c.x)
        (f : (c.A →ₐ[k] k) → Rows (Fin d) (Fin d) k),
      q ∈ c.range ∧ Regular p f ∧
        ∀ x φ (h : X.map φ c.x = x) v i,
          (∀ j < i, f φ.hom v j = 0) →
            R x v i (((e i).map φ h).coeffL.symm (f φ.hom v i)))

namespace Gate

variable {L : Fin d → Line X} {Bad : Dot X → Prop}

/-- `Gate` turns the bad locus into homogeneous equations. -/
theorem spark (h : Gate p L Bad) : Spark p (Fin d) (roll L) Bad := by
  obtain ⟨R, uniq, detects, loc⟩ := h
  let P (x : Dot X) (e : ∀ i, (L i).Frame x) (f : Rows (Fin d) (Fin d) k) :=
    ∀ v i, (∀ j < i, f v j = 0) → R x v i ((e i).coeffL.symm (f v i))
  have pre {x e f} (h : P x e f) v (S : Fin d → Prop)
      (down : ∀ i, S i → ∀ j < i, S j) :
      (∀ i, S i → f v i = 0) ↔ (∀ i, S i → R x v i 0) := by
    constructor
    · intro hf i hi
      have r := h v i (fun j k => hf j (down i hi j k))
      rwa [hf i hi, map_zero] at r
    · intro hr i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        intro hi
        have r := h v i (fun j k => ih j k (down i hi j k))
        have e := uniq _ _ _ _ _ r (hr i hi)
        exact (LinearEquiv.map_eq_zero_iff _).mp e
  refine ⟨fun x a f => ∃ e, rollFrame e = a ∧ P x e f, ?_, ?_, ?_⟩
  · rintro x a f ⟨e, -, hf⟩
    rw [detects]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [funext_iff]
    simpa using (pre hf v (fun _ => True) (by simp)).symm
  · rintro x a f b g ⟨e,rfl,hf⟩ ⟨e',rfl,hg⟩
    let t : Fin d → kˣ := fun i => ((e i).ratio (e' i))⁻¹
    refine ⟨t, ?_, ?_⟩
    · dsimp only [t]
      rw [Finset.prod_inv_distrib, inv_inv, ← rollFrame_scale]
      simp [Line.Frame.scale_ratio]
    · intro v i hi
      have down (j : Fin d) (h : j < i) (l : Fin d) (k : l < j) := k.trans h
      have hj := (pre hg v (· < i) down).mpr ((pre hf v _ down).mp hi)
      have eq := uniq _ _ _ _ _ (hg v i hj) (hf v i hi)
      calc
        _ = (e' i).coeff ((e' i).coeffL.symm (g v i)) :=
            ((e' i).coeffL.apply_symm_apply _).symm
        _ = _ := by
            rw [eq, ← (e i).scale_ratio (e' i), Line.Frame.coeff_scale]
            change ↑(t i) * (e i).coeffL _ = _
            rw [LinearEquiv.apply_symm_apply]
  · intro q
    obtain ⟨c,e,f,hq,reg,h⟩ := loc q
    exact ⟨c,rollFrame e,f,hq,reg,fun _ _ _ => ⟨_, (rollFrame_map ..).symm, h _ _ _⟩⟩

end Gate

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
