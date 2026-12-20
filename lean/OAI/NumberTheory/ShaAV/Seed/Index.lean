module

public import OAI.NumberTheory.ShaAV.Seed.Index.Interface
import OAI.NumberTheory.ShaAV.Seed.Index.Small
import OAI.NumberTheory.ShaAV.Twist.Class
import OAI.NumberTheory.ShaAV.AG.CI.BaseFree

namespace SAV
open Index

private lemma spans (X : PV) :
    ∃ a : ℕ, ∀ D, 0 < D → Spans X D (a * D) := by
  obtain ⟨a, h, ha⟩ := X.exists_baseFree_mixed
  refine ⟨a, fun D hD => ⟨hD, Nat.le_mul_of_pos_left D h, ?_⟩⟩
  intro f d hd hf hn
  exact ha hD hd le_rfl hf (fun x => ⟨x, hn x⟩)

/-- Polynomial index bound. -/
public theorem indexTheory : IndexTheory where
  index X _ := by
    classical
    obtain ⟨C, hC⟩ := small X (spans X)
    use C
    intro F K _ hF T d S u hne hp hcut hstable
    obtain ⟨Z, -, ⟨x, hx⟩, fin, card, stable⟩ :=
      hC hF T d S u hne hp hcut hstable
    let t := fin.toFinset.image (u + ·)
    have ht : t.card ≤ Z.ncard := Finset.card_image_le.trans (Z.ncard_eq_toFinset_card fin).ge
    apply T.not_hard K t (u + x)
    · intro g hg
      exact Finset.mem_image.mpr
        ⟨_, fin.mem_toFinset.mpr (stable g hg x hx), by abel⟩
    · exact_mod_cast Nat.mul_lt_mul_of_pos_left (ht.trans_lt card)
        (Module.finrank_pos (R := ℚ) (M := K))

end SAV
