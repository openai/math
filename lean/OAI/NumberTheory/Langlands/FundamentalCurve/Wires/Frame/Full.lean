module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rank

/-!
# A live corner idempotent generates 1 stably
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

open Mor

private def SpannedBy (Z Y : W.C) : Prop :=
  ∀ (S X : W.C) (ok : Mor X X → Prop),
    (∀ f g, ok f → ok g → ok (f+g)) →
    (∀ (a : Mor X (Y ⊗ₒ S)) (b : Mor _ X),
      W.score.Strict a → W.score.Strict b → ok (a ≫ₐ b)) →
    ∀ (a : Mor X (Z ⊗ₒ S)) (b : Mor _ X),
      W.score.Strict a → W.score.Strict b → ok (a ≫ₐ b)

variable [W.Laws]

private theorem span (Y : W.C) (n : ℕ) :
    ∃ Z, (n:ℝ) * W.size Y ≤ W.size Z ∧ SpannedBy Z Y := by
  induction n with
  | zero => exact ⟨Y, by simpa using W.size_nonneg Y, fun _ _ _ _ h => h⟩
  | succ n ih =>
    obtain ⟨Z,hz,h⟩ := ih
    refine ⟨bip Z Y, ?_, ?_⟩
    · rw [W.size_bip, Nat.cast_succ, add_mul, one_mul]
      gcongr
    · intro S X ok add base a b ha hb
      have idS := (W.clear_aid S).strict
      let l := (bip.fst ≫ₐ bip.inl : Mor (bip Z Y) (bip Z Y)) ▷ₐ S
      let r := (bip.snd ≫ₐ bip.inr : Mor (bip Z Y) (bip Z Y)) ▷ₐ S
      have eq : l + r = aid _ := by
        unfold l r
        rw [← add_tMap, bip.total, tMap_aid]
      rw [show a ≫ₐ b = a ≫ₐ (l+r) ≫ₐ b by rw [eq, aid_seq],
        add_seq, seq_add]
      apply add
      · unfold l
        rw [wr_seq, seq_assoc, ← seq_assoc a]
        exact h S X ok add base _ _
          (ha.seq ((W.clear_fst Z Y).strict.tensor idS))
          (((W.clear_inl Z Y).strict.tensor idS).seq hb)
      · unfold r
        rw [wr_seq, seq_assoc, ← seq_assoc a]
        exact base _ _ (ha.seq ((W.clear_snd Z Y).strict.tensor idS))
          (((W.clear_inr Z Y).strict.tensor idS).seq hb)

/-- Some amplification of a strict corner is full: any additive predicate on
endomorphisms containing all strict multiples of the idempotent contains the identity. -/
theorem full {X Y : W.C} (hint : W.ClearRoom)
    (c : Corner X Y) (hc : c.Valid (fun _ _ => W.score.Strict)) (hY : 0 < W.size Y) :
    ∃ S : W.Live, ∀ ok : Mor (X ⊗ₒ S.1) (X ⊗ₒ S.1) → Prop,
      (∀ f g, ok f → ok g → ok (f + g)) →
      (∀ a b, W.score.Strict a → W.score.Strict b → ok (a ≫ₐ c.e ▷ₐ S.1 ≫ₐ b)) →
      ok (aid _) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (W.size X / W.size Y)
  obtain ⟨Z,hz,h⟩ := span Y n
  obtain ⟨S,d,hi,hp⟩ := hint (((div_lt_iff₀ hY).mp hn).le.trans hz)
  refine ⟨S, fun ok add mul => ?_⟩
  rw [← d.ip]
  refine h S.1 _ ok add ?_ _ _ hi.strict hp.strict
  intro a b ha hb
  let c' := c.pad S.1
  have idS := (W.clear_aid S.1).strict
  rw [show a ≫ₐ b = (a ≫ₐ c'.i) ≫ₐ c'.e ≫ₐ c'.p ≫ₐ b by
        rw [seq_assoc, c'.i_e_seq, c'.ip_seq],
      show c'.e = c.e ▷ₐ S.1 from c.pad_e _]
  exact mul _ _ (ha.seq (hc.i.tensor idS)) ((hc.p.tensor idS).seq hb)
