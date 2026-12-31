module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual

/-!
# Raw level change orientations
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)

lemma card_entry : Fintype.card S.Entry = S.nEntries := by
  unfold Entry
  rw [Fintype.card_sigma,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,Block.Idx,Block.count,Block.Factors,nEntries,Profile.nEntries,
    Finset.sum_add_distrib,pow_two,mul_comm,mul_left_comm]

lemma overhead_dim (l : ℕ) :
    S.overhead l + S.dim = (Fintype.card (S.Full l) : ℤ) := by
  rw [overhead_add_dim]
  unfold Full
  rw [Fintype.card_prod,Fintype.card_fin,card_entry,Nat.cast_mul,mul_comm]

lemma overhead_eq (l : ℕ) [NeZero l] :
    S.overhead l = (Fintype.card (S.Wing l) : ℤ) := by
  have h := S.overhead_dim l
  rw [card_full] at h
  omega

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable {m l : ℕ} [NeZero m] [NeZero l]

def forgetOp (h : (m : ℕ∞) ≤ l) : Op (S.forget h) :=
  (S.atlasOp m).divide rfl (S.atlasOp l)

end Shape

section
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {X Y Z : Space k} {u : Y ⟶ X} {v : Z ⟶ Y} {w : Z ⟶ X}
  {a : Op (toPt X)} {b : Op (toPt Y)} {c : Op (toPt Z)}
  {α : Op u} {β : Op v} {i j : ℤ}

structure Sound (a : Op (toPt X)) (b : Op (toPt Y)) (α : Op u) : Prop where
  base : BRep (toPt X)
  rep : BRep u
  eval : a.thenAs α (show u ≫ _ = toPt Y from rfl) = b

namespace Sound

lemma divide (u : Y ⟶ X) (ha : a.Strong i) (hb : b.Strong j) :
    Sound a b (a.divide (g := u) rfl b) := by
  have r : BRep u := ha.rep.of_comp hb.rep
  exact ⟨ha.rep,r,ha.then_divide r rfl b⟩

lemma degree (e : Sound a b α) (ha : a.Strong i) (hb : b.Strong j) :
    α.HasDegree (j-i) :=
  ha.reflect_degree e.rep (e := (show u ≫ _ = toPt Y from rfl))
    (by rw [e.eval]; exact hb.degree)

lemma unique {α' : Op u} (e : Sound a b α) (ha : a.Strong i) (e' : Sound a b α') :
    α = α' :=
  ha.cancel e.rep _ (e.eval.trans e'.eval.symm)

lemma trans (e : Sound a b α) (f : Sound b c β) (p : v ≫ u = w) :
    Sound a c (α.thenAs β p) where
  base := e.base
  rep := p ▸ f.rep.comp e.rep
  eval := by
    rw [← Op.assoc _ _ _ e.base e.rep f.rep (show u ≫ _ = toPt Y from rfl)
      (show v ≫ _ = toPt Z from rfl),e.eval,f.eval]
end Sound
end

namespace Shape
variable {R : Roster} (S : Shape R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [AngleLaw R] {m l : ℕ} [NeZero m] [NeZero l]

lemma atlas_strong (l : ℕ) [NeZero l] :
    (S.atlasOp l).Strong (-S.overhead l - S.dim) := by
  rw [← neg_add',overhead_dim]
  exact AngleLaw.atlas ..

lemma sound_forget (h : (m : ℕ∞) ≤ l) :
    Sound (S.atlasOp m) (S.atlasOp l) (S.forgetOp h) :=
  .divide _ (S.atlas_strong _) (S.atlas_strong _)

lemma forgetOp_degree (h : (m : ℕ∞) ≤ l) :
    (S.forgetOp h).HasDegree (S.overhead m - S.overhead l) := by
  convert (S.sound_forget h).degree (S.atlas_strong _) (S.atlas_strong _) using 1
  omega

lemma forgetOp_comp {l' : ℕ} [NeZero l'] (h : (m : ℕ∞) ≤ l) (h' : (l : ℕ∞) ≤ l') :
    (S.forgetOp h).thenAs (S.forgetOp h')
      (Space.hom_ext (fun _ x => forget_forget x h' h)) =
      S.forgetOp (h.trans h') :=
  ((S.sound_forget h).trans (S.sound_forget h') _).unique
    (S.atlas_strong _) (S.sound_forget _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
