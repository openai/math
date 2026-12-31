module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hot
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Thermal readings: prediction and complements
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Real

section Prediction

variable {A B X Y : Alphabet}

theorem uniform (p : Port A B) : (FinLaw.unif B).map p.get = FinLaw.unif A := by
  obtain ⟨R,g,rfl⟩ := p.exists_gate
  change (FinLaw.unif B).map (Prod.fst ∘ (g.toEquiv.symm)) = _
  rw [FinLaw.map_comp, FinLaw.map_unif_equiv, FinLaw.unif_prod, FinLaw.map_fst_prod]

lemma predict_pre {X Y : Type} [Sub Y] (p : Port A B)
    {x : A → X} {y : A → Y} {e : ℝ} (h : Tile.Predicted (FinLaw.unif A) y x e) :
    Tile.Predicted (FinLaw.unif B) (fun b => y (p.get b)) (fun b => x (p.get b)) e := by
  obtain ⟨f,h⟩ := h
  rw [← uniform p,FinLaw.entropy_map] at h
  exact ⟨f,h⟩

lemma cond_pre {X Y : Type} (p : Port A B) (x : A → X) (y : A → Y) :
    (FinLaw.unif B).condEntropy (fun b => y (p.get b)) (fun b => x (p.get b)) =
      (FinLaw.unif A).condEntropy y x := by
  rw [← uniform p, FinLaw.condEntropy_map]

lemma predict_via {X Y Z A : Type} [Sub Y] {law : FinLaw A}
    {x : A → X} {y : A → Y} {e : ℝ} (h : Tile.Predicted law y x e)
    {z : A → Z} (r : Z → X) (eq : ∀ a, r (z a) = x a) :
    Tile.Predicted law y z e := by
  obtain ⟨f,h⟩ := h
  refine ⟨fun b => f (r b),?_⟩
  simpa only [eq] using h

variable {S : Static} {C : Climate S}

lemma pair_predict [EN.PredictionResults] (h : C.Valid) [AddCommGroup Y]
    {p : Port X A} {q : Port Y A} {u e : ℝ} (hu : 0 ≤ u)
    (g : Tile.Predicted (FinLaw.unif A) q.get p.get e) :
    u^2 * (log (Nat.card Y) - 2*e) ≤ pairing (C.tag p u) (C.tag q u) := by
  obtain ⟨f,g⟩ := g
  rw [sq]
  exact predict_hot h p q hu hu f g

lemma dist_predict [EN.PredictionResults] (h : C.Valid) [AddCommGroup Y]
    {p : Port X A} {q : Port Y A} {u e : ℝ} (hu : 0 ≤ u)
    (g : Tile.Predicted (FinLaw.unif A) q.get p.get e)
    (size : Nat.card X = Nat.card Y) :
    dist (C.tag p u) (C.tag q u) ^ 2 ≤ 4 * (u^2 * e) := by
  obtain ⟨f,g⟩ := g
  rw [dist_comm]
  exact predict_near h p q hu f size g

lemma pair_upper [EN.InformationBoundResults] (h : C.Valid)
    (p : Port X A) (q : Port Y A) {u : ℝ} (hu : 0 ≤ u) :
    pairing (C.tag p u) (C.tag q u) ≤
      u^2 * (log (Nat.card Y) - (FinLaw.unif A).condEntropy q.get p.get) := by
  have := h.cone
  rw [pairing_comm, pair_tags h _ _ hu hu, ← sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have le := EN.pairing_tag_le h.hasRate q.piece p.piece
  rw [show (q.piece : A → Y) = q.get from funext q.piece_apply,
      show (p.piece : A → X) = p.get from funext p.piece_apply,
      FinLaw.mutualInfo_eq,FinLaw.entropy,uniform q,FinLaw.shannon_unif,one_mul] at le
  exact le

end Prediction

section Joint

variable {S : Static} {C : Climate S} (h : C.Valid)
  {X Y A B : Alphabet}

include h

lemma split_tag (p : Port (X.prod Y) A) (u : ℝ) :
    C.tag p u = C.tag ((Port.left _ _).trans p) u + C.tag ((Port.right _ _).trans p) u := by
  rw [Climate.tag_trans, Climate.tag_trans]
  conv_lhs => rw [Climate.tag,h.thermal_prod]
  rw [h.tag_eq, h.tag_eq, h.run_embed_add]

lemma split_left (p : Port (X.prod Y) A) (u : ℝ) :
    C.tag p u + C.tag ((Port.right _ _).trans p) (-u) =
      C.tag ((Port.left _ _).trans p) u := by
  have a := (Port.apart _ _).post p
  have e : a.pair = p := by ext; simp
  rw [h.tag_cancel_joint a,e]

lemma turn_tag (e : A ≃ B) (u : ℝ) :
    C.tag (turn (X := A) (Y := B) e) u = C.thermal A u :=
  h.run_thermal_gate ⟨_,trivial⟩ _

open EN

/-- Inserting a fresh hot tag then cooling the whole letter is the
same as cooling just the left letter in the original tag. -/
lemma hot_spare (p : Port X A) (B : Alphabet) (u : ℝ) :
    C.tag (p.prod (.refl B)) u + C.thermal (A.prod B) (-u) =
      S.run (.left ..) (C.tag p u + C.thermal A (-u)) := by
  have := h.cone
  rw [split_tag h, Port.left_prod,Port.right_prod,Climate.tag_trans,Climate.tag_trans,
    Climate.tag_refl,h.thermal_prod,h.tag_eq]
  unfold Climate.tag Climate.thermal
  rw [← h.embed_tens, ← h.embed_tens, ← h.embed_coneAdd,
      coneAdd_tens,coneAdd_anchor (anchor C.G B u) (-u),warm_anchor,add_neg_cancel,anchor_zero,
      h.embed_tens_zero,h.embed_coneAdd]

/-- Prediction by a hot reading and an independent spare word yields
a pairing lower bound against the cooled reading. -/
lemma spare_predict [EN.PredictionResults] [AddCommGroup Y]
    {p : Port X A} {q : Port Y (A.prod B)} {u e : ℝ} (hu : 0 ≤ u)
    (g : Tile.Predicted (FinLaw.unif _) q.get (p.prod (.refl B)).get e) :
    -(u^2 * (2*e)) ≤ pairing (S.run (.left ..) (C.tag p u + C.thermal A (-u))) (C.tag q u) := by
  rw [← hot_spare h, ← Score2.coneAdd_eq]
  refine le_trans ?_ (pairing_coneAdd_ge ..)
  rw [pairing_comm (C.thermal ..), h.pairing_tag_thermal]
  linarith only [pair_predict h hu g]

end Joint

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
