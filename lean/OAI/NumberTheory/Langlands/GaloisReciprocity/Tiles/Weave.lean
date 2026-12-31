module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
public import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Weaving static flags

Product coordinates for thermal-frame calculations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {A B D E : Alphabet} {S : Static}

/-- Weave two static flags, i.e., form their external sum. -/
def weave (x : S.Flag A) (y : S.Flag B) : S.Flag (A.prod B) :=
  S.run (.left _ _) x + S.run (.right _ _) y

scoped infixr:70 " ⋈ₛ " => weave

section
variable (x x' : S.Flag A) (y y' : S.Flag B)

lemma weave_zero : x ⋈ₛ (0 : S.Flag B) = S.run (.left _ _) x :=
  S.screen.adjoin_zero x

lemma zero_weave : (0 : S.Flag A) ⋈ₛ y = S.run (.right _ _) y :=
  S.screen.zero_adjoin y

lemma weave_add : x ⋈ₛ y + x' ⋈ₛ y' = (x + x') ⋈ₛ (y + y') :=
  (S.screen.adjoin_add x x' y y').symm

lemma weave_scale (c : ℝ) : (x ⋈ₛ y).scale c = x.scale c ⋈ₛ y.scale c :=
  (S.screen.adjoin_scale x y c).symm

lemma run_weave (p : Port A D) (q : Port B E) :
    S.run (p.prod q) (x ⋈ₛ y) = S.run p x ⋈ₛ S.run q y :=
  S.screen.run_prod_adjoin ..

lemma weave_assoc (z : S.Flag D) :
    S.run (Lab.Gate.assoc A B D).port ((x ⋈ₛ y) ⋈ₛ z) = x ⋈ₛ y ⋈ₛ z :=
  S.screen.assoc_adjoin ..

lemma weave_assoc' (z : S.Flag D) :
    S.run (Lab.Gate.assoc A B D).symm.port (x ⋈ₛ y ⋈ₛ z) = (x ⋈ₛ y) ⋈ₛ z := by
  rw [← weave_assoc, Rack.run_port_symm]

lemma weave_swap :
    S.run (Lab.Gate.swap A B).port (x ⋈ₛ y) = y ⋈ₛ x :=
  S.swap_adjoin ..

lemma dist_weave : dist (x ⋈ₛ y) (x' ⋈ₛ y) = dist x x' :=
  S.screen.dist_adjoin_left ..

end

lemma weave_zero_zero :
    (0 : S.Flag A) ⋈ₛ (0 : S.Flag B) = 0 := by
  rw [zero_weave, Rack.run_zero]

/-- Embedded physical endpoint. -/
def Placed (C : Climate S) (x : S.Flag A) : Prop := ∃ t, C.embed t = x

variable {C : Climate S} (h : C.Valid)

lemma placed_thermal (A : Alphabet) (t : ℝ) : Placed C (C.thermal A t) :=
  ⟨_, rfl⟩

include h

lemma placed_zero (A : Alphabet) : Placed C (0 : S.Flag A) :=
  ⟨_, h.embed_zero A⟩

lemma placed_tag (p : Port A B) (t : ℝ) : Placed C (C.tag p t) :=
  ⟨_, (h.tag_eq p t).symm⟩

variable {x x' : S.Flag A} {y y' : S.Flag B}

lemma Placed.run (p : Port A B) (hx : Placed C x) : Placed C (S.run p x) := by
  obtain ⟨_, rfl⟩ := hx
  exact ⟨_, (h.run_embed ..).symm⟩

lemma Placed.weave (hx : Placed C x) (hy : Placed C y) : Placed C (x ⋈ₛ y) := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  exact ⟨_, h.embed_tens ..⟩

lemma pairing_weave (hx : Placed C x) (hy : Placed C y)
    (hx' : Placed C x') (hy' : Placed C y') :
    pairing (x ⋈ₛ y) (x' ⋈ₛ y') = pairing x x' + pairing y y' := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  obtain ⟨_, rfl⟩ := hx'
  obtain ⟨_, rfl⟩ := hy'
  unfold weave
  rw [← h.embed_tens, ← h.embed_tens,
    h.pairing_embed, h.pairing_embed, h.pairing_embed, EN.pairing_tens]

lemma thermal_weave (A B : Alphabet) (t : ℝ) :
    C.thermal (A.prod B) t = C.thermal A t ⋈ₛ C.thermal B t :=
  h.thermal_prod ..

lemma tag_prod (p : Port A D) (q : Port B E) (t : ℝ) :
    C.tag (p.prod q) t = C.tag p t ⋈ₛ C.tag q t := by
  unfold Climate.tag; rw [thermal_weave h, run_weave]

lemma Placed.cancel (hx : Placed C x) (t : ℝ) :
    x + C.thermal A t + C.thermal A (-t) = x := by
  obtain ⟨_, rfl⟩ := hx
  rw [← h.embed_warm, ← h.embed_warm, EN.warm_neg]

lemma thermal_scale (A : Alphabet) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    (C.thermal A t).scale c = C.thermal A (c*t) := by
  simpa only [Climate.tag_refl] using h.scale_tag (.refl A) t hc

omit h in
lemma tag_left (A B : Alphabet) (t : ℝ) :
    C.tag (.left A B) t = C.thermal A t ⋈ₛ (0 : S.Flag B) := (weave_zero _).symm

omit h in
lemma tag_right (A B : Alphabet) (t : ℝ) :
    C.tag (.right A B) t = (0 : S.Flag A) ⋈ₛ C.thermal B t := (zero_weave _).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
