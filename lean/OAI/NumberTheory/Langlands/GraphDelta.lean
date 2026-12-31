module

public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Phantom morphisms in quiver diagrams

In a stable target a pointwise split extension of diagrams splits iff its
upper-right error entries are coboundaries. This lets us characterize
injectivity on morphisms of the passage to incoherent diagrams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory DG

lemma TriCat.tri.vertex {K : Shape} {D : DGCat} [Stable D]
    {X Y Z : Diag K D} {f : X ⟶ Y} {g : Y ⟶ Z} (t : (K ⤇ D).triCat.tri f g) (i) :
    D.triCat.tri (atV f i) (atV g i) :=
  (vert D i).exact t

namespace DG.Graph

variable (Q : Graph) {D : DGCat}

open Category Preadditive Limits

local notation "DD" => Diag Q.shape D
local notation "T" => DGCat.triCat (Q.shape ⤇ D)

private def go (X : DD) {i j} (e : Q.edge i j) :=
  X.arm (Q.arrow_gen e)

local notation "g@" => Q.go

private lemma nat {X Y : Diag Q.shape D} (f : X ⟶ Y) {i j} (e : Q.edge i j) :
    g@ X e ≫ atV f j = atV f i ≫ g@ Y e :=
  atV_naturality ..

/-- Every pointwise zero morphism vanishes. -/
def Detect (X Y : DD) : Prop := ∀ f : X ⟶ Y, (∀ i, atV f i = 0) → f = 0

/-- The coboundary map is surjective. -/
def DeltaSurj (X Y : DD) : Prop :=
  ∀ b : ∀ {i j}, Q.edge i j → (X.ob i ⟶ Y.ob j),
    ∃ a : ∀ i, X.ob i ⟶ Y.ob i, ∀ {i j} (e : Q.edge i j),
      a i ≫ Y.arm (Q.arrow_gen e) - X.arm (Q.arrow_gen e) ≫ a j = b e

variable [Stable D] {X Y : Diag Q.shape D}

private def NoExt (X Y : DD) : Prop :=
  ∀ (Z : DD) (f : Y ⟶ Z) (g : Z ⟶ X), (T).tri f g →
    (∀ i, ∃ s, s ≫ atV g i = 𝟙 _) → ∃ s, s ≫ g = 𝟙 _

private lemma detect_right {Y' : DD} (hy : (T).susp Y Y') :
    Q.Detect X Y' ↔ Q.NoExt X Y := by
  constructor
  · intro h Z f g t hs
    obtain ⟨k, u⟩ := t.rot hy
    exact u.zero_iff.2.mp (h _ fun i => (u.vertex i).zero_iff.2.mpr (hs i))
  · intro h f hf
    obtain ⟨Z, g, t⟩ := (T).fiber f
    obtain ⟨k, u⟩ := t.rot' hy
    exact t.zero_iff.2.mpr (h _ _ _ u fun i => (t.vertex i).zero_iff.2.mp (hf i))

private lemma detect_left {X' : DD} (hx : (T).susp X' X) :
    Q.Detect X' Y ↔ Q.NoExt X Y := by
  constructor
  · intro h Z f g t hs
    obtain ⟨k, u⟩ := t.rot' hx
    exact t.splits (u.zero_iff.1.mp (h _ fun i =>
      (u.vertex i).zero_iff.1.mpr ((t.vertex i).splits_iff.mpr (hs i))))
  · intro h f hf
    obtain ⟨Z, g, t⟩ := (T).cone f
    obtain ⟨k, u⟩ := t.rot hx
    exact t.zero_iff.1.mpr (u.splits_iff.mpr (h _ _ _ u fun i =>
      (u.vertex i).splits ((t.vertex i).zero_iff.1.mp (hf i))))

private lemma noExt_of_surj (h : Q.DeltaSurj X Y) : Q.NoExt X Y := by
  intro Z f g t hyp
  choose s hs using hyp
  have err {i j} (e : Q.edge i j) :
      (s i ≫ g@ Z e - g@ X e ≫ s j) ≫ atV g j = 0 := by
    rw [sub_comp, assoc, assoc, hs, comp_id, Q.nat, ← assoc, hs, id_comp, sub_self]
  choose b hb using fun {i j} (e : Q.edge i j) => (t.vertex j).lift (err e)
  obtain ⟨a, ha⟩ := h (@b)
  let c (i) := s i - a i ≫ atV f i
  have natC {i j} (e : Q.edge i j) : g@ X e ≫ c j = c i ≫ g@ Z e := by
    have r : a i ≫ g@ Y e - g@ X e ≫ a j = b e := ha e
    rw [← sub_eq_zero]
    dsimp only [c]
    rw [comp_sub, sub_comp, assoc, ← Q.nat]
    have e' := hb e
    rw [← r, sub_comp, assoc, assoc] at e'
    rw [sub_sub_sub_comm, sub_eq_zero]
    rw [← neg_sub (s i ≫ _), ← e', neg_sub]
  obtain ⟨v, hv⟩ := Q.full (X := X) (Y := Z) c natC
  have iso : IsIso (v ≫ g) := Q.isIso fun i => by
    rw [atV_comp, hv]
    dsimp only [c]
    rw [sub_comp, assoc, (t.vertex i).comp, Limits.comp_zero, sub_zero, hs]
    infer_instance
  exact ⟨inv (v ≫ g) ≫ v, by rw [assoc, IsIso.inv_hom_id]⟩

/-- Given a cone vertexwise projected onto a specified diagram compatibly,
and vertexwise split projections, we can complete to that cone. -/
lemma split_cone {Z : DD} (f : Y ⟶ Z) (a : ∀ i, Z.ob i ⟶ X.ob i)
    (ha : ∀ {i j} (e : Q.edge i j), Z.arm (Q.arrow_gen e) ≫ a j =
      a i ≫ X.arm (Q.arrow_gen e))
    (t : ∀ i, D.triCat.tri (atV f i) (a i))
    (s : ∀ i, ∃ b, b ≫ a i = 𝟙 _) :
    ∃ g : Z ⟶ X, (T).tri f g ∧ ∀ i, atV g i = a i := by
  obtain ⟨W, g, u⟩ := (T).cone f
  choose c hc using fun i => (t i).cone_iso (u.vertex i)
  have natC {i j} (e : Q.edge i j) :
      X.arm (Q.arrow_gen e) ≫ (c j).hom =
        (c i).hom ≫ W.arm (Q.arrow_gen e) := by
    obtain ⟨b, hb⟩ := s i
    apply (show Function.Injective (fun k : X.ob i ⟶ W.ob j => a i ≫ k) from fun x y h => by
      rw [← id_comp x, ← id_comp y, ← hb, assoc, assoc]
      exact congrArg (fun z => b ≫ z) h)
    dsimp only
    rw [← assoc, ← ha, assoc, hc, atV_naturality, ← hc, assoc]
  obtain ⟨d, hd⟩ := Q.full_iso c natC
  refine ⟨g ≫ d.inv, u.of_iso (Iso.refl _) (Iso.refl _) d.symm, fun i => ?_⟩
  rw [atV_comp, ← hc, ← hd, assoc, atV_hom_inv_id, comp_id]

private lemma surj_of_noExt (h : Q.NoExt X Y) : Q.DeltaSurj X Y := by
  intro b
  choose w f g r s t rf gs using fun i => D.triCat.split (Y.ob i) (X.ob i)
  let p (i) := r i - g i ≫ s i ≫ r i
  have fp i : f i ≫ p i = 𝟙 _ := by
    unfold p
    rw [comp_sub, rf, (t i).comp_assoc, zero_comp, sub_zero]
  have sp i : s i ≫ p i = 0 := by
    unfold p
    rw [comp_sub, ← assoc (s i) (g i), gs, id_comp, sub_self]
  let z {i j} (e : Q.edge i j) :=
    (p i ≫ g@ Y e + g i ≫ b e) ≫ f j + g i ≫ g@ X e ≫ s j
  let Z : DD := Q.ofArms w z
  have go {i j} (e : Q.edge i j) : g@ Z e = z e := Q.ofArms_arm w z e
  have natF {i j} (e : Q.edge i j) : g@ Y e ≫ f j = f i ≫ g@ Z e := by
    rw [go]
    unfold z
    rw [comp_add, (t i).comp_assoc, zero_comp, add_zero, ← assoc, comp_add,
      (t i).comp_assoc, zero_comp, add_zero, ← assoc (f i), fp, id_comp]
  have natG {i j} (e : Q.edge i j) : g@ Z e ≫ g j = g i ≫ g@ X e := by
    rw [go]
    unfold z
    rw [add_comp, assoc, (t j).comp, Limits.comp_zero, zero_add, assoc, assoc, gs, comp_id]
  obtain ⟨l, hl⟩ := Q.full (X := Y) (Y := Z) f natF
  obtain ⟨k, u, hk⟩ := Q.split_cone (X := X) l g natG (fun i => by rw [hl]; exact t i)
    (fun i => ⟨s i, gs i⟩)
  obtain ⟨q, hq⟩ := u.splits_iff.mpr (h Z l k u fun i => by rw [hk]; exact ⟨s i, gs i⟩)
  have fq i : f i ≫ atV q i = 𝟙 _ := by rw [← hl, ← atV_comp, hq, atV_id]
  refine ⟨fun i => s i ≫ atV q i, fun {i j} e => ?_⟩
  show (s i ≫ atV q i) ≫ g@ Y e - g@ X e ≫ _ = _
  rw [assoc, ← Q.nat, go]
  unfold z
  rw [add_comp, assoc, fq, comp_id, assoc, assoc, comp_add, comp_add, ← assoc,
    sp, zero_comp, zero_add, ← assoc, gs, id_comp, ← assoc (s i), gs, id_comp,
    add_sub_cancel_right]

lemma detect_iff_right {Y' : DD} (hy : (T).susp Y Y') :
    Q.Detect X Y' ↔ Q.DeltaSurj X Y :=
  (Q.detect_right hy).trans ⟨Q.surj_of_noExt, Q.noExt_of_surj⟩

lemma detect_iff_left {X' : DD} (hx : (T).susp X' X) :
    Q.Detect X' Y ↔ Q.DeltaSurj X Y :=
  (Q.detect_left hx).trans ⟨Q.surj_of_noExt, Q.noExt_of_surj⟩

end DG.Graph
end OAI.NumberTheory.Langlands
