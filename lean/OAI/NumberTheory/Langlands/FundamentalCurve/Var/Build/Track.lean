module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Tracking subobjects and arrows in ranked ultralimit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac

open Filter Topology

variable {I : Type}

abbrev plan (R : Arith) (U : UFrame I) := U.ranked fun _ ↦ R.N

variable [Serre.Available.{0}]

abbrev World (R : Arith) (U : UFrame I) := (plan R U).cat

variable {R : Arith} {U : UFrame I} {X Y Z W : World R U}

/-- Generic object at a tick. -/
abbrev gen (X : World R U) (i : I) := R.nGen (X.rep i)

lemma tendsto_len (X : World R U) :
    Tendsto (fun i ↦ len R.G (gen X i)) U.f (𝓝 (len _ X)) :=
  U.ranked_transfers _ X

/-- Arrow is induced by raw sequence with given generic fibers. -/
def Arrow (f : Mor X Y) (p : ∀ i, Mor (gen X i) (gen Y i)) : Prop :=
  ∃ a, (plan R U).map X Y a = f ∧ (fun i ↦ R.nGen.map (a i)) = p

/-- Tracks on generic fibers (eventually). -/
def Track (S : Sb X) (s : ∀ i, Sb (gen X i)) : Prop :=
  ∃ a, (plan R U).sub X a = S ∧ ∀ᶠ i in U.f, R.nGen.sub (a i) = s i

namespace Track

variable {S T : Sb X} {s t : ∀ i, Sb (gen X i)}

lemma of_raw (X : World R U) (a) :
    Track ((plan R U).sub X a) (fun i ↦ R.nGen.sub (a i)) :=
  ⟨a,rfl, Eventually.of_forall fun _ ↦ rfl⟩

lemma congr (h : Track S s) (e : ∀ᶠ i in U.f, s i = t i) : Track S t :=
  let ⟨_,a,h⟩ := h
  ⟨_,a,(h.and e).mono fun _ ⟨h,g⟩ ↦ h.trans g⟩

lemma congr_all (h : Track S s) (e : ∀ i, s i = t i) : Track S t :=
  h.congr (Eventually.of_forall e)

lemma le (h : Track S s) (g : Track T t) (l : ∀ᶠ i in U.f, s i ≤ t i) : S ≤ T := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,g⟩ := g
  apply ULPlan.sub_mono_ae
  filter_upwards [h,g,l] with i x y l
  exact R.faithful_nGen.sub_le_sub.mp (by rw [x,y]; exact l)

lemma eq (h : Track S s) (g : Track T t) (l : ∀ᶠ i in U.f, s i = t i) : S = T :=
  (h.le g (l.mono fun _ ↦ Eq.le)).antisymm (g.le h (l.mono fun _ ↦ Eq.ge))

lemma rank (h : Track S s) : Tendsto (fun i ↦ rk (s i)) U.f (𝓝 (rk S)) := by
  obtain ⟨a,rfl,h⟩ := h
  apply ((U.ranked_transfers _).sb X a).congr'
  filter_upwards [h] with i e
  rw [← e]
  exact (R.scales_nGen.sb_eq _).symm

lemma top (X : World R U) : Track (⊤ : Sb X) (fun _ ↦ ⊤) :=
  ⟨_, ULPlan.sub_top .., Eventually.of_forall fun _ ↦ R.nGen.sub_top⟩

lemma bot (X : World R U) : Track (⊥ : Sb X) (fun _ ↦ ⊥) :=
  ⟨_, ULPlan.sub_bot .., Eventually.of_forall fun _ ↦ R.nGen.sub_bot⟩

lemma inf (h : Track S s) (g : Track T t) :
    Track (S ⊓ T) (fun i ↦ s i ⊓ t i) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,g⟩ := g
  refine ⟨_, ULPlan.sub_inf .., ?_⟩
  filter_upwards [h,g] with i x y
  rw [R.exact_nGen.sub_inf, x,y]

lemma sup (h : Track S s) (g : Track T t) :
    Track (S ⊔ T) (fun i ↦ s i ⊔ t i) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,g⟩ := g
  refine ⟨_, ULPlan.sub_sup .., ?_⟩
  filter_upwards [h,g] with i x y
  rw [R.exact_nGen.sub_sup, x,y]

lemma push (h : Track S s) {f : Mor X Y} {p} (g : Arrow f p) :
    Track (f.push S) (fun i ↦ (p i).push (s i)) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  refine ⟨_, ULPlan.sub_push .., ?_⟩
  filter_upwards [h] with i x
  rw [R.exact_nGen.sub_push, x]

lemma pull (h : Track S s) {f : Mor Y X} {p} (g : Arrow f p) :
    Track (f.pull S) (fun i ↦ (p i).pull (s i)) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  refine ⟨_, ULPlan.sub_pull .., ?_⟩
  filter_upwards [h] with i x
  rw [R.exact_nGen.sub_pull, x]

end Track

section
omit [Serre.Available] in
lemma generic_tensor [Arith.NeutralTensor R] {A B : R.N} (a : Sb A) (b : Sb B) :
    R.nGen.sub (a.tensor b) = (R.nGen.sub a).tensor (R.nGen.sub b) :=
  (R.nGenT.sub_tensor R.exact_nGen.rightExact a b).trans (Mor.aid_push _)

lemma Track.tensor [Arith.NeutralTensor R] {S : Sb X} {T : Sb Y} {s t}
    (h : Track S s) (g : Track T t) :
    Track (S.tensor T) (fun i ↦ (s i).tensor (t i)) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,g⟩ := g
  refine ⟨_, ULPlan.sub_tensor .., ?_⟩
  filter_upwards [h,g] with i x y
  rw [generic_tensor,x,y]

end

namespace Arrow

variable {f : Mor X Y}

lemma id (X : World R U) : Arrow (aid X) (fun _ ↦ aid _) :=
  ⟨_, ULPlan.map_aid .., funext fun _ ↦ R.nGen.map_aid _⟩

lemma seq {g : Mor Y Z} {p q} (h : Arrow f p) (k : Arrow g q) :
    Arrow (f ≫ₐ g) (fun i ↦ p i ≫ₐ q i) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨_, ULPlan.map_seq .., funext fun _ ↦ R.nGen.map_seq ..⟩

variable [Arith.NeutralTensor R]

lemma tensor {g : Mor Z W} {p q} (h : Arrow f p) (k : Arrow g q) :
    Arrow (f ⊗ₐ g) (fun i ↦ p i ⊗ₐ q i) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  refine ⟨_, ULPlan.map_tensor .., funext fun i ↦ ?_⟩
  exact Arith.Bundle.map_tensor (R.ofN (X.rep i)) (R.ofN (Z.rep i))
    (R.ofN (Y.rep i)) (R.ofN (W.rep i)) _ _

lemma wl {p} (h : Arrow f p) (Z : World R U) :
    Arrow (Z ◁ₐ f) (fun i ↦ gen Z i ◁ₐ p i) :=
  (id Z).tensor h

lemma wr {p} (h : Arrow f p) (Z : World R U) :
    Arrow (f ▷ₐ Z) (fun i ↦ p i ▷ₐ gen Z i) :=
  h.tensor (id Z)

lemma tAssoc_hom (X Y Z : World R U) :
    Arrow (tAssoc X Y Z).hom
      (fun i ↦ (tAssoc (gen X i) (gen Y i) (gen Z i)).hom) :=
  ⟨_, ULPlan.map_tAssoc_hom .., funext fun i ↦
    Arith.Bundle.map_tAssoc_hom
      (R.ofN (X.rep i)) (R.ofN (Y.rep i)) (R.ofN (Z.rep i))⟩

lemma tAssoc_inv (X Y Z : World R U) :
    Arrow (tAssoc X Y Z).inv
      (fun i ↦ (tAssoc (gen X i) (gen Y i) (gen Z i)).inv) :=
  ⟨_, ULPlan.map_tAssoc_inv .., funext fun i ↦
    Arith.Bundle.map_tAssoc_inv
      (R.ofN (X.rep i)) (R.ofN (Y.rep i)) (R.ofN (Z.rep i))⟩

lemma tBraid_hom (X Y : World R U) :
    Arrow (tBraid X Y).hom
      (fun i ↦ (tBraid (gen X i) (gen Y i)).hom) :=
  ⟨_, ULPlan.map_tBraid_hom .., funext fun i ↦
    Arith.Bundle.map_tBraid_hom
      (R.ofN (X.rep i)) (R.ofN (Y.rep i))⟩

lemma tBraid_inv (X Y : World R U) :
    Arrow (tBraid X Y).inv
      (fun i ↦ (tBraid (gen X i) (gen Y i)).inv) :=
  ⟨_, ULPlan.map_tBraid_inv .., funext fun i ↦
    Arith.Bundle.map_tBraid_inv
      (R.ofN (X.rep i)) (R.ofN (Y.rep i))⟩

lemma tLUnit_hom (X : World R U) :
    Arrow (tLUnit X).hom
      (fun i ↦ (tLUnit (gen X i)).hom) :=
  ⟨_, ULPlan.map_tLUnit_hom .., funext fun i ↦
    Arith.Bundle.map_tLUnit_hom
      (R.ofN (X.rep i))⟩

lemma tLUnit_inv (X : World R U) :
    Arrow (tLUnit X).inv
      (fun i ↦ (tLUnit (gen X i)).inv) :=
  ⟨_, ULPlan.map_tLUnit_inv .., funext fun i ↦
    Arith.Bundle.map_tLUnit_inv
      (R.ofN (X.rep i))⟩

lemma tRUnit_hom (X : World R U) :
    Arrow (tRUnit X).hom
      (fun i ↦ (tRUnit (gen X i)).hom) :=
  ⟨_, ULPlan.map_tRUnit_hom .., funext fun i ↦
    Arith.Bundle.map_tRUnit_hom
      (R.ofN (X.rep i))⟩

lemma tRUnit_inv (X : World R U) :
    Arrow (tRUnit X).inv
      (fun i ↦ (tRUnit (gen X i)).inv) :=
  ⟨_, ULPlan.map_tRUnit_inv .., funext fun i ↦
    Arith.Bundle.map_tRUnit_inv
      (R.ofN (X.rep i))⟩

end Arrow

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
