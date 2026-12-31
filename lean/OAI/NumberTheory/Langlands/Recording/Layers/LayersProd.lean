module

public import OAI.NumberTheory.Langlands.BiAF.BiExact
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersPoset
public import Mathlib.Basic.Finite.Prod
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Product gradings

Biexactness suffices. In addition we analyze induced cuts with one
spectator grading factor. The key computation (`peel_step`) says:

Fix layer (i,j). For the induction step (add earlier terms and pull
back), an input cylinder S in the first wire gives exactly
the first-wire step on S plus the kernel of reading in the second wire.
-/

public section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac
open Set

variable {C D E : Ac} {X : C} {Y : D} {I J : Type}

@[expose] def prod (F : BiAF C D E) (P : Layers X I) (Q : Layers Y J) : Layers (F X Y) (I × J) where
  source k := F (P.source k.1) (Q.source k.2)
  obj k := F (P.obj k.1) (Q.obj k.2)
  inc k := F.map (P.inc k.1) (Q.inc k.2)
  read k := F.map (P.read k.1) (Q.read k.2)

variable [Abel C] [Abel D] [Abel E] [Finite I] [Finite J]

variable {F : BiAF C D E} (h : F.Exact) (P : Layers X I) (Q : Layers Y J)

omit [Abel C] [Abel D] in
lemma prod_span_le (s : Set (I × J)) (U : Sb (F X Y)) :
    (prod F P Q).span s ≤ U ↔
      ∀ i j, (i,j) ∈ s → (F.map (P.inc i) (Q.inc j)).range ≤ U := by
  rw [span_le, Prod.forall]
  rfl

include h

private lemma row_span {Y' : D} (g : Mor Y' Y) (s : Set I) (U : Sb (F X Y)) :
    ((F.left X).map g).push ((F.right Y').sub (P.span s)) ≤ U ↔
      ∀ i ∈ s, (F.map (P.inc i) g).range ≤ U := by
  rw [Mor.push_le_iff, ← span_map P (h.right Y'), span_le]
  apply forall₂_congr
  intro i hi
  rw [← Mor.push_le_iff, ← Mor.range_seq, ← F.right_left_map]
  rfl

private lemma row_top (hp : P.span univ = ⊤)
    {Y' : D} (g : Mor Y' Y) (U : Sb (F X Y)) :
    ((F.left X).map g).range ≤ U ↔ ∀ i, (F.map (P.inc i) g).range ≤ U := by
  simpa [hp] using row_span h P g univ U

lemma prod_top (hp : P.span univ = ⊤) (hq : Q.span univ = ⊤) :
    (prod F P Q).span univ = ⊤ := by
  apply top_unique
  rw [← show (Q.map (F.left X)).span univ = ⊤ by rw [span_map _ (h.left _), hq]; simp]
  rw [span_le]
  intro j _
  apply (row_top h P hp (Q.inc j) _).mpr
  intro i
  exact (prod_span_le ..).mp le_rfl i j trivial

private lemma lower_bound (i : I) {Y' : D} (g : Mor Y' Y)
    (a : Set I) (U : Sb (F X Y)) (S : Sb X)
    (hs : (F.right Y).sub S ≤ U)
    (ha : ∀ i' ∈ a, (F.map (P.inc i') g).range ≤ U) :
    (F.right Y').sub ((P.inc i).pull (S ⊔ P.span a)) ≤
      (F.map (P.inc i) g).pull U := by
  rw [(h.right _).sub_pull, (h.right _).sub_sup,
    ← F.right_left_map, Mor.seq_pull]
  apply Mor.pull_mono
  rw [← Mor.push_le_iff, Mor.push_sup]
  exact sup_le (by rw [h.push_right]; exact inf_le_right.trans hs)
    ((row_span h P ..).mpr ha)

lemma step_lower (i : I) (j : J) (S : Sb X) (s : Set (I × J))
    (a : Set I) (b : Set J)
    (ha : ∀ i' ∈ a, (i',j) ∈ s) (hb : ∀ j' ∈ b, (i,j') ∈ s) :
    (F.right _).sub ((P.inc i).pull (S ⊔ P.span a)) ⊔
      (F.left _).sub ((Q.inc j).pull (Q.span b)) ≤
        (F.map (P.inc i) (Q.inc j)).pull
          ((F.right Y).sub S ⊔ (prod F P Q).span s) := by
  have hr := (prod_span_le (F := F) P Q s _).mp (le_sup_right (a := (F.right Y).sub S))
  refine sup_le (lower_bound h P i _ _ _ _ le_sup_left (fun i' hi => hr _ _ (ha i' hi))) ?_
  rw [← bot_sup_eq (Q.span b)]
  exact lower_bound h.flip Q j (P.inc i) b _ ⊥ (by simp) (fun j' hj => hr _ _ (hb j' hj))

lemma step_upper (i : I) (j : J) (S : Sb X) (s : Set (I × J))
    (a : Set I) (b : Set J)
    (hs : ∀ i' j', (i',j') ∈ s → i' ∈ a ∨ j' ∈ b) :
    (F.map (P.inc i) (Q.inc j)).pull
        ((F.right Y).sub S ⊔ (prod F P Q).span s) ≤
      (F.right _).sub ((P.inc i).pull (S ⊔ P.span a)) ⊔
        (F.left _).sub ((Q.inc j).pull (Q.span b)) := by
  rw [← h.pull_sup]
  apply Mor.pull_mono
  rw [(h.right _).sub_sup, sup_assoc]
  apply sup_le_sup_left
  rw [prod_span_le]
  intro i' j' hij
  rw [h.range_map]
  rcases hs i' j' hij with ha|hb
  · exact inf_le_left.trans (le_sup_of_le_left
      ((F.right _).sub_mono ((P.span_le ..).mp le_rfl i' ha)))
  · exact inf_le_right.trans (le_sup_of_le_right
      ((F.left _).sub_mono ((Q.span_le ..).mp le_rfl j' hb)))

lemma adapted_prod [PartialOrder I] [PartialOrder J] (hp : P.Adapted) (hq : Q.Adapted) :
    (prod F P Q).Adapted where
  top := prod_top h P Q hp.top hq.top
  epic k := h.map_epic (hp.epic k.1) (hq.epic k.2)
  early := by
    rintro ⟨i,j⟩
    change (F.map (P.read i) (Q.read j)).ker ≤ (F.map (P.inc i) (Q.inc j)).pull _
    have hz := step_lower h P Q i j ⊥ (Iio (i,j)) (Iio i) (Iio j)
      (fun i' (hi : i' < i) => mem_Iio.mpr <| lt_of_le_not_ge ⟨hi.le, le_rfl⟩ (fun h' => hi.not_ge h'.1))
      (fun j' (hj : j' < j) => mem_Iio.mpr <| lt_of_le_not_ge ⟨le_rfl, hj.le⟩ (fun h' => hj.not_ge h'.2))
    simp only [AF.sub_bot, bot_sup_eq] at hz
    rw [h.ker_map]
    exact le_trans (sup_le_sup ((F.right _).sub_mono (hp.early i))
      ((F.left _).sub_mono (hq.early j))) hz
  late := by
    rintro ⟨i,j⟩
    change (F.map (P.inc i) (Q.inc j)).pull _ ≤ (F.map (P.read i) (Q.read j)).ker
    have hz := step_upper h P Q i j ⊥ (Ici (i,j))ᶜ (Ici i)ᶜ (Ici j)ᶜ
      (fun _ _ he => not_and_or.mp he)
    simp only [AF.sub_bot, bot_sup_eq] at hz
    rw [h.ker_map]
    exact hz.trans (sup_le_sup ((F.right _).sub_mono (hp.late i))
      ((F.left _).sub_mono (hq.late j)))

variable [LinearOrder I] [LinearOrder J]

lemma peel_step (hq : Q.Valid) (i : I) (j : J) (S : Sb X) (s : Set (I × J))
    (h₁ : Iio (i,j) ⊆ s) (h₂ : s ⊆ (Ici (i,j))ᶜ) :
    (F.map (P.inc i) (Q.inc j)).pull
        ((F.right Y).sub S ⊔ (prod F P Q).span s) =
      (F.right _).sub ((P.inc i).pull (S ⊔ P.span (Iio i))) ⊔
        (F.left _).sub (Q.read j).ker := by
  rw [← hq.kernel]
  apply le_antisymm
  · apply step_upper h
    intro i' j' hij
    simpa only [mem_Iio, ← not_le] using not_and_or.mp (h₂ hij)
  · exact step_lower h P Q i j S s _ _
      (fun i' (hi : i' < i) => h₁ <| mem_Iio.mpr <|
        lt_of_le_not_ge ⟨hi.le, le_rfl⟩ (fun h' => hi.not_ge h'.1))
      (fun j' (hj : j' < j) => h₁ <| mem_Iio.mpr <|
        lt_of_le_not_ge ⟨le_rfl, hj.le⟩ (fun h' => hj.not_ge h'.2))

lemma cut_reindex_prod {K : Type} [LinearOrder K] [Finite K]
    (e : K ≃ I × J) (he : Monotone e.symm) (hq : Q.Valid) (k : K) (S : Sb X) :
    ((prod F P Q).reindex e).cut k ((F.right Y).sub S) =
      (F.right (Q.obj (e k).2)).sub (P.cut (e k).1 S) := by
  rw [cut, span_reindex]
  have he' := he.strictMono_of_injective e.symm.injective
  have h₁ : Iio (e k) ⊆ e '' Iio k := fun p hp =>
    ⟨e.symm p, by simpa using he' hp, e.apply_symm_apply _⟩
  have h₂ : e '' Iio k ⊆ (Ici (e k))ᶜ := by
    rintro _ ⟨k',hk',rfl⟩ hle
    exact not_le_of_gt (mem_Iio.mp hk') (by simpa using he hle)
  change (F.map (P.read (e k).1) (Q.read (e k).2)).push
    ((F.map (P.inc (e k).1) (Q.inc (e k).2)).pull _) = _
  rw [peel_step h P Q hq (e k).1 (e k).2 S _ h₁ h₂, Mor.push_sup,
    h.push_map_right _ (hq.epic _)]
  apply sup_eq_left.mpr
  rw [Mor.push_le_iff]
  exact le_trans (by rw [h.ker_map]; exact le_sup_right) (Mor.ker_le_pull ..)

end OAI.NumberTheory.Langlands.Recording.Layers
