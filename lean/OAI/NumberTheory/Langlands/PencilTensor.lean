module

public import OAI.NumberTheory.Langlands.Pencil.PencilArray
import OAI.NumberTheory.Langlands.Pencil.PencilEstimate
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.BiproDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Algebra.Group.Commute.Hom

/-! # Amplifying the pencil estimate -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D]

theorem JointMono.map {X Y : C} {I : Type*} [Finite I] {s : I → Mor X Y}
    (h : JointMono s) {F : AF C D} (hf : F.LeftExact) :
    JointMono (fun i => F.map (s i)) := by
  intro x hx
  classical
  have step (S : Finset I) :
      ∃ U : Sb X, (∀ i ∈ S, U ≤ (s i).ker) ∧ x ∈ F.sub U := by
    induction S using Finset.induction_on with
    | empty => exact ⟨⊤, by simp, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨U,hu,hx'⟩ := ih
      refine ⟨U ⊓ (s i).ker, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|h'
        · exact inf_le_right
        · exact inf_le_left.trans (hu j h')
      rw [hf.sub_inf, hf.sub_ker, Sb.mem_inf, Mor.mem_ker]
      exact ⟨hx', hx i⟩
  let := Fintype.ofFinite I
  obtain ⟨U,hu,hx'⟩ := step Finset.univ
  have bot : U = ⊥ := le_bot_iff.mp fun y hy =>
    Sb.mem_bot.mpr (h y fun i => Mor.mem_ker.mp (hu i (Finset.mem_univ i) hy))
  simpa [bot] using hx'

namespace Pencil

open CategoryTheory.Langlands

variable {M : Type*} [CommSemiring M] [PartialOrder M] (ℓ : Length C M)

private theorem ker_iso {A B X Y : C} (f : Mor A B) (g : Mor X Y)
    (i : IsoA A X) (j : IsoA B Y) (h : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    ℓ.sb f.ker = ℓ.sb g.ker := by
  rw [← j.hom_monic.ker_seq f, h, Mor.ker_seq, ← ℓ.sb_push_monic i.hom_monic,
    Mor.push_pull, i.hom_epic.range, inf_top_eq]

variable [Tensor C] {X Y L : C}

theorem Power.length (tensor : ∀ X Y, ℓ (X ⊗ₒ Y) = ℓ X * ℓ Y)
    {n} (h : Power L n X) : ℓ X = ℓ L ^ n := by
  induction h with
  | one => rw [pow_one]
  | left _ ih => rw [tensor, ih, pow_succ']
  | right _ ih => rw [tensor, ih, pow_succ]

/-- Pencil conjugacy in the parameter factor respects kernel length. -/
private theorem conjugate {d : ℕ} {A B : C} (s : Fin d → Mor A B) {x : Mor X X} {y : Mor Y Y}
    (e : IsoA X Y) (h : x ≫ₐ e.hom = e.hom ≫ₐ y) :
    ℓ.sb (∑ i : Fin d, s i ⊗ₐ (x ^ (i : ℕ))).ker =
    ℓ.sb (∑ i : Fin d, s i ⊗ₐ (y ^ (i : ℕ))).ker := by
  refine ker_iso ℓ _ _ ((IsoA.refl A).tensor e) ((IsoA.refl B).tensor e) ?_
  have k (n : ℕ) : (x ^ n) ≫ₐ e.hom = e.hom ≫ₐ (y ^ n) := by
    induction n with
    | zero => simp [Mor.one_def]
    | succ n ih =>
      rw [pow_succ, pow_succ, Mor.mul_def, Mor.mul_def, Mor.seq_assoc, ih, ← Mor.seq_assoc, h,
        Mor.seq_assoc]
  rw [Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ ≫ₐ B ◁ₐ e.hom = A ◁ₐ e.hom ≫ₐ _
  rw [tMap_seq_tMap, tMap_seq_tMap, k, Mor.aid_seq, Mor.seq_aid]

variable [TensorExact C] (tensor : ∀ X Y, ℓ (X ⊗ₒ Y) = ℓ X * ℓ Y)
include tensor

private theorem amplify {d : ℕ} {A B : C} (s : Fin d → Mor A B) (t : Mor L L) (Y : C) :
    ℓ.sb (∑ i : Fin d, s i ⊗ₐ ((t ▷ₐ Y) ^ (i : ℕ))).ker =
    ℓ.sb (∑ i : Fin d, s i ⊗ₐ (t ^ (i : ℕ))).ker * ℓ Y := by
  let p := ∑ i : Fin d, s i ⊗ₐ (t ^ (i : ℕ))
  have k : ℓ.sb (p ▷ₐ Y).ker = ℓ.sb p.ker * ℓ Y := by
    have e := (tRight_exact Y).leftExact
    change ℓ.sb ((tRight Y).map _).ker = _
    rw [← e.sub_ker]
    exact (ℓ.isIso (e.objComp_isIso p.ker)).symm.trans (tensor _ _)
  refine Eq.trans (ker_iso ℓ _ _ (tAssoc ..) (tAssoc ..) ?_).symm k
  dsimp only [p]
  rw [sum_tMap, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have pow : (t ^ (i : ℕ)) ▷ₐ Y = (t ▷ₐ Y) ^ (i : ℕ) :=
    map_pow ((tRight Y).endHom L) ..
  rw [tAssoc_nat, pow]

variable [IsOrderedAddMonoid M]

theorem amplified {t : Mor L L} (ht : t.Diffuse)
    (E : ℕ → C) {d : ℕ} (s : (j : ℕ) → Fin d → Mor (E j) (E (j+1)))
    (hm : ∀ j, JointMono (s j))
    (hc : ∀ j i k, s j i ≫ₐ s (j+1) k = s j k ≫ₐ s (j+1) i)
    (n : ℕ) :
    n • (ℓ.sb (∑ i : Fin d, s 0 i ⊗ₐ (t ^ (i : ℕ))).ker * ℓ L ^ n) ≤
      (d-1) • (ℓ (E 0) * ℓ L ^ (n+1)) := by
  obtain ⟨X, r, hx, comm, diff, slots⟩ := replicas ht n
  let p := fun j a => ∑ i : Fin d, s j i ⊗ₐ (r a ^ (i : ℕ))
  have eq (a) : ℓ.sb (p 0 a).ker =
      ℓ.sb (∑ i : Fin d, s 0 i ⊗ₐ (t ^ (i : ℕ))).ker * ℓ L ^ n := by
    obtain ⟨Y,e,hy,h⟩ := slots a
    unfold p
    rw [conjugate ℓ _ e h, amplify ℓ tensor, hy.length ℓ tensor]
  have h := estimate ℓ (E := fun j => E j ⊗ₒ X) p ?_
    (fun j i => s j i ▷ₐ X) (fun j => (hm j).map (tRight_exact X).leftExact)
    (fun j a => E (j+1) ◁ₐ r a) ?_
    (fun j a b => (comm a b).map ((tLeft (E (j+1))).endHom X)) ?_ Finset.univ
  · simpa only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      tensor, hx.length ℓ tensor] using h
  · intro j a b
    simp only [p, Mor.sum_seq, Mor.seq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [tMap_seq_tMap, tMap_seq_tMap, hc, ← Mor.mul_def, ← Mor.mul_def,
      ((comm b a).pow_pow ..).eq]
  · intro j a b hab
    rw [← tMap_sub]
    exact ((tLeft _).map_isIso (diff _ _ hab)).monic
  · intro j a
    refine Finset.sum_congr rfl fun i _ => ?_
    have pow : E (j+1) ◁ₐ (r a ^ (i : ℕ)) = (E (j+1) ◁ₐ r a) ^ (i : ℕ) :=
      map_pow ((tLeft _).endHom X) ..
    rw [← pow, wr_seq_wl]
