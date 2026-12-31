module

public import OAI.NumberTheory.Langlands.Probe.TriSum
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Split telescopes

Suppose after applying some exact `F`, a sequence becomes ind-constant,
exhibited by factorizations `F(X n) ⟶ J ⟶ F(X (n+1))`
composing also to identities in the other order.
Then its telescope in a triangle category exists and maps to `J`,
provided `F` preserves countable coproducts.
This is an elementary consequence of the usual id-minus-transition description.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u v

open CategoryTheory Limits
open scoped ZeroObject
open TriCat

variable {C : TriCat.{u}} {D : TriCat.{v}} {X : ℕ → C} {S : C}
  {ι : ∀ n, X n ⟶ S} {d : S ⟶ S} {f : ∀ n, X n ⟶ X (n+1)}

private theorem cocone
    (hd : ∀ n, ι n ≫ d = ι n - f n ≫ ι (n+1)) {T : C} {t : S ⟶ T}
    (ht : C.tri d t) (n : ℕ) : f n ≫ ι (n+1) ≫ t = ι n ≫ t := by
  symm
  apply sub_eq_zero.mp
  rw [← Category.assoc, ← Preadditive.sub_comp, ← hd, Category.assoc, ht.comp, comp_zero]

private theorem desc
    (hι : IsSum ι) (hd : ∀ n, ι n ≫ d = ι n - f n ≫ ι (n+1))
    {T : C} {t : S ⟶ T} (ht : C.tri d t)
    {W : C} (φ : ∀ n, X n ⟶ W) (hφ : ∀ n, f n ≫ φ (n+1) = φ n) :
    ∃ k : T ⟶ W, ∀ n, ι n ≫ t ≫ k = φ n := by
  obtain ⟨g, hg⟩ := hι.desc φ
  have e : d ≫ g = 0 := by
    refine hι.ext fun n => ?_
    rw [← Category.assoc, hd, Preadditive.sub_comp, Category.assoc, hg, hg, hφ,
      comp_zero, sub_self]
  obtain ⟨k, hk⟩ := ht.desc e
  exact ⟨k, by rwa [hk]⟩

private theorem left_inv
    (hι : IsSum ι) (hd : ∀ n, ι n ≫ d = ι n - f n ≫ ι (n+1))
    {J : C} (p : ∀ n, X n ⟶ J) (q : ∀ n, J ⟶ X (n+1))
    (hp : ∀ n, p n ≫ q n = f n) (hq : ∀ n, q n ≫ p (n+1) = 𝟙 J) :
    ∃ g : S ⟶ S, d ≫ g = 𝟙 S := by
  let a : ℕ → (J ⟶ S) := Nat.rec 0 (fun n a => a + q n ≫ ι (n+1))
  have ha (n : ℕ) : a (n+1) = a n + q n ≫ ι (n+1) := rfl
  obtain ⟨g, hg⟩ := hι.desc fun n => ι n - p n ≫ a n
  refine ⟨g, hι.ext fun n => ?_⟩
  rw [Category.comp_id, ← Category.assoc, hd, Preadditive.sub_comp, Category.assoc, hg, hg,
    Preadditive.comp_sub, ← hp, Category.assoc, Category.assoc,
    ← Category.assoc _ (p _), hq, Category.id_comp, ha, Preadditive.comp_add]
  abel

private theorem split_iso
    (hι : IsSum ι) (hd : ∀ n, ι n ≫ d = ι n - f n ≫ ι (n+1))
    {T : C} {t : S ⟶ T} (ht : C.tri d t)
    {J : C} (p : ∀ n, X n ⟶ J) (q : ∀ n, J ⟶ X (n+1))
    (hp : ∀ n, p n ≫ q n = f n) (hq : ∀ n, q n ≫ p (n+1) = 𝟙 J) :
    ∃ e : T ≅ J, ∀ n, ι n ≫ t ≫ e.hom = p n := by
  obtain ⟨u, hu⟩ := desc hι hd ht p fun n => by
    rw [← hp, Category.assoc, hq, Category.comp_id]
  let v : J ⟶ T := q 0 ≫ ι 1 ≫ t
  have hv (n : ℕ) : q n ≫ ι (n+1) ≫ t = v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← cocone hd ht (n+1), ← hp, Category.assoc, ← Category.assoc (q n), hq,
        Category.id_comp]
  refine ⟨⟨u, v, ?_, ?_⟩, hu⟩
  · obtain ⟨s, hs⟩ := ht.splits (left_inv hι hd p q hp hq)
    have he : t ≫ u ≫ v = t := hι.ext fun n => by
      rw [← Category.assoc t, ← Category.assoc, hu, ← hv n, ← Category.assoc,
        hp, cocone hd ht]
    rw [← Category.id_comp (u ≫ v), ← hs, Category.assoc, he]
  · unfold v
    rw [Category.assoc, Category.assoc, hu, hq]

theorem NatSumOver.split_tel {F : C ⥤ D} (h : NatSumOver F) (hex : Exact F)
    (f : ∀ n, X n ⟶ X (n+1))
    {J : D} (p : ∀ n, F.obj (X n) ⟶ J) (q : ∀ n, J ⟶ F.obj (X (n+1)))
    (hp : ∀ n, p n ≫ q n = F.map (f n)) (hq : ∀ n, q n ≫ p (n+1) = 𝟙 J) :
    ∃ T : C, ∃ i : ∀ n, X n ⟶ T, ∃ e : F.obj T ≅ J,
      (∀ n, f n ≫ i (n+1) = i n) ∧
      (∀ n, F.map (i n) ≫ e.hom = p n) ∧
      (∀ {W : C} (φ : ∀ n, X n ⟶ W), (∀ n, f n ≫ φ (n+1) = φ n) →
        ∃ k : T ⟶ W, ∀ n, i n ≫ k = φ n) := by
  obtain ⟨S, ι, hs, hs'⟩ := h.sum X
  obtain ⟨d, hd⟩ := hs.desc fun n => ι n - f n ≫ ι (n+1)
  obtain ⟨T, t, ht⟩ := C.cone d
  have hd' (n : ℕ) : F.map (ι n) ≫ F.map d =
      F.map (ι n) - F.map (f n) ≫ F.map (ι (n+1)) := by
    rw [← F.map_comp, hd, h.sub, F.map_comp]
  obtain ⟨e, he⟩ := split_iso (f := fun n => F.map (f n)) hs' hd' (hex ht) p q hp hq
  refine ⟨T, fun n => ι n ≫ t, e, cocone hd ht, fun n => ?_, ?_⟩
  · rw [F.map_comp, Category.assoc, he]
  · intro W φ hφ
    obtain ⟨k, hk⟩ := desc hs hd ht φ hφ
    exact ⟨k, fun n => by rw [Category.assoc, hk]⟩

end OAI.NumberTheory.Langlands.Probe
