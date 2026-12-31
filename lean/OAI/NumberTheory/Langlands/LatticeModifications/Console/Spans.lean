module

public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Linear extension from summands
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {C D : Ac} {ι : Type}

/-- Spanning up to retracts of finite sums. -/
def Spans (x : ι → C) : Prop :=
  ∀ Y : C, ∃ (κ : Type) (_ : Fintype κ) (s : κ → ι) (p : ∀ k, Mor Y (x (s k)))
    (q : ∀ k, Mor (x (s k)) Y), ∑ k, p k ≫ₐ q k = aid Y

namespace Spans
variable {x : ι → C} (h : Spans x) (F G : AF C D)
include h

theorem ext_out {Y : C} {A : D} {f g : Mor (F Y) A}
    (e : ∀ i (a : Mor (x i) Y), F.map a ≫ₐ f = F.map a ≫ₐ g) : f = g := by
  obtain ⟨_,_,s,p,q,h⟩ := h Y
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← F.map_aid, ← h, F.map_sum,
    Mor.sum_seq, Mor.sum_seq]
  simp only [F.map_seq, Mor.seq_assoc, e]

theorem extend (m : ∀ i, Mor (F (x i)) (G (x i)))
    (n : ∀ i j (f : Mor (x i) (x j)), F.map f ≫ₐ m j = m i ≫ₐ G.map f) :
    ∃ t : AT F G, ∀ i, t.app (x i) = m i := by
  have lift (Y) : ∃ b : Mor (F Y) (G Y), ∀ i (a : Mor (x i) Y),
      F.map a ≫ₐ b = m i ≫ₐ G.map a := by
    obtain ⟨_,_,s,p,q,h⟩ := h Y
    refine ⟨∑ k, F.map (p k) ≫ₐ m (s k) ≫ₐ G.map (q k), fun i a => ?_⟩
    rw [← Mor.seq_aid (m i ≫ₐ G.map a), ← G.map_aid, ← h, G.map_sum,
      Mor.seq_sum, Mor.seq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Mor.seq_assoc, ← F.map_seq, ← Mor.seq_assoc, n]
    simp only [G.map_seq, Mor.seq_assoc]
  choose t ht using lift
  refine ⟨⟨t, ?_⟩, fun i => ?_⟩
  · intro _ _ f
    refine h.ext_out F fun i a => ?_
    rw [← Mor.seq_assoc, ← F.map_seq, ht, G.map_seq, ← Mor.seq_assoc _ (t _), ht,
      Mor.seq_assoc]
  · simpa using ht _ i (aid _)

theorem extend_iso (m : ∀ i, IsoA (F (x i)) (G (x i)))
    (n : ∀ i j (f : Mor (x i) (x j)), F.map f ≫ₐ (m j).hom = (m i).hom ≫ₐ G.map f) :
    Nonempty (AI F G) := by
  obtain ⟨t, ht⟩ := h.extend F G (fun i => (m i).hom) n
  obtain ⟨u, hu⟩ := h.extend G F (fun i => (m i).inv) fun i j f => by
    rw [← Mor.aid_seq (G.map f ≫ₐ _), ← (m i).inv_hom, Mor.seq_assoc]
    rw [← Mor.seq_assoc (m i).hom, ← n, Mor.seq_assoc (F.map f)]; simp
  refine ⟨⟨fun Y => ⟨t.app _, u.app _, ?_, ?_⟩, fun f => t.natural f⟩⟩
  · exact h.ext_out F fun i a => by
      rw [← Mor.seq_assoc, t.natural, Mor.seq_assoc, u.natural, ht, hu]; simp
  · exact h.ext_out G fun i a => by
      rw [← Mor.seq_assoc, u.natural, Mor.seq_assoc, t.natural, ht, hu]; simp

theorem represent {X : C} {A : D} (u : Mor A (F X))
    (hu : ∀ i, Function.Bijective (fun f : Mor X (x i) => u ≫ₐ F.map f)) (Y : C) :
    Function.Bijective (fun f : Mor X Y => u ≫ₐ F.map f) := by
  obtain ⟨_,_,s,p,q,h⟩ := h Y
  constructor
  · intro f g e
    change u ≫ₐ F.map f = _ at e
    rw [← Mor.seq_aid f, ← Mor.seq_aid g, ← h, Mor.seq_sum, Mor.seq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have m : f ≫ₐ p k = g ≫ₐ p k := (hu _).1 (by
      simp only [F.map_seq, ← Mor.seq_assoc, e])
    rw [← Mor.seq_assoc, m, Mor.seq_assoc]
  · intro f
    choose a ha using fun k => (hu _).2 (f ≫ₐ F.map (p k))
    change ∀ k, u ≫ₐ F.map (a k) = _ at ha
    exact ⟨∑ k, a k ≫ₐ q k, by
      change u ≫ₐ F.map _ = _
      rw [← Mor.seq_aid f, ← F.map_aid, ← h]
      simp only [F.map_sum, Mor.seq_sum, F.map_seq, ← Mor.seq_assoc, ha]⟩

end Spans
end OAI.NumberTheory.Langlands.LatticeModifications.Console
