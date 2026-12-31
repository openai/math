module

public import OAI.NumberTheory.Langlands.SeparationDescent
public import OAI.NumberTheory.Langlands.Separation.Absorb
public import OAI.NumberTheory.Langlands.ArrayIdle
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Successive slot projections

From any symmetric score at a top number of slots,
construct a chain of projections forgetting the last slot.
Exact, including symmetry and projection identities after
placing in larger arrays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArrayLens

open Function

variable {I J X : Type*} [DecidableEq J]

theorem slot_slots [DecidableEq I] (i : I) (e : I ↪ J) :
    (slot X i).trans (slots X e) = slot X (e i) := by
  ext x y j
  simp only [trans_put, slot_put]
  by_cases h : j ∈ Set.range e
  · obtain ⟨i',rfl⟩ := h
    rw [slots_put, slot_put]
    by_cases h' : i' = i
    · simp [h']
    · rw [update_of_ne h', update_of_ne (e.injective.ne h'), slots_get]
  · rw [slots_out _ _ _ h, update_of_ne]
    rintro rfl
    exact h ⟨_,rfl⟩

theorem apart_slots {j : J} {e : I ↪ J} (hj : j ∉ Set.range e) :
    (slot X j).Apart (slots X e) := by
  intro x y z
  funext k
  rw [slot_put]
  by_cases h : k ∈ Set.range e
  · have hkj : k ≠ j := by rintro rfl; contradiction
    obtain ⟨i,rfl⟩ := h
    rw [update_of_ne hkj, slots_put, slots_put]
  · rw [slots_out _ _ _ h, slot_put]
    by_cases hkj : k = j
    · simp [hkj]
    · rw [update_of_ne hkj, update_of_ne hkj, slots_out _ _ _ h]

end ArrayLens

namespace Separation

open ArrayLens Score

variable {L n m : ℕ}

theorem addEmb_last (e : Fin n ↪ Fin m) :
    addEmb e (.refl (Fin 1)) (Fin.last n) = Fin.last m :=
  addEmb_right e _ 0

theorem last_new (n : ℕ) : Fin.last n ∉ Set.range (Fin.castAddEmb 1) := by
  rintro ⟨i,h⟩
  exact Fin.castSucc_ne_last i h

theorem apart_last :
    (slot (Bits L) (Fin.last n)).Apart (places (Fin.castAddEmb 1)) :=
  apart_slots (last_new n)

private theorem split_last :
    ∃ e : Words L (n+1) ≃ Bits L × Words L n,
      splitLeft e = slot _ (Fin.last n) ∧ split e = places (Fin.castAddEmb 1) := by
  refine ⟨(Fin.snocEquiv _).symm, ?_, ?_⟩
  · refine ArrayLens.ext fun x y => funext fun i => ?_
    change @Fin.snoc n (fun _ => Bits L) (fun j => x j.castSucc) y i =
      Function.update x _ y i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  · refine ArrayLens.ext fun x y => funext fun i => ?_
    change @Fin.snoc n (fun _ => Bits L) y (x (Fin.last n)) i =
      (slots _ (Fin.castAddEmb 1)).put x y i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, slots_out _ _ _ (last_new n)]
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact (slots_put (Fin.castAddEmb 1) _ _ i).symm

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    {E : C}

omit [QLinear C] in
theorem SymmetricWord.place_end {F : WordScore L n E} (h : SymmetricWord F)
    (e : Fin n ↪ Fin n) : place e F = F := by
  obtain ⟨p,rfl⟩ := exists_shuffle (.refl _) e
  exact h p

theorem drops_place {i : Fin n} {F G : WordScore L n E}
    (h : (slot _ i).Drops F G) (e : Fin n ↪ Fin m) :
    (slot _ (e i)).Drops (place e F) (place e G) := by
  rw [← slot_slots]
  exact drops_flag h _

def DropsLast (F : WordScore L (n+1) E) (G : WordScore L n E) : Prop :=
  (slot _ (Fin.last n)).Drops F (place (Fin.castAddEmb 1) G)

private theorem drop_down {F : WordScore L (n+1) E}
    (hf : F.Bounded) (hs : SymmetricWord F) :
    ∃ G, DropsLast F G ∧ G.Bounded ∧ SymmetricWord G := by
  obtain ⟨e,h₁,h₂⟩ := split_last (n := n) (L := L)
  obtain ⟨P,hP⟩ := exists_projects (slot (Bits L) (Fin.last n)).mat hf.l2
  obtain ⟨G,rfl⟩ := exists_flag e (h₁.symm ▸ hP.fixed)
  rw [h₂] at hP
  have hb := (bounded_flag _ _).mp (hP.bounded hf)
  refine ⟨G,hP,hb,fun p => ?_⟩
  change (slot _ (Fin.last n)).Drops F (place (Fin.castAddEmb 1) G) at hP
  have d := drops_place hP (addEmb p.toEmbedding (.refl (Fin 1)))
  rw [addEmb_last, hs.place_end, ← place_trans, castAdd_addEmb, place_trans] at d
  exact flag_injective _ (d.eq hP)

structure SlotChain (m : ℕ) (D : WordFamily L E) : Prop where
  bounded : ∀ n, (D n).Bounded
  sym : ∀ {n}, n ≤ m → SymmetricWord (D n)
  last : ∀ {n}, n < m → DropsLast (D (n+1)) (D n)

namespace SlotChain

theorem exists_top {F : WordScore L m E} (hf : F.Bounded) (hs : SymmetricWord F) :
    ∃ D : WordFamily L E, SlotChain m D ∧ D m = F := by
  induction m with
  | zero =>
    let D : WordFamily L E
      | 0 => F
      | _+1 => 0
    refine ⟨D, ⟨?_,?_,by intros; omega⟩, rfl⟩
    · rintro (_|_)
      · exact hf
      · exact bounded_zero
    · intro n hn
      obtain rfl : n = 0 := by omega
      exact hs
  | succ m ih =>
    obtain ⟨G,hg,hb,hs'⟩ := drop_down hf hs
    obtain ⟨D,hD,rfl⟩ := ih hb hs'
    refine ⟨Function.update D (m+1) F, ⟨?_,?_,?_⟩, Function.update_self ..⟩
    · intro n
      rcases eq_or_ne n (m+1) with rfl|hne
      · rwa [Function.update_self]
      rw [Function.update_of_ne hne]
      exact hD.bounded _
    · intro n hn
      rcases eq_or_ne n (m+1) with rfl|hne
      · rwa [Function.update_self]
      rw [Function.update_of_ne hne]
      exact hD.sym (by omega)
    · intro n hn
      rw [Function.update_of_ne hn.ne]
      rcases eq_or_ne n m with rfl|hne
      · rwa [Function.update_self]
      rw [Function.update_of_ne (by omega)]
      exact hD.last (by omega)

variable {D : WordFamily L E} (h : SlotChain m D)

include h

theorem l2 (n) : (D n).L2 := (h.bounded _).l2

theorem drops (hn : n < m) :
    (slot _ (Fin.last n)).Drops (D (n+1)) (place (Fin.castAddEmb 1) (D n)) :=
  h.last hn

theorem motion {k} (hn : n ≤ k) (hk : k ≤ m) (g : Gate L n) :
    (D n).moved2 g ≤ (D k).moved2 ((places (Fin.castLEEmb hn)).mat g) := by
  induction k,hn using Nat.le_induction with
  | base =>
    rw [show Fin.castLEEmb (le_refl n) = .refl _ from rfl, places, slots_refl]
    simp
  | succ k hn ih =>
    let w := (places (Fin.castLEEmb hn)).mat g
    have := (h.drops hk).motion (fun a => apart_last.commute a w)
    rw [place, moved2_flag] at this
    refine (ih (by omega)).trans ?_
    have he : Fin.castLEEmb (show n ≤ k+1 by omega) =
        (Fin.castLEEmb hn).trans (Fin.castAddEmb 1) := rfl
    simp only [he, places, slots_trans, mat_trans]
    exact this

end SlotChain

def shifted (D : WordFamily L E) (k : ℕ) : WordFamily L (copies (Words L k) E) :=
  fun n => absorb k (D (k+n))

theorem cast_absorb (k n : ℕ) :
    addEmb (.refl (Fin k)) (Fin.castAddEmb 1) =
      (Fin.castAddEmb 1 : Fin (k+n) ↪ _) := by
  refine DFunLike.ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i => rw [addEmb_left]; rfl
  | right i => rw [addEmb_right]; rfl

omit [QLinear C] in
theorem place_shifted_front (D : WordFamily L E) (k n) :
    place (Fin.castAddEmb 1) (shifted D k n) =
      absorb (n := n+1) k (place (Fin.castAddEmb 1) (D (k+n))) := by
  rw [shifted, place_absorb, cast_absorb]

theorem SlotChain.shift {D : WordFamily L E} (h : SlotChain m D)
    {k N : ℕ} (hk : k + N ≤ m) : SlotChain N (shifted D k) where
  bounded _ := (h.bounded _).group _
  sym _ := SymmetricWord.absorb _ _ (h.sym (by omega))
  last := by
    intro n hn
    rw [DropsLast, place_shifted_front]
    refine drops_group _ ?_
    change ((slot _ (Fin.last n)).trans
      (split (wordsAdd L k (n+1)))).Drops _ _
    rw [← places_natAdd, places, slot_slots]
    exact h.drops (n := k+n) (by omega)

omit [QLinear C] in
theorem place_shifted_zero (D : WordFamily L E) (k) (e : Fin 0 ↪ Fin n) :
    place e (shifted D k 0) = (D k).diag _ := by
  have he : addEmb (.refl (Fin k)) e = Fin.castAddEmb n :=
    DFunLike.ext _ _ (fun i => addEmb_left (.refl (Fin k)) e i)
  rw [shifted, place_absorb, he]
  exact absorb_front ..

end OAI.NumberTheory.Langlands.Separation
