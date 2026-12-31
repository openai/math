module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Oxygen
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Reducing bare cubes to one sector

Although the cube axes use one set T of slots, the contexts may
involve other slots. As slots independent of T split off as
spectators, it suffices to handle a single slot set throughout the
cube.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fire

open Cube Finset Supply Vacuum
open scoped Ac

section
variable {A B D : Badges} {x : Badge}

lemma member (h : x ∈ A) : x.slot ∈ A.slots := mem_image_of_mem _ h

lemma slots_total (c : CatWords A B D) : D.slots = A.slots ∪ B.slots := by
  simp [← c.eq, Badges.slots,image_union]

lemma card_slot (c : CatWords A B D) (d : Disjoint A.slots B.slots) (r : RateCard) {s}
    (h : s ∈ A.slots) : r.slot D s = r.slot A s := by
  have e : D.onSlots {s} = A.onSlots {s} := by
    ext x
    simp only [← c.eq,Badges.onSlots,mem_filter,mem_union,mem_singleton]
    constructor
    · rintro ⟨(hx|hx),es⟩
      · exact ⟨hx,es⟩
      · subst s
        exact (disjoint_left.mp d h (member hx)).elim
    · exact fun ⟨a,b⟩ => ⟨.inl a,b⟩
  simp only [RateCard.slot,e]

lemma card_mul (c : CatWords A B D) (d : Disjoint A.slots B.slots) (r : RateCard) :
    r.unit D = r.unit A * r.unit B := by
  rw [RateCard.unit, slots_total c, prod_union d]
  exact congrArg₂ (· * ·) (prod_congr rfl fun _ => card_slot c d r)
    (prod_congr rfl fun _ => card_slot c.symm d.symm r)
end

variable {n : ℕ}

lemma step_induction (P : Vtx n → Prop) (b : P ⊥)
    (u : ∀ s t j, Step s t j → P s → P t) (t : Vtx n) :
    P t := by
  induction h : level t using Nat.strong_induction_on generalizing t with
  | h k ih =>
    by_cases e : t = ⊥
    · rwa [e]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    let s := Function.update t j false
    have w : Step s t j := ⟨Function.update_self ..,
      Bool.eq_true_of_not_eq_false hj,
      fun _ ne => Function.update_of_ne ne ..⟩
    exact u s t j w (ih _ (by rw [← h,w.edge.level]; exact Nat.lt_succ_self _) s rfl)

variable {H : Shelf} {T : Finset ℕ} {A : Vtx n → Badges} {Y : Fin n → Badges}

namespace Hand

variable (h : Hand H T A Y)
include h

lemma axis (j) : Y j ⊆ H.inventory := by
  let t := Function.update (⊥ : Vtx n) j true
  have w : Step ⊥ t j := ⟨rfl,Function.update_self ..,
    fun _ ne => (Function.update_of_ne ne ..).symm⟩
  exact (h.step _ _ _ w).right.trans (h.sub _)

lemma base (s) : A ⊥ ⊆ A s :=
  step_induction (fun s => A ⊥ ⊆ A s) Subset.rfl
    (fun _ _ _ w ih => ih.trans (h.step _ _ _ w).left) s

lemma lag_all (j) (s) : H.Lags (Y j) (A s) := by
  intro y hy
  obtain ⟨x,hx,u⟩ := h.lag j y hy
  exact ⟨x,h.base s hx,u⟩

/-- Isolate spectator. -/
lemma split (j : Fin n) :
    ∃ (E : Badges), ∃ B, Hand H T B Y ∧ (∀ s, (B s).slots = T) ∧
      (∀ s, CatWords E (B s) (A s)) ∧ Disjoint E.slots T := by
  let E : Badges := (A ⊥).filter fun y => y.slot ∉ T
  let B : Vtx n → Badges := fun s => (A s).onSlots T
  have active (i) (y) (hy : y ∈ Y i) : y.slot ∈ T := h.slots i ▸ member hy
  have next (s t i) (w : Step s t i) : CatWords (B s) (Y i) (B t) := by
    refine ⟨Disjoint.mono_left (filter_subset ..) (h.step _ _ _ w).disj, ?_⟩
    have e : (Y i).onSlots T = Y i := filter_true_of_mem (active i)
    simp only [B, ← (h.step _ _ _ w).eq, Badges.onSlots, filter_union]
    congr 1
    exact e.symm
  have hb : Hand H T B Y :=
    { h with
      sub s := (filter_subset ..).trans (h.sub s)
      step := next
      lag := by
        intro i y hy
        obtain ⟨x,hx,e,l⟩ := h.lag i y hy
        exact ⟨x,mem_filter.mpr ⟨hx,e ▸ active i y hy⟩,e,l⟩
    }
  refine ⟨E,B,hb,?_,?_,?_⟩
  · intro s
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2
    · rw [← h.slots j]
      intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,e,-⟩ := hb.lag_all j s y hy
      exact e.symm ▸ member hx
  · have w : ∀ s, E ∪ B s = A s := by
      apply step_induction
      · rw [union_comm]
        exact filter_union_filter_not_eq ..
      · intro s t i u ih
        rw [← (next _ _ _ u).eq, ← union_assoc, ih, (h.step _ _ _ u).eq]
    exact fun s => ⟨disjoint_left.mpr fun _ p q =>
      (mem_filter.mp p).2 (mem_filter.mp q).2,w s⟩
  · apply disjoint_left.mpr
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hy).2

end Hand

open Mirror (Gear Mixer)
open Palet

section
variable {N : Ac.{0}} [Tensor N]
variable {E X X' Z Z' Y R : N}
variable (i : IsoA (E ⊗ₒ X) X') (j : IsoA (E ⊗ₒ Z) Z')

private def pass (R : N) : IsoA ((X ⊗ₒ R) ⊗ₒ E) (X' ⊗ₒ R) :=
  (tBraid ..).trans ((tAssoc ..).symm.trans ((tRight R).iso i))

private lemma spectator
    {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (X' ⊗ₒ Y) Z'}
    (h : i.hom ▷ₐ Y ≫ₐ f' = (tAssoc ..).hom ≫ₐ E ◁ₐ f ≫ₐ j.hom)
    (w : Mor R (Y ⊗ₒ R)) :
    plug w f ▷ₐ E ≫ₐ (pass j R).hom =
    (pass i R).hom ≫ₐ plug w f' := by
  symm
  trans (tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ plug w (i.hom ▷ₐ Y ≫ₐ f')
  · change (((tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ i.hom ▷ₐ R) ≫ₐ _) = _
    unfold plug
    strings
  · rw [h]
    change _ = _ ≫ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ j.hom ▷ₐ R
    unfold plug
    strings
end

lemma presses_spec {G : Gear} {b : Book G.N Badge}
    (v : b.Valid H.inventory) (sep : b.Separates H.inventory)
    {B : Vtx n → Badges} {E : Badges}
    (h : Hand H T A Y) (g : Hand H T B Y)
    (cat : ∀ s, CatWords E (B s) (A s))
    (d : ∀ s, Disjoint E.slots (B s).slots)
    (r : Mixer fun j => b.v (Y j)) (k : ℕ) :
    presses G.c.counter b A r k = presses G.c.counter b B r k * G.c.rank (b.v E) := by
  let i s := (sep (cat s) (h.sub s) (d s)).iso
  apply G.c.balance_spec _ _ _ _ _ (fun s => pass (i s) _)
  intro s t u
  exact spectator (i s) (i t)
    (v.assoc (cat s) (h.step _ _ _ u.step.choose_spec)
      (g.step _ _ _ u.step.choose_spec) (cat t) (h.sub t)) _

open Filter

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {m : ∀ i, Dust.Mill (g i).N Badge}

/-- Bound to prove for each bare cube. -/
def Vanishes (U : UFrame I) (r : I → RateCard)
    (m : ∀ i, Dust.Mill (g i).N Badge)
    (A : Vtx n → Badges) (Y : Fin n → Badges) :=
  ∀ (l : ℕ) (ε : ℝ), 0 < l → 0 < ε →
    ∀ᶠ i in U.f, ∀ p, Wind (m i).b (g i).c.rank l Y p →
      ∀ k, presses (g i).c.counter (m i).b A p k ≤ ε * (r i).unit (A ⊥)

lemma ashes [SemiRotorKit.{0,0}] {r : I → RateCard} {d}
    (fired : ∀ᶠ i in U.f, Boiler.Fired (g i) H.inventory (m i))
    (hb : ∀ E, E ⊆ H.inventory → ∃ C, 0 < C ∧
      ∀ᶠ i in U.f, (g i).c.rank ((m i).b.v E) ≤ C * (r i).unit E)
    (sec : ∀ {n T} {A : Vtx n → Badges} {Y},
      Hand H T A Y → d * T.card < n →
      T.Nonempty → (∀ s, (A s).slots = T) → Vanishes U r m A Y) :
    Ashes U H d r (fun i => (g i).c.counter) (fun i => (m i).b) := by
  intro n T A Y h size l ε hl he
  let j : Fin n := ⟨0,(Nat.zero_le _).trans_lt size⟩
  rcases T.eq_empty_or_nonempty with e | ne
  · have y : Y j = ∅ := by
      simpa [Badges.slots] using (h.slots j).trans e
    filter_upwards [fired] with i hi
    intro r' wind k
    exact (empty_axis hi.gear hi.valid.book wind h.sub h.step j y k).trans
      (mul_pos he ((r i).unit_pos _)).le
  obtain ⟨E,B,g',s,cat,dis⟩ := h.split j
  have ds : ∀ t, Disjoint E.slots (B t).slots := fun t => (s t).symm ▸ dis
  obtain ⟨C,hc,b⟩ := hb E ((cat ⊥).left.trans (h.sub _))
  filter_upwards [fired, b, sec g' size ne s l (ε/C) hl (div_pos he hc)] with i hi bi low
  intro r' wind k
  rw [presses_spec hi.valid.book hi.separates h g' cat ds,
    card_mul (cat _) (ds _)]
  apply le_trans (mul_le_mul (low r' wind k) bi ((g i).c.isRank.nonneg _)
    (mul_pos (div_pos he hc) ((r i).unit_pos _)).le)
  rw [mul_mul_mul_comm,div_mul_cancel₀ _ hc.ne', mul_comm ((r i).unit E)]

end OAI.NumberTheory.Langlands.LatticeModifications.Fire
