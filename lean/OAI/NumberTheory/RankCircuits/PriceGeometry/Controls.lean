module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Splice

/-!
# Upper profiles controlling a central price

Splicing and splitting as in OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing
and OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
open scoped Classical

variable {J S K : Type}
  [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

lemma leg_vol_le {A X : Type} [Finite A] [Nonempty A] [Finite X]
    (M : Layout S A) (s : S) (g : A → X)
    (h : ∀ a b, g a = g b → M.rel s a b) :
    vol (M.Leg s) ≤ vol X := by
  apply log_le_log (by exact_mod_cast Nat.card_pos)
  norm_cast
  refine Nat.card_le_card_of_injective (fun x => g x.out) ?_
  intro x y e
  simpa only [M.coord_out] using (M.coord_eq_iff ..).mpr (h _ _ e)

def place (site : J → Knot → S) (z : Grid J) : J → S := fun j => site j (z j)

def sched (site : J → Knot → S) (z : Grid J) : J ⊕ S → S := Sum.elim (place site z) id

def Controls (p : QPrice S v na k) (site : J → Knot → S)
    (cap : J → ℝ) (F : Grid J → ℝ) (B : ℝ) : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A] (M' : Layout (J ⊕ S) A),
    (∀ j, vol (M'.Leg (.inl j)) ≤ cap j) → ∀ (T : A → K) (r : ℝ),
    (∀ z, p.val (M'.map (sched site z)) T ≤ ↑(r + F z)) →
    p.val (M'.map (sched site (fun _ => M))) T ≤ ↑(r+B)

variable {p : QPrice S v na k} {site : J → Knot → S}
variable {cap : J → ℝ} {F : Grid J → ℝ} {B : ℝ}

lemma Controls.mono {B' : ℝ} (h : Controls p site cap F B) (le : B ≤ B') :
    Controls p site cap F B' := by
  intro A _ _ N hN T r hT
  exact (h N hN T r hT).trans (WithBot.coe_le_coe.mpr (by gcongr))

private lemma focus (j : J)
    (h : ∀ {X I : Type} [Fintype X] [Nonempty X] [Finite I] [Nonempty I]
      (N : Layout (J ⊕ S) I) (_ : Sum.inl j ∉ N.supp),
      let M' := (Layout.atom (.inl j) X).prod N
      vol X ≤ cap j →
      (∀ l, vol (M'.Leg (.inl l)) ≤ cap l) →
      ∀ (T : X × I → K) (r : ℝ),
      (∀ z, p.val (M'.map (sched site z)) T ≤ ↑(r + F z)) →
      p.val (M'.map (sched site (fun _ => M))) T ≤ ↑(r+B)) :
    Controls p site cap F B := by
  intro A _ _ M' hM T r hT
  obtain ⟨X,I,_,_,_,N,e,hcard,hj,rfl⟩ := M'.exists_split (.inl j)
  have : Nonempty I := ⟨(e Classical.ofNonempty).2⟩
  let := Fintype.ofFinite X
  simp_rw [Layout.map_comap] at hT ⊢
  rw [show T = (T ∘ e.symm) ∘ e by ext; simp] at hT ⊢
  simp_rw [p.val_comap] at hT ⊢
  refine h N hj ?_ ?_ _ _ hT
  · simpa only [vol,hcard] using hM j
  · intro l
    let N' := (Layout.atom (.inl j) X).prod N
    refine le_trans (leg_vol_le _ _ ((N'.comap e).coord (.inl l) ∘ e.symm) ?_) (hM l)
    intro x y he
    have a := ((N'.comap e).coord_eq_iff _ _ _).mp he
    change N'.rel _ (e _) (e _) at a
    simpa only [Equiv.apply_symm_apply] using a

private lemma sched_update {I : Type} (N : Layout (J ⊕ S) I)
    (j : J) (hj : Sum.inl j ∉ N.supp) (z : Grid J) (q : Knot) :
    N.map (sched site (Function.update z j q)) = N.map (sched site z) := by
  apply N.map_congr
  rintro (l|s) hs
  · change site l _ = site l (z l)
    have ne : l ≠ j := by rintro rfl; contradiction
    rw [Function.update_of_ne ne]
  · rfl

private abbrev child {A : Type} (M' : Layout (J ⊕ S) A) (site : J → Knot → S) (j : J) (Y : Type) :=
  M'.prod (Layout.wire (.inr (site j R)) (.inr (site j L)) Y)

private lemma child_val {A : Type} (N : Layout (J ⊕ S) A)
    (j : J) (z : Grid J) (Y : Type) :
    (child N site j Y).map (sched site z) =
      (N.map (sched site z)).prod (Layout.wire (site j R) (site j L) Y) := by
  simp only [child, Layout.wire, Layout.map_prod, Layout.map_atom]
  rfl

private lemma on_branch (j : J) {t s e : ℝ} {q : Knot}
    (hq : Controls p site cap (shave t F j s q) B)
    {X Y I : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Finite I] [Nonempty I]
    (N : Layout (J ⊕ S) I) (hj : Sum.inl j ∉ N.supp)
    (T : X × I → K) (r : ℝ)
    (V : Quad X Y → K) (hV : Routes p V (site j) t s e q) :
    let N' := (Layout.atom (.inl j) X).prod N
    (∀ l, vol (N'.Leg (.inl l)) ≤ cap l) →
    (∀ z, p.val (N'.map (sched site z)) T ≤ ↑(r + F z)) →
    p.val ((child N' site j Y).map (sched site (fun _ => M))) (join T V) ≤
      ↑(r + e + p.dist (site j R) (site j L) * vol Y + B) := by
  intro N' hN hT
  refine hq _ ?_ _ _ ?_
  · intro l
    refine le_trans (leg_vol_le _ _ (N'.coord (.inl l) ∘ Prod.fst) ?_) (hN l)
    intro x y he
    exact ⟨(N'.coord_eq_iff ..).mp he, by simp [Layout.wire]⟩
  · intro z
    rw [child_val]
    have split (z) : N'.map (sched site z) =
        (Layout.atom (site j (z j)) X).prod (N.map (sched site z)) := by
      rw [show N' = (Layout.atom (.inl j) X).prod N from rfl, Layout.map_prod, Layout.map_atom]
      rfl
    simp_rw [split] at hT ⊢
    unfold shave
    rcases min_choice (F z) (F (Function.update z j q) + (coord t (z j) - coord t q) * s) with hl|hr
    · rw [hl]
      refine (val_join p _ T V _ _ _ _).trans ((add_le_add (hT z) (hV _ _ (.inl rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)
    · rw [hr]
      have hl := hT (Function.update z j q)
      rw [sched_update N j hj, Function.update_self] at hl
      refine (val_join p _ T V _ _ _ _).trans ((add_le_add hl (hV _ _ (.inr rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)

variable [Fintype S]

def toll (p : QPrice S v na k) := p.width Finset.univ * log 2

lemma toll_nonneg (p : QPrice S v na k) : 0 ≤ toll p :=
  mul_nonneg (p.width_nonneg _) (log_nonneg (by norm_num))

lemma Controls.split {t s e : ℝ} {j : J}
    (hL : Controls p site cap (shave t F j s L) B)
    (hR : Controls p site cap (shave t F j s R) B)
    (h : ∀ {X : Type} [Fintype X] [Nonempty X], vol X ≤ cap j →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
        V + V' = tmul (wire X K) (wire Y K) ∧
        Routes p V (site j) t s e L ∧ Routes p V' (site j) t s e R) :
    Controls p site cap F (B + e + toll p) := by
  have : Nonempty S := ⟨site j M⟩
  apply focus j
  intro X I _ _ _ _ N hj N' hx hN T r hT
  obtain ⟨Y,_,_,V,V',he,hv,hv'⟩ := h hx
  have both := max_le (on_branch j hL N hj T r V hv hN hT)
    (on_branch j hR N hj T r V' hv' hN hT)
  have u := le_trans (p.val_add_le Finset.univ_nonempty (by simp) _ _) (add_le_add both le_rfl)
  rw [join_add T he, child_val, p.val_tmul, p.val_wire, ← WithBot.coe_add] at u

  refine WithBot.le_of_add_le_add_right (by simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true]) (u.trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  unfold toll vol
  exact le_of_eq (by ring)

end OAI.NumberTheory.RankCircuits.Geo
