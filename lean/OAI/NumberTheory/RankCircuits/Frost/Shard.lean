module

public import OAI.NumberTheory.RankCircuits.Frost.Packet
public import OAI.NumberTheory.RankCircuits.Flow.Height

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Flow (Deck Packet Ctx)


section
variable {F : Flow} [Flow.Laws F] {I : Type} [Fintype I]

lemma subarray (c : Ctx F) (f : c.Ω → I → A) :
    c.ent f ≤ ∑ i, c.ent (fun a => f a i) := by
  classical
  have go (s : Finset I) :
      c.ent (fun a (i : s) => f a i) ≤ ∑ i ∈ s, c.ent (fun a => f a i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (c.ent_mono (g := fun _ => ()) (fun _ _ _ => funext (by simp))).trans_eq
        (c.ent_const ())
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply le_trans _ (add_le_add le_rfl ih)
      apply le_trans _ (c.ent_pair_le ..)
      refine c.ent_mono fun a b h => funext ?_
      rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  apply le_trans _ (go Finset.univ)
  exact c.ent_mono fun _ _ h => funext fun i => congrFun h ⟨i,Finset.mem_univ _⟩

variable [AddCommGroup A]

abbrev column (i : I) : (I → A) →+ A := Pi.evalAddMonoidHom _ i

lemma subcolumns (x : Deck F (I → A)) :
    x.ent ≤ ∑ i, (x.map (column i)).ent := by
  induction x using Deck.induction with
  | _ =>
    simp only [Deck.map_mk, Deck.ent_mk]
    exact subarray ..

variable [Nonempty I]

lemma big_column (x : Deck F (I → A)) :
    ∃ i, x.ent / Nat.card I ≤ (x.map (column i)).ent := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun i => (x.map (column i)).ent) Finset.univ_nonempty
  refine ⟨i,(div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos)).mpr ((subcolumns x).trans ?_)⟩
  simpa using Finset.sum_le_sum h

def Sink (x : Deck F (I → A)) (M : ℕ) (u : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J], Fintype.card J ≤ M+1 →
    ∀ k : J → I, (∑ j, x.map (column (k j))).ent ≤ u

variable {x : Deck F (I → A)} {M m : ℕ} {u : ℝ}

omit [Flow.Laws F] [Fintype I] [Nonempty I] in
lemma Sink.repeat_bound (h : Sink x M u) {q : Deck F A} {i}
    (l : q ≤ x.map (column i)) (hm : m ≤ M+1) :
    (m • q).ent ≤ u := by
  refine (Deck.ent_mono (nsmul_le_nsmul_right l m)).trans ?_
  simpa using h (Fin m) (by simpa) (fun _ => i)

lemma Sink.total (h : Sink x M u) : x.ent / Nat.card I ≤ u := by
  obtain ⟨i,l⟩ := big_column x
  refine l.trans ?_
  simpa using h.repeat_bound (i := i) le_rfl (show 1 ≤ M+1 by omega)

lemma Sink.quote (h : Sink x M u) (hm : m ≤ M) {b : ℝ} (hb : x.Budget b)
    {q : Deck F A} {i} (l : q ≤ x.map (column i)) (hq : x.ent / Nat.card I ≤ q.ent) :
    Deck.Quote m q (b / Nat.card I) (2 * (u - x.ent / Nat.card I)) := by
  have card : (0 : ℝ) < Nat.card I := Nat.cast_pos.mpr Nat.card_pos
  apply Deck.Quote.divide I
  rw [← Nat.card_eq_fintype_card, mul_div_cancel₀ _ card.ne']
  apply Deck.Quote.basic hb
  have t : (q.block I + m • x).ent ≤ Nat.card I * u := by
    refine (subcolumns _).trans ?_
    rw [show Nat.card I * u = ∑ _ : I, u by simp]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Deck.add_map, Deck.block, Deck.map_eval, Deck.nsmul_map]
    refine (Deck.ent_mono (add_le_add l le_rfl)).trans ?_
    simpa [Fintype.sum_sum_type] using h (Unit ⊕ Fin m) (by simpa [add_comm 1])
      (Sum.elim (fun _ => i) (fun _ => j))
  rw [Deck.gap,Deck.ent_block,← Nat.card_eq_fintype_card,
    mul_left_comm _ (2 : ℝ), mul_sub _ u, mul_div_cancel₀ _ card.ne']
  linarith [(div_le_iff₀' card).mp hq]

end

variable [AddCommGroup A] {r : Mark P A} {R : A → Prop} {M : ℕ} {u : ℝ}

/-- Entropy bound on all marked sums. -/
def Envelope (r : Mark P A) (R : A → Prop) (M : ℕ) (u : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J], Fintype.card J ≤ M+1 →
    ∀ {α : Type} (x : Desk P α) (f : J → α → A),
      (∀ j, r.check x (f j)) → (∀ j a, R (f j a)) →
      x.H (∑ j, f j) ≤ u

/-- A blocked signal. -/
structure Load (r : Mark P A) (R : A → Prop) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  α : Type
  x : Desk P α
  f : α → I → A
  tag : ∀ i, r.check x (fun a => f a i)
  bound : ∀ i a, R (f a i)

namespace Load
attribute [instance] finite nonempty
variable (b : Load r R)

def floor : ℝ := b.x.H b.f / Nat.card b.I
def price : ℝ := b.x.ht / Nat.card b.I

abbrev deck := Deck.mk b.x.ctx 0 b.f

variable [Grading P]

lemma sink (e : Envelope r R M u) : Sink b.deck M u := by
  intro J _ h k
  let c (_ : J) := b.x.ctx
  let v (j : J) (a : b.α) := b.f a (k j)
  change (∑ j, Deck.mk (c j) 0 (v j)).ent ≤ u
  rw [← Ctx.deck_pi_sum,Deck.ent_mk]
  obtain ⟨y,hy⟩ := Grading.merge (Ctx.pi c)
  rw [← hy.H]
  convert e J h y (fun j a => v j (a j))
    (fun j => r.carry (b.tag _) ((hy.carry ⟨j,()⟩).comp (v j)))
    (fun _ _ => b.bound _ _) using 2
  ext
  simp

def i := (big_column b.deck).choose

/-- Unblock. -/
def shard := clasp b.x (fun a => b.f a b.i)

lemma mark : r.accepts b.shard := r.carry (b.tag b.i) (clasp.carries _ _)

lemma bounded (a : _) : R (b.shard.signal a) := by
  change R (Subtype.val a)
  obtain ⟨w,v,rfl⟩ := a
  exact b.bound _ v

lemma sprig : Sprig b.shard.deck (b.deck.map (column b.i)) := clasp.sprig ..

lemma floor_eq : b.floor = b.deck.ent / Nat.card b.I := by
  rw [Deck.ent_mk]; rfl

lemma bottom : b.floor ≤ b.shard.deck.ent := by
  rw [b.sprig.ent,b.floor_eq]
  exact (big_column b.deck).choose_spec

lemma top (e : Envelope r R M u) {n : ℕ} (hn : n ≤ M+1) :
    (n • b.shard.deck).ent ≤ u :=
  (b.sink e).repeat_bound b.sprig.under.le hn

lemma high (e : Envelope r R M u) : b.shard.deck.ent ≤ u := by
  simpa using b.top e (show 1 ≤ M+1 by omega)

lemma quote (e : Envelope r R M u) {n : ℕ} (hn : n ≤ M) :
    Deck.Quote n b.shard.deck b.price (2 * (u - b.floor)) := by
  rw [b.floor_eq]
  apply (b.sink e).quote hn _ b.sprig.under.le (b.floor_eq ▸ b.bottom)
  convert Deck.budget_mk .. using 1
  exact (Ctx.height_single b.x.bundle).symm

end Load

end OAI.NumberTheory.RankCircuits.Frost
