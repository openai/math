module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Across
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix

/-!
Mark to mass-one sack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track.Swapping

open Supply Sack Cube Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {x : Qty} {T A B X Y Z : I → Tokens} {m n : I → Marker} {E : Battery M}

def up (m : Marker) := {m with low := false}

private theorem up_word {m : Marker} (h : m.word.Regular) :
    (up m).word = m.word := by
  refine Finset.image_congr ?_
  intro j t
  have ne := h (m.token j) (Finset.mem_image_of_mem _ t) (m.name j)
  simp only [up,Marker.token] at *
  cases e : m.low
  · rfl
  · exact (ne (by rw [e])).elim

def liftMark (m : I → Marker) (i) := up (m i)

open Spin

abbrev camel (M : Machine I) (s : Station I) (A : I → Tokens) (m : I → Marker) : Sack M :=
  uniform (.word A (reserve M s m)) (fun i => (A i).width) (liftMark m)

theorem camel_valid (p : s.pad = 0) (a : Steppe s x T A m) :
    (camel M s A m).Valid s x 1 ∧ (camel M s A m).FitsMono s T (liftMark m) := by
  have e : ∀ᶠ i in s.U.f, (liftMark m i).word = (m i).word := by
    filter_upwards [a.use.regular,a.marked] with i h k
    exact up_word (h.mono k.1.subset)
  have sub : ∀ᶠ i in s.U.f, (liftMark m i).word ⊆ A i :=
    (e.and a.marked).mono fun _ h => h.1.symm ▸ h.2.1.subset
  have use : (camel M s A m).box.use = A := Batch.use_word ..
  refine ⟨⟨a.width.to_approach p,use.symm ▸ a.allowed, use.symm ▸ a.use.spare,?_,?_⟩,
    ⟨?_,uniform_mono,?_,a.allowed.mono sub,a.use.spare.mono sub⟩⟩
  · filter_upwards [e,a.marked,a.gate] with i k h g j
    dsimp only [camel,uniform]
    rw [Batch.word_term]
    exact ⟨rfl,rfl,⟨k.symm ▸ h.1.subset,k.symm ▸ h.1.before⟩,h.2,g⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [e] with i h
    dsimp only [mass,camel,uniform]
    erw [Fintype.sum_unique (ι := Unit)]
    change 1 = (M.bench i).rank (reserve M s m i) * _
    rw [rank_reserve]
    have e : (s.s i).unit (liftMark m i) = s.unit m i := by
      unfold Station.unit Scale.unit
      rw [h]
    rw [e, inv_mul_cancel₀ (show s.unit m i ≠ 0 from ((s.s i).unit_pos _).ne')]
  · filter_upwards [e,a.fits.disj,a.fits.before] with i e h k
    exact ⟨by rw [use]; exact h,fun _ => e.symm ▸ k⟩
  · filter_upwards [e,a.marked,a.gate,a.fits.before] with i e h g k
    exact ⟨h.2,g,e.symm ▸ k⟩

structure Road (s : Station I) (p : Lamps M) (T : I → Tokens) : Prop extends Aboard s p where
  allow : Allowed s.U s.K s.F T
  access : s.Open T
  switch : HorizontalLaw s M
  exactPad : s.pad = 0

abbrev Trail (s : Station I) (x : Qty) (T : I → Tokens) (r : Region M) :=
  Windlass s x 1 T r (fun _ => True)

theorem Road.trail (h : Road s p T) (a : Steppe s x T A m) (b : Steppe s x T B n)
    {r : Region M} (v : BankZone s.U r) :
    Trail s x T r (camel M s A m) (camel M s B n) := by
  obtain ⟨ya,za⟩ := camel_valid (M := M) h.exactPad a
  obtain ⟨yb,zb⟩ := camel_valid (M := M) h.exactPad b
  exact (h.switch T h.allow h.access r v _ _ ya yb _ _ za zb).2
    (.of_forall fun _ => rfl) (.inl (.of_forall fun _ => rfl))

structure Node (s : Station I) (x : Qty) (T : I → Tokens) (a : Sack M) : Prop where
  valid : a.Valid s x 1
  fit : a.Fit s T

abbrev pack (a : Sack M) (X : I → Tokens) (E : Battery M) :=
  a.box.mul (.word X E)

theorem load (k : RankOne M s.U E) {y} (v : Plus s T y X) :
    Load s T y (.word X E) where
  width := ⟨_,v.app,.of_forall fun _ _ => by
    dsimp only
    rw [Batch.word_term]
    exact ⟨rfl,rfl⟩⟩
  reserve := by simpa using v.sub
  bound := ⟨1,k.mono fun _ h => by rw [weight_word,h]⟩

theorem Road.pack {a} (h : Road s p T) (k : RankOne M s.U E) {y} (v : Plus s T y X)
    (w : s.F.White (x+y)) (n : Node s x T a) :
    Swarm s (x+y) (pack a X E) := by
  obtain ⟨_,t,u⟩ := (load k v).freight h.allow h.access.spare
  have z := n.valid.sailed h.pad
  exact (z.wr u (n.fit.mono (load k v).reserve) (z.near.plus_approach t)).swarm w

/-- Invariance along trail with node witnesses (receipts). Need not
prove witness independence separately. -/
theorem along {D : Sack M → Type} {a b} {r}
    (walk : Trail s x T r a b)
    (ok : ∀ a, D a → Prop) (test : ∀ a, D a → Prop)
    (has : ∀ a, Node s x T a → ∃ d, ok a d)
    (step : ∀ i j (f : Tape M i.box j.box), Node s x T i → Node s x T j →
      Lulls s x T r i j f →
        ∀ d e, ok i d → ok j e → (test i d ↔ test j e)) :
    Node s x T a ∧ Node s x T b ∧
    ∀ d e, ok a d → ok b e → (test a d ↔ test b e) := by
  induction walk with
  | step f ha ua _ hb ub _ k =>
    exact ⟨⟨ha,ua⟩,⟨hb,ub⟩,step _ _ f ⟨ha,ua⟩ ⟨hb,ub⟩ k⟩
  | symm _ i => exact ⟨i.2.1,i.1,fun d e hd he => (i.2.2 e d he hd).symm⟩
  | trans _ _ i j =>
    obtain ⟨_,h⟩ := has _ j.1
    exact ⟨i.1,j.2.1,fun d e hd he => (i.2.2 d _ hd h).trans (j.2.2 _ e h he)⟩

end Track.Swapping

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
