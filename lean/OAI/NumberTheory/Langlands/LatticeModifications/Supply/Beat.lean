module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main

/-!
# Standard timing by cuts of a finite draft
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


namespace Beat
open Filter

abbrev W := UFrame.omega
abbrev draw (n : ℕ) : Filter (List ℕ) := Draft.draw n

lemma step {P : List ℕ → Prop} (n) :
    (∀ᶠ xs in draw (n+1), P xs) ↔ ∀ᶠ m in W.f, ∀ᶠ xs in draw n, P (m::xs) := by
  unfold draw
  rw [Draft.draw]
  rfl

lemma length (k) : ∀ᶠ xs in draw k, xs.length = k := by
  induction k with
  | zero =>
    unfold draw
    rw [Draft.draw]
    change [].length = (0:ℕ)
    rfl
  | succ k ih =>
    exact (step k).mpr (.of_forall fun _ => ih.mono fun _ h => congrArg Nat.succ h)

lemma splitList (k n) {P : List ℕ → Prop} :
    (∀ᶠ xs in draw (n+k), P xs) ↔
    ∀ᶠ ys in draw k, ∀ᶠ zs in draw n, P (ys ++ zs) := by
  induction k generalizing P with
  | zero =>
    unfold draw
    rw [Draft.draw]
    rfl
  | succ k ih =>
    rw [← Nat.add_assoc, step]
    rw [step]
    exact eventually_congr (.of_forall fun _ => ih)

def joint (k n : ℕ) (ys : List ℕ) : UFrame MainIdx :=
  ⟨(Draft.draw (n-k)).bind fun zs => W.ultra.map (Prod.mk ⟨n :: (ys ++ zs)⟩)⟩

lemma beat (k) : ∀ᶠ n in W.f, k ≤ n :=
  UFrame.omega_le_atTop (eventually_ge_atTop _)


lemma whole {P : MainIdx → Prop} :
    (∀ᶠ i in mainU.f, P i) ↔
    ∀ᶠ n in W.f, ∀ᶠ xs in draw n, ∀ᶠ m in W.f, P (⟨n::xs⟩,m) := .rfl

lemma cut (k) {P : MainIdx → Prop} :
    (∀ᶠ i in mainU.f, P i) ↔
    ∀ᶠ n in W.f, ∀ᶠ ys in draw k, ∀ᶠ i in (joint k n ys).f, P i := by
  rw [whole]
  apply eventually_congr
  filter_upwards [beat k] with n hn
  conv_lhs => arg 2; arg 1; rw [← Nat.sub_add_cancel hn]
  exact splitList k _

def part (k : ℕ) (d : Draft) : List ℕ :=
  d.xs.tail.take k

def inn (k : ℕ) (i : MainIdx) :=
  joint k i.1.n (part k i.1)

lemma inn_fixed {k n} {ys} (l : ys.length = k) :
    ∀ᶠ i in (joint k n ys).f,
      ∀ j ≤ k, inn j i = joint j n (ys.take j) := by
  change ∀ᶠ zs in draw (n-k), ∀ᶠ m in W.f, ∀ j ≤ k,
    joint j n ((ys ++ zs).take j) = _
  exact .of_forall fun _ => .of_forall fun _ _ hj =>
    congrArg _ (List.take_append_of_le_length (by omega))

lemma inn_here {k n} {ys} (l : ys.length = k) :
    ∀ᶠ i in (joint k n ys).f, inn k i = joint k n ys :=
  (inn_fixed (n := n) l).mono fun _ h =>
    (h k le_rfl).trans (by rw [← l, List.take_length])

lemma frosted {k j} (hj : j ≤ k) :
    ∀ᶠ i in mainU.f, ∀ᶠ z in (inn k i).f, inn j z = inn j i := by
  refine (cut k).mpr (.of_forall fun n => (length k).mono fun ys l => ?_)
  filter_upwards [inn_here (n := n) l, inn_fixed (n := n) l] with i p q
  rw [p, q j hj]
  exact (inn_fixed l).mono fun _ r => r _ hj

def after (k : ℕ) : mainU.Epoch where
  inn := inn k
  eventually_iff := by
    intro P
    rw [cut k, cut k]
    apply eventually_congr
    refine .of_forall fun n => eventually_congr ((length k).mono fun ys l => ?_)
    refine (eventually_const (f := (joint k n ys).f)).symm.trans ?_
    exact eventually_congr ((inn_here l).mono fun i h => by rw [h])
  fixed := frosted le_rfl

abbrev read (k : ℕ) (i : MainIdx) := i.1.get k

lemma frozen (k : ℕ) : (after k).Frozen (read k) := by
  refine (cut k).mpr (.of_forall fun n => (length k).mono fun ys l => ?_)
  have c : ∀ᶠ i in (joint k n ys).f, read k i = (n::ys)[k]?.getD 0 := by
    change ∀ᶠ zs in draw (n-k), ∀ᶠ _ in W.f, ((n::ys) ++ zs)[k]?.getD 0 = _
    refine .of_forall fun _ => .of_forall fun _ => ?_
    rw [List.getElem?_append_left (by simp [l])]
  filter_upwards [inn_here (n := n) l,c] with i p q
  change ∀ᶠ z in (inn k i).f, _
  rw [p,q]
  exact c

lemma fresh (k : ℕ) :
    ∀ᶠ i in mainU.f, Tendsto (read (k+1)) (inn k i).f atTop := by
  refine (cut k).mpr ?_
  filter_upwards [beat (k+1)] with n hn
  filter_upwards [length k] with ys l
  filter_upwards [inn_here (n := n) l] with i p
  rw [p]
  rw [tendsto_atTop]
  intro b
  change ∀ᶠ zs in draw (n-k), ∀ᶠ _ in W.f, b ≤ (ys ++ zs)[k]?.getD 0
  rw [show n-k = n-(k+1) + 1 by omega, step]
  filter_upwards [beat b] with m hm
  exact .of_forall fun zs => .of_forall fun _ => by
    rw [List.getElem?_append_right l.le,l,Nat.sub_self]
    exact hm

def tick : ℕ → mainU.Epoch
  | 0 => ⊥
  | k+1 => after k

lemma design : mainTempo.design.Valid where
  le := bot_le (a := mainMid)
  frozen := .of_forall fun i => by
    change ∀ᶠ _ in W.f, i.1 = i.1
    exact .of_forall fun _ => rfl
  timing := by
    refine ⟨tick, monotone_nat_of_le_succ ?_, le_rfl, ?_, fun k => ⟨frozen k,?_⟩⟩
    · rintro (_|k)
      · exact bot_le (a := after 0)
      · exact frosted (Nat.le_succ k)
    · rintro (_|k)
      · exact bot_le (a := mainMid)
      refine .of_forall fun i => ?_
      change ∀ᶠ _ in W.f, inn k i = inn k i
      exact .of_forall fun _ => rfl
    · cases k with
      | succ k => exact fresh k
      | zero =>
        refine .of_forall fun i => ?_
        change Tendsto (read 0) mainU.f atTop
        rw [tendsto_atTop]
        intro b
        rw [whole]
        filter_upwards [beat b] with n hn
        exact .of_forall fun _ => .of_forall fun _ => hn

lemma regime : mainTempo.regime.Valid where
  le := le_top (a := mainMid)
  frozen := .of_forall fun i => by exact (rfl : i.2 = i.2)
  fresh := .of_forall fun _ => UFrame.omega_le_atTop

end Beat

public theorem standardLaw : StandardLaw where
  main_valid := ⟨Beat.design,Beat.regime,le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
