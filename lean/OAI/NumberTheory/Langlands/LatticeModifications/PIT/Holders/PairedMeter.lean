module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Spectator
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Trailing
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Sprout

/-!
# Paired meters

The cash ratios for a slot split agree with the omitted marker units. Rank
bounds at projected marks therefore pay for spectator rectangles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Slots Filter Pillar Supply
open scoped Ac

namespace Holders

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {s : Station I} {U : UFrame I} {x y w : Qty}
variable {S T : Finset ℕ} {P Q R : h.Panel} {E : Battery M}
variable {A B : I → Tokens} {m : I → Marker}

namespace Paired

variable (k : h.Paired s S T)
include k

omit k in
theorem wild_bound (b : s.wild.MarkBounded M) (x : Qty) :
    ∃ C : ℝ, 0 < C ∧ ∀ A m, OrdMark s.wild x A m → ∀ᶠ i in s.U.f,
      (M.bench i).rank (M.V i (A i)) / s.unit m i ≤ C := by
  obtain ⟨C,h⟩ := b x
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun A m z => (h A m z).mono fun _ q => q.trans (le_max_left ..)⟩

theorem project (z : OrdMark s x A m) :
    OrdMark (s.onSlots S) (x.onSlots S) (words A S) (markers m S) := z.onSlots k.knobs _

theorem cash_split (z : OrdMark s x A m) :
    ∀ᶠ i in s.U.f, (h.cash s m).unit i =
      (h.cash (s.onSlots S) (markers m S)).unit i * (s.onSlots T).unit (markers m T) i := by
  filter_upwards [z.toMark.unit_split k.split] with i hi
  rw [cash_unit,cash_unit,hi,mul_assoc]

theorem meter_bound (y : Qty) :
    ∃ C : ℝ, 0 < C ∧ ∀ x A m, OrdMark s x A m →
      ∀ B, OrdMark (s.onSlots T).wild y B (markers m T) →
      ∀ᶠ i in s.U.f, (h i).g.rank (M.V i (B i)) / (h.cash s m).unit i ≤
        C / (h.cash (s.onSlots S) (markers m S)).unit i := by
  obtain ⟨C,c,b⟩ := wild_bound k.right y
  refine ⟨C,c,?_⟩
  intro x A m z B o
  filter_upwards [k.valid, k.cash_split z, b _ _ o,
    (h.cash (s.onSlots S) (markers m S)).pos] with i v e d a
  have r : (h i).g.rank (M.V i (B i)) = _ := v.rank _
  rw [e,r,mul_comm,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right d a.le

theorem meter_of_mark (z : OrdMark s x A m)
    (o : OrdMark (s.onSlots T).wild y B (markers m T)) :
    h.Metered (h.cash (s.onSlots S) (markers m S)) (h.cash s m) (fun i => M.V i (B i)) := by
  obtain ⟨C,c,b⟩ := k.meter_bound y
  exact ⟨C,c,b _ _ _ z _ o⟩

theorem meter (z : OrdMark s x A m) :
    h.Metered (h.cash (s.onSlots S) (markers m S)) (h.cash s m)
      (fun i => M.V i (words A T i)) :=
  k.meter_of_mark z (k.symm.project z).wild

theorem battery {c d : Cash s.U} {X : Battery M} (u : RankOne M s.U E) (b : h.Metered c d X) :
    h.Metered c d (bundle X E) := by
  obtain ⟨C,c0,w⟩ := b
  refine ⟨C,c0,?_⟩
  filter_upwards [k.valid,u,w] with i v r w
  have e : (h i).g.rank (E i) = 1 := (v.rank _).trans r
  unfold bundle
  rw [(h i).g.isRank.tensor,e,mul_one]
  exact w

theorem dense (p : h.Dense (s.onSlots S) (x.onSlots S) P)
    (q : h.Dense (s.onSlots T) (x.onSlots T) Q) :
    h.Dense s x (h.pair S T P Q) := by
  intro A m z
  refine ((p _ _ (k.project z)).rect (q _ _ (k.symm.project z)) (k.meter z)
    (k.symm.meter z)).moves ?_
  exact (k.piece z).mono fun _ j => ⟨_,h.pair_moves _ _ j⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem below (g : h.Below (s.onSlots S) (x.onSlots S) P Q) (R : h.Panel) :
    h.Below s x (h.pair S T P R) (h.pair S T Q R) := by
  intro A m z
  refine Cash.light_of_bound ((k.meter z).left (g _ _ (k.project z)) (R.on (words A T))) ?_
  exact (k.piece z).mono fun _ j =>
    (move_gap (h.pair_moves P R j) (h.pair_moves Q R j)).le

theorem continuous (x : Qty) {δ : ℝ} (d : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P Q R ε', ε' ≤ ε →
      h.UpTo (s.onSlots S) (x.onSlots S) P Q ε' →
      h.UpTo s x (h.pair S T P R) (h.pair S T Q R) δ := by
  obtain ⟨C,c,b⟩ := k.meter_bound (x.onSlots T)
  refine ⟨δ/C,div_pos d c,?_⟩
  intro P Q R ε' e g A m z
  filter_upwards [b _ _ _ z _ (k.symm.project z).wild,g _ _ (k.project z),
    k.piece z,(h.cash s m).pos] with i bi gi j pos
  rw [move_gap (h.pair_moves P R j) (h.pair_moves Q R j)]
  refine (div_le_div_of_nonneg_right ((h i).g.gap_left ..) pos.le).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left bi (gap_nonneg ..)).trans ?_
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  exact (le_div_iff₀ c).mp (gi.trans e)

set_option backward.isDefEq.respectTransparency.types false in
theorem top_pair : h.Below s x ⊤ (h.pair S T ⊤ ⊤) := by
  intro A m z
  refine Cash.light_of_le ((k.piece z).mono fun i j => ?_)
  have a := (h.pair_moves ⊤ ⊤ j).eq
  change (h i).c.map _ ((h i).g.rect ⊤ ⊤) = _ at a
  rw [Gadget.rect_top_top, (h i).c.map_top j.merge_iso] at a
  exact a.le

variable {Y : I → Tokens} {f : StepOp Y E}

theorem pay (a : Trailing (s.onSlots S) Y)
    (u : h.Pay (s.onSlots S) (x.onSlots S) P Q f) (R : h.Panel) :
    h.Pay s x (h.pair S T P R) (h.pair S T Q R) f := by
  intro A m z fit
  refine (k.meter z).transfer (R.on (words A T)) (u _ _ (k.project z) (fit.onSlots S)) ?_
  filter_upwards [k.piece z,k.extend z a,fit.disj] with i j j' d
  exact ⟨_,_,h.bow_moves P R j _,h.bow_moves Q R j' _,j.square j' f ⟨d,rfl⟩⟩

variable {n : ℕ} {F : Fin n → I → Tokens} {g : ∀ j, StepOp (F j) E}

theorem pull (a : ∀ j, Trailing (s.onSlots S) (F j)) (unit : RankOne M s.U E)
    (u : h.Pull (s.onSlots S) (x.onSlots S) P Q g)
    (r : h.Dense (s.onSlots T) (x.onSlots T) R) :
    h.Pull s x (h.pair S T P R) (h.pair S T Q R) g := by
  intro A m z fit
  refine ((u _ _ (k.project z) (fit.onSlots S)).rect k.deep (r _ _ (k.symm.project z))
    (k.meter z) (k.battery unit (k.symm.meter z)) ?_).moves ?_
  · intro j
    obtain ⟨_,o⟩ := (a j).mark (k.project z) ((fits_part fit j).onSlots S)
    exact k.battery unit (k.symm.meter_of_mark z o)
  · filter_upwards [k.piece z, eventually_all.mpr fun j => k.extend z (a j),
      eventually_all.mpr fun j => (fits_part fit j).disj] with i l ls d
    exact ⟨_,h.bow_moves P R l _,fun j =>
      ⟨_,h.bow_moves Q R (ls j) _,l.square (ls j) (g j) ⟨d j,rfl⟩⟩⟩

theorem generates (a : Trailing (s.onSlots S) (full F))
    (d : ∀ᶠ i in s.U.f, Pairwise (fun j l => Disjoint (F j i) (F l i)))
    (u : h.Generates (s.onSlots S) (x.onSlots S) P Q g) (R : h.Panel) :
    h.Generates s x (h.pair S T P R) (h.pair S T Q R) g := by
  refine ⟨u.1,?_⟩
  intro A m z fit
  refine (k.meter z).cover (R.on (words A T)) (u.2 _ _ (k.project z) (fit.onSlots S)) ?_
  filter_upwards [k.extend z a,
    eventually_all.mpr fun j => k.extend_sub z a (partial_sub_full F j),
    eventually_all.mpr (cat_last (s := s) fit d)] with i l ls c
  exact ⟨_,h.bow_moves Q R l _,fun j =>
    ⟨_,h.bow_moves P R (ls j) _,(ls j).square l (g j) (c j)⟩⟩

variable {P₁ P₂ Q₁ Q₂ : h.Panel}

theorem raises (a : ∀ j, Trailing (s.onSlots S) (F j))
    (r : h.Dense (s.onSlots T) (y.onSlots T) R)
    (z : h.Raises (s.onSlots S) (x.onSlots S) (y.onSlots S) P Q P₁ Q₁ F) :
    h.Raises s x y (h.pair S T P R) (h.pair S T Q R)
      (h.pair S T P₁ R) (h.pair S T Q₁ R) F := by
  obtain ⟨E,f,u,p,q⟩ := z
  exact ⟨E,f,u,fun j => k.pay (a j) (p j) R,k.pull a u q r⟩

omit k in
theorem grow_left (b : StepWidth (s.onSlots S) w) (x : Qty) (n : ℕ) :
    Qty.onSlots (x + n • w) S = x.onSlots S + n • w := by
  rw [add,nsmul,self b.1]

theorem stay_right (b : StepWidth (s.onSlots S) w) (x : Qty) (n : ℕ) :
    Qty.onSlots (x + n • w) T = x.onSlots T := by
  rw [add,nsmul,zero b.1 k.split.disjoint,smul_zero,add_zero]

theorem peeling {l} (b : StepWidth (s.onSlots S) w)
    (r : h.Dense (s.onSlots T) (y.onSlots T) R)
    (z : h.Peeling (s.onSlots S) (x.onSlots S) (y.onSlots S) P Q P₁ Q₁ P₂ Q₂ w l n) :
    h.Peeling s x y (h.pair S T P R) (h.pair S T Q R) (h.pair S T P₁ R)
      (h.pair S T Q₁ R) (h.pair S T P₂ R) (h.pair S T Q₂ R) w l n := by
  intro F B d
  have C (j) := (B j).onSlots k.knobs b
  obtain ⟨p,q⟩ := z F C d
  refine ⟨k.raises (fun j => (C j).trailing b) r p, fun j => ?_⟩
  obtain ⟨E,f,u,g,a⟩ := q j
  refine ⟨E,f,u,k.generates ((C j).trailing b) (B j).disj g R,fun i => ?_⟩
  apply k.pay (((C j).steps i).trailing b)
  rw [grow_left b]
  exact a i

/-- Tensor-extension induction for the positive rules.

The spectator is green. We assume that extending it trivially by top in the
active slots already gives a positive-rule certificate. Thus we can begin
first with a top spectator, then iterate in the opposite order. -/
theorem weeds (sp : h.Green (s.onSlots T) R)
    (start : ∀ x y, s.F.White x → s.F.White y →
      h.Weeds s x y (h.pair S T ⊤ R) (h.pair S T ⊤ R))
    (hx : s.F.White x) (hy : s.F.White y)
    (z : h.Weeds (s.onSlots S) (x.onSlots S) (y.onSlots S) P Q) :
    h.Weeds s x y (h.pair S T P R) (h.pair S T Q R) := by
  have sal {P} (a : Panel.Sal (s.onSlots S).U P) := k.sal_pair a sp.sal
  generalize ex : x.onSlots S = a at z
  generalize ey : y.onSlots S = b at z
  induction z generalizing x y with
  | top =>
    exact .mono _ _ (sal sal_top) (sal sal_top)
      (k.below below_top _) .refl (start _ _ hx hy)
  | mono _ _ p q l r _ ih =>
    cases ex; cases ey
    exact .mono _ _ (sal p) (sal q) (k.below l _) (k.below r _) (ih hx hy rfl rfl)
  | limit _ _ p q _ ih =>
    cases ex; cases ey
    apply Weeds.of_approx
    intro δ d
    obtain ⟨ε,e,l⟩ := k.continuous x d
    obtain ⟨ε',e',r⟩ := k.continuous y d
    have d' := lt_min e e'
    exact ⟨_,_, sal (p _ d').1, sal (q _ d').1,
      l _ _ _ _ (min_le_left ..) (p _ d').2,
      r _ _ _ _ (min_le_right ..) (q _ d').2,
      ih _ d' hx hy rfl rfl⟩
  | raise n _ _ p q w z _ ih =>
    cases ex; cases ey
    have b := w.of_onSlots
    refine .raise n _ _ (sal p) (sal q) b ?_
      (ih (white_plus hx b) (white_plus hy b)
        (by rw [add,self w.1]) (by rw [add,self w.1]))
    intro F B
    have C := B.onSlots k.knobs w
    exact k.raises (fun j => (C.steps j).trailing w)
      (sp.dense _ (white hy _)) (z F C)
  | peel n m _ _ _ _ p q p' q' w z _ ih =>
    cases ex; cases ey
    have b := w.of_onSlots
    exact .peel n m _ _ _ _ (sal p) (sal q) (sal p') (sal q') b
      (k.peeling w (sp.dense _ (white hy _)) z)
      (ih (white_plus_n hx b m) (white_plus_n hy b m)
        (grow_left w ..) (grow_left w ..))

end Paired

set_option backward.isDefEq.respectTransparency.types false in
theorem top_green : h.Green s ⊤ :=
  ⟨sal_top, fun _ _ _ _ _ => ⟨0,le_rfl,Cash.light_of_le (.of_forall fun _ => le_top)⟩,
    fun _ _ _ _ => .top⟩

theorem Paired.green (k : h.Paired s S T)
    (a : h.Green (s.onSlots S) P) (b : h.Green (s.onSlots T) Q) :
    h.Green s (h.pair S T P Q) where
  sal := k.sal_pair a.sal b.sal
  dense _ hx := k.dense (a.dense _ (white hx _)) (b.dense _ (white hx _))
  weeds _ _ hx hy := by
    refine k.weeds b ?_ hx hy (a.weeds _ _ (white hx _) (white hy _))
    intro _ _ hx' hy'
    rw [pair_comm]
    exact k.symm.weeds top_green (fun _ _ _ _ => .of_top k.symm.top_pair)
      hx' hy' (b.weeds _ _ (white hx' _) (white hy' _))

theorem pairTarget (h : Holders p) : h.PairTarget :=
  fun {_ _ _} k {_ _} a b => k.green a b

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
