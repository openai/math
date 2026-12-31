module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Width bounds, products, and metered contexts

Includes adaptations of `PIT.Goods`, `PIT.Context`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter Topology

variable {I : Type} {s : Station I}

section
variable {N : I → Ac.{0}} {p q : Sheet N Idle}

theorem Wide.ofClear (a : Clear s p) : Wide s p where
  approaches := a.approaches
  allowed := a.allowed
  term := by
    filter_upwards [a.term,a.approaches.le] with i h l j
    specialize h j
    exact ⟨h.1,l.trans h.2.ge,h.2.le⟩

theorem Wide.clean (a : Wide s p) : p.box.Clean s.U := by
  filter_upwards [a.term] with i h j using (h j).1

variable [∀ i, Tensor (N i)]

theorem Wide.mul (a : Wide s p) (b : Wide s q)
    (d : Fresh s.U p.box q.box) : Wide s (p*q) where
  approaches := a.approaches.add b.approaches
  allowed := (a.allowed.union b.allowed).mono (a.clean.use_mul b.clean)
  term := by
    filter_upwards [a.term,b.term,a.clean.cat b.clean d] with i a b c
    rw [Sheet.mul_box]
    rintro ⟨j,k⟩
    refine ⟨(c j k).1, ?_⟩
    rw [(c j k).2.2, Tokens.width_union (c j k).2.1]
    exact ⟨add_le_add (a j).2.1 (b k).2.1, add_le_add (a j).2.2 (b k).2.2⟩

end

variable {M : Machine I} {r : Roles I} {p q : Sheet M.N Idle} {m : I → Marker}

namespace Broad

theorem ofParcel (a : Parcel M s r p) : Broad M s r p :=
  ⟨Wide.ofClear a.toClear, a.usage, a.bound⟩

theorem tends (a : Broad M s r p) :
    Tendsto (weight M p.box) s.U.f (𝓝 (rank M s.U p.box)) :=
  tendsto_bounded a.bound (.of_forall (weight_nonneg _ _))

theorem nonneg (a : Broad M s r p) :
    0 ≤ rank M s.U p.box :=
  ge_of_tendsto a.tends (.of_forall (weight_nonneg _ _))

theorem tends_mul (a : Broad M s r p) (b : Broad M s r q) :
    Tendsto (weight M (p.box.mul q.box)) s.U.f (𝓝 (rank M s.U p.box * rank M s.U q.box)) := by
  rw [funext (weight_mul M p.box q.box)]
  exact a.tends.mul b.tends

theorem rank_mul (a : Broad M s r p) (b : Broad M s r q) :
    rank M s.U (p.box.mul q.box) = rank M s.U p.box * rank M s.U q.box :=
  (a.tends_mul b).limUnder_eq

theorem one : Broad M s r 1 := ofParcel .one

theorem mul (a : Broad M s r p) (b : Broad M s r q) (d : Fresh s.U p.box q.box) :
    Broad M s r (p*q) where
  toWide := a.toWide.mul b.toWide d
  usage := (a.usage.union b.usage).mono (a.clean.use_mul b.clean)
  bound := bounded_above (a.tends_mul b)

theorem regular (a : Broad M s r p) : s.Open p.box.use :=
  ⟨a.usage.spare.roleSpare,a.usage.regular⟩

end Broad

theorem Meter.ofMarked (a : Marked s m p) : Meter s m p :=
  ⟨Wide.ofClear a.toClear,a.regular,a.badge,a.mass⟩

theorem Meter.hasMass (a : Meter s m p) : ∃ x, HasMass s m p.box x :=
  ⟨_,tendsto_bounded a.mass (.of_forall fun i =>
      mul_nonneg (weight_nonneg ..) (s.unit_pos m i).le)⟩

theorem mass_mul {b : Batch M.N} {x} (h : HasMass s m b x)
    (a : Broad M s r p) :
    HasMass s m (b.mul p.box) (x * rank M s.U p.box) := by
  apply (Tendsto.mul h a.tends).congr'
  exact .of_forall fun i => by dsimp; rw [weight_mul, mul_right_comm]

theorem Meter.mul (a : Meter s m p) (b : Broad M s r q)
    (d : Fresh s.U p.box q.box)
    (e : s.Before q.box.use (fun i => (m i).word)) :
    Meter s m (p*q) where
  toWide := a.toWide.mul b.toWide d
  regular := (a.regular.union b.regular).mono (a.clean.use_mul b.clean)
  badge := by
    rw [Sheet.mul_box]
    filter_upwards [a.badge, a.clean.cat b.clean d,e] with i h c e
    refine ⟨?_,h.2⟩
    rintro ⟨j,k⟩
    rw [(c j k).2.2]
    exact (h.1 j).union (e.mono (q.box.subset_use i k) (Finset.Subset.refl _))
  mass := by
    obtain ⟨_,h⟩ := a.hasMass
    exact bounded_above (mass_mul h b)

theorem Broad.meter (a : Broad M s r p) {x : Context M Idle}
    (h : x.OK s) (u : x.Use s p.box.use) : Meter s x.stamp.mark (x.sheet * p) :=
  (Meter.ofMarked h.marked).mul a (h.fresh u) u.2

theorem Broad.mass (a : Broad M s r p) {x : Context M Idle} (h : x.OK s) :
    HasMass s x.stamp.mark (x.sheet * p).box (rank M s.U x.pre.box * rank M s.U p.box) :=
  mass_mul h.hasMass a

theorem approaches_sandwich {w y : I → Col → ℚ} {x}
    (a : Approaches s.U s.F y x) (h : ∀ᶠ i in s.U.f, x ≤ w i ∧ w i ≤ y i) :
    Approaches s.U s.F w x where
  supports := a.supports
  le := h.mono fun _ => And.left
  current := by
    filter_upwards [a.current,h] with i t b c n
    exact le_antisymm ((b.2 c).trans_eq (t c n)) ((a.supports c n) ▸ b.1 c)
  tendsto := tendsto_pi_nhds.mpr fun c =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pi_nhds.mp a.tendsto c)
      (h.mono fun _ b => b.1 c) (h.mono fun _ b => b.2 c)

theorem Wide.width {N : I → Ac.{0}} {p : Sheet N Idle}
    (a : Wide s p) {A : I → Tokens}
    (sel : ∀ᶠ i in s.U.f, ∃ j, A i = word ((p.box i).term j)) :
    HasWidth s.U s.F A p.tag.width := by
  apply approaches_sandwich a.approaches
  filter_upwards [a.term,sel] with i h ⟨j,e⟩
  change _ ≤ (A i).width ∧ (A i).width ≤ _
  rw [e]
  exact (h j).2

/-- Uniform-from-above, without an explicit year bound. -/
structure Uniform {N : I → Ac.{0}} (s : Station I)
    (b : Batch N) (x : Col → ℚ) : Prop where
  supports : s.F.supports x
  allowed : Allowed s.U s.K s.F b.use
  terms : ∀ᶠ i in s.U.f, ∀ j,
    let A := word ((b i).term j)
    deg A = ((b i).term j).g ∧ s.F.supports A.width ∧ x ≤ A.width
  approaches (c) : ∀ u, x c < u → ∀ᶠ i in s.U.f, ∀ j, (word ((b i).term j)).width c < u

theorem uniform_iff {N : I → Ac.{0}} (b : Batch N) (x : Col → ℚ) :
    Uniform s b x ↔ ∃ y, Wide s ⟨b, ⟨x,y,0⟩⟩ := by
  constructor
  · classical
    intro a
    let v i c : Option (b i).idx → ℚ :=
      fun j => Option.elim j (x c) (fun j => (word ((b i).term j)).width c)
    let y i c := Finset.univ.sup' Finset.univ_nonempty (v i c)
    have h (i c j) : v i c j ≤ y i c := Finset.le_sup' _ (Finset.mem_univ _)
    refine ⟨y,⟨a.supports,?_,.of_forall fun i c => h i c none,?_⟩,a.allowed,?_⟩
    · filter_upwards [a.terms] with i r c n
      change y i c = 0
      refine le_antisymm ((Finset.sup'_le_iff ..).mpr ?_)
        ((a.supports c n).ge.trans (h i c none))
      rintro (_ | j) -
      · exact (a.supports c n).le
      exact ((r j).2.1 c n).le
    · change Tendsto y s.U.f (𝓝 x)
      refine tendsto_pi_nhds.mpr fun c => tendsto_order.mpr
        ⟨fun _ r => .of_forall fun i => r.trans_le (h i c none), fun u r => ?_⟩
      filter_upwards [a.approaches c u r] with i g
      refine (Finset.sup'_lt_iff ..).mpr ?_
      rintro (_ | j) -
      · exact r
      exact g j
    · filter_upwards [a.terms] with i r j
      exact ⟨(r j).1,(r j).2.2,fun c => h i c (some j)⟩
  · rintro ⟨y,a⟩
    have x0 : s.F.supports x := a.approaches.supports
    refine ⟨x0,a.allowed,?_,fun c u e => ?_⟩
    · filter_upwards [a.term,a.approaches.current] with i h k j
      refine ⟨(h j).1,fun c n => ?_,(h j).2.1⟩
      exact le_antisymm (((h j).2.2 c).trans_eq (k c n))
        ((x0 c n).ge.trans ((h j).2.1 c))
    · have g : Tendsto (fun i => y i c) s.U.f (𝓝 (x c)) :=
        tendsto_pi_nhds.mp a.approaches.tendsto c
      filter_upwards [a.term,g.eventually (gt_mem_nhds e)] with i h k j
      exact ((h j).2.2 c).trans_lt k

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
