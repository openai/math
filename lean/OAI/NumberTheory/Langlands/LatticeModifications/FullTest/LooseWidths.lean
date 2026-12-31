module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inspect
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestWidths
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild

/-!
# Widths, products and metered contexts (adapted from `FullTestWidths`)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter Topology

variable {I : Type} {s : Station I}

section
variable {N : I → Ac.{0}} {p q : Sheet N Idle}

theorem WideL.clean (a : WideL s p) : p.box.Clean s.U := by
  filter_upwards [a.term] with i h j using (h j).1

variable [∀ i, Tensor (N i)]

theorem WideL.mul (a : WideL s p) (b : WideL s q)
    (d : Fresh s.U p.box q.box) : WideL s (p*q) where
  approaches := a.approaches.add b.approaches
  allowed := (a.allowed.union b.allowed).mono (a.clean.use_mul b.clean)
  term := by
    filter_upwards [a.term,b.term,a.clean.cat b.clean d] with i a b c
    rw [Sheet.mul_box]
    rintro ⟨j,k⟩
    refine ⟨(c j k).1, ?_⟩
    rw [(c j k).2.2, Tokens.width_union (c j k).2.1]
    refine ⟨le_trans (le_of_eq ?_) (add_le_add (a j).2.1 (b k).2.1), add_le_add (a j).2.2 (b k).2.2⟩
    change p.tag.width + q.tag.width + (p.tag.width + q.tag.width) -
      (p.tag.year i + q.tag.year i) = _
    abel

end

variable {M : Machine I} {r : Roles I} {p q : Sheet M.N Idle} {m : I → Marker}

theorem Meter.relax (a : Meter s m p) : MeterL s m p :=
  ⟨a.toWide.relax, a.regular, a.badge, a.mass⟩

theorem Broad.relax (a : Broad M s r p) : BroadL M s r p :=
  ⟨a.toWide.relax, a.usage, a.bound⟩

namespace BroadL

theorem tends (a : BroadL M s r p) :
    Tendsto (weight M p.box) s.U.f (𝓝 (rank M s.U p.box)) :=
  tendsto_bounded a.bound (.of_forall (weight_nonneg _ _))

theorem nonneg (a : BroadL M s r p) :
    0 ≤ rank M s.U p.box :=
  ge_of_tendsto a.tends (.of_forall (weight_nonneg _ _))

theorem tends_mul (a : BroadL M s r p) (b : BroadL M s r q) :
    Tendsto (weight M (p.box.mul q.box)) s.U.f (𝓝 (rank M s.U p.box * rank M s.U q.box)) := by
  rw [funext (weight_mul M p.box q.box)]
  exact a.tends.mul b.tends

theorem rank_mul (a : BroadL M s r p) (b : BroadL M s r q) :
    rank M s.U (p.box.mul q.box) = rank M s.U p.box * rank M s.U q.box :=
  (a.tends_mul b).limUnder_eq

theorem mul (a : BroadL M s r p) (b : BroadL M s r q) (d : Fresh s.U p.box q.box) :
    BroadL M s r (p*q) where
  toWideL := a.toWideL.mul b.toWideL d
  usage := (a.usage.union b.usage).mono (a.clean.use_mul b.clean)
  bound := bounded_above (a.tends_mul b)

theorem regular (a : BroadL M s r p) : s.Open p.box.use :=
  ⟨a.usage.spare.roleSpare,a.usage.regular⟩

end BroadL

theorem MeterL.hasMass (a : MeterL s m p) : ∃ x, HasMass s m p.box x :=
  ⟨_,tendsto_bounded a.mass (.of_forall fun i =>
      mul_nonneg (weight_nonneg ..) (s.unit_pos m i).le)⟩

theorem mass_mulL {b : Batch M.N} {x} (h : HasMass s m b x)
    (a : BroadL M s r p) :
    HasMass s m (b.mul p.box) (x * rank M s.U p.box) := by
  apply (Tendsto.mul h a.tends).congr'
  exact .of_forall fun i => by dsimp; rw [weight_mul, mul_right_comm]

theorem MeterL.mul (a : MeterL s m p) (b : BroadL M s r q)
    (d : Fresh s.U p.box q.box)
    (e : s.Before q.box.use (fun i => (m i).word)) :
    MeterL s m (p*q) where
  toWideL := a.toWideL.mul b.toWideL d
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
    exact bounded_above (mass_mulL h b)

theorem BroadL.meter (a : BroadL M s r p) {x : Context M Idle}
    (h : x.OK s) (u : x.Use s p.box.use) : MeterL s x.stamp.mark (x.sheet * p) :=
  (Meter.ofMarked h.marked).relax.mul a (h.fresh u) u.2

section
variable {N : I → Ac.{0}}

/-- Equivalent uniform-width formulation without brackets. -/
structure UniformL (s : Station I) (b : Batch N) (x : Col → ℚ) : Prop where
  supports : s.F.supports x
  allowed : Allowed s.U s.K s.F b.use
  terms : ∀ᶠ i in s.U.f, ∀ j,
    let A := word ((b i).term j)
    deg A = ((b i).term j).g ∧ s.F.supports A.width
  approaches (c ε) : 0 < ε → ∀ᶠ i in s.U.f, ∀ j, |(word ((b i).term j)).width c - x c| < ε

theorem WideL.uniform {p : Sheet N Idle} (a : WideL s p) :
    UniformL s p.box p.tag.width where
  supports := a.approaches.supports
  allowed := a.allowed
  terms := by
    filter_upwards [a.term,a.approaches.current] with i h y j
    refine ⟨(h j).1,fun c k => le_antisymm (((h j).2.2 c).trans_eq ?_) ?_⟩
    · exact y c k
    · simpa [y c k, a.approaches.supports c k] using (h j).2.1 c
  approaches c ε e := by
    filter_upwards [a.term, (tendsto_pi_nhds.mp a.approaches.tendsto c).eventually
      (gt_mem_nhds ((lt_add_iff_pos_right (a := p.tag.width c)).mpr e))] with i h y j
    rw [abs_lt]
    have l := (h j).2.1 c
    rw [Pi.sub_apply, Pi.add_apply] at l
    constructor <;> linarith only [l,(h j).2.2 c,y]

theorem uniformL_iff (b : Batch N) (x : Col → ℚ) :
    UniformL s b x ↔ ∃ y, WideL s ⟨b, ⟨x,y,0⟩⟩ := by
  constructor
  · classical
    intro a
    let v i c : Option (b i).idx → ℚ :=
      fun j => Option.elim j (x c) (fun j => x c + |(word ((b i).term j)).width c - x c|)
    let y i c := Finset.univ.sup' Finset.univ_nonempty (v i c)
    have h (i c j) : v i c j ≤ y i c := Finset.le_sup' _ (Finset.mem_univ _)
    refine ⟨y,⟨a.supports,?_,.of_forall fun i c => h i c none,?_⟩,a.allowed,?_⟩
    · filter_upwards [a.terms] with i r c n
      change y i c = 0
      refine le_antisymm ((Finset.sup'_le_iff ..).mpr ?_)
        ((a.supports c n).ge.trans (h i c none))
      rintro (_ | j) -
      · exact (a.supports c n).le
      simp [v, (r j).2 c n, a.supports c n]
    · change Tendsto y s.U.f (𝓝 x)
      refine tendsto_pi_nhds.mpr fun c => tendsto_order.mpr
        ⟨fun _ r => .of_forall fun i => r.trans_le (h i c none), fun u r => ?_⟩
      filter_upwards [a.approaches c (u - x c) (sub_pos.mpr r)] with i g
      refine (Finset.sup'_lt_iff ..).mpr ?_
      rintro (_ | j) -
      · exact r
      exact lt_sub_iff_add_lt'.mp (g j)
    · filter_upwards [a.terms] with i r j
      have e c := h i c (some j)
      change ∀ c, x c + |(word ((b i).term j)).width c - x c| ≤ y i c at e
      change _ ∧ x + x - y i ≤ (word ((b i).term j)).width ∧ _ ≤ y i
      refine ⟨(r j).1, fun c => ?_,fun c => ?_⟩
      · rw [Pi.sub_apply,Pi.add_apply]
        linarith only [e c, neg_le_abs ((word ((b i).term j)).width c - x c)]
      · linarith only [e c, le_abs_self ((word ((b i).term j)).width c - x c)]
  · rintro ⟨_,a⟩
    exact a.uniform

theorem WideL.nn {p : Sheet N Idle} (a : WideL s p) (t : Inside s.F p.tag.width) :
    YearNN s.U p.box := by
  have h : ∀ᶠ i in s.U.f, ∀ c : s.F, ∀ j, |(word ((p.box i).term j)).width c -
      p.tag.width c| < p.tag.width c :=
    eventually_all.mpr fun c => a.uniform.approaches _ _ (t _ c.property)
  filter_upwards [a.uniform.terms,h] with i r e j c
  by_cases k : c ∈ s.F
  · exact (sub_lt_iff_lt_add'.mp (abs_sub_lt_iff.mp (e ⟨c,k⟩ j)).2
      |> (lt_add_iff_pos_left _).mp).le
  exact ((r j).2 c k).ge

end

theorem Inside.white {F : Face} {x} (t : Inside F x) (h : F.supports x) : F.White x :=
  ⟨h,fun c => if k : c ∈ F then (t c k).le else (h c k).ge, fun r w => by
    obtain ⟨⟨_,k⟩,e,rfl⟩ := Finset.mem_image.mp w
    exact ⟨k,t _ e⟩⟩

theorem MeterL.glint (a : MeterL s m p) (t : Inside s.F p.tag.width) : GlintL s m p :=
  ⟨a,t.white a.approaches.supports,a.toWideL.nn t⟩

theorem GlintL.twinkle (a : GlintL s m p) : Twinkle s (fun c => p.tag.width c) m p.box where
  allowed := a.allowed
  terms := by
    filter_upwards [a.uniform.terms,a.nn,a.badge] with i h k m j
    exact ⟨(h j).1,(h j).2,k j,m.1 j⟩
  slots := a.badge.mono fun _ m => m.2.1.1
  widths c ε e := by
    obtain ⟨w,v,r⟩ := exists_rat_btwn e
    filter_upwards [a.uniform.approaches c w (by exact_mod_cast v)] with i k j
    apply lt_trans _ r
    unfold Tokens.widthR
    exact_mod_cast k j
  positive r w := by
    obtain ⟨k,v⟩ := a.white.positive _ w
    exact ⟨k,by_contra fun n => v.ne (a.approaches.supports _ n).symm,by exact_mod_cast v⟩
  mass := a.mass

theorem BroadL.meter_stamp (a : BroadL M s r p) {b : Stamp M} (h : b.Normal s)
    (e : s.Before p.box.use b.text) :
    MeterL s b.mark (b.sheet _ * p) :=
  (Meter.ofMarked h.marked).relax.mul a (by
    change ∀ᶠ i in s.U.f, Disjoint (b.batch.use i) _
    rw [Stamp.use]; exact e.disjoint.mono fun _ h => h.symm) e

theorem BroadL.stamped_fresh (a : BroadL M s r p) {b : Stamp M} (h : b.Normal s)
    {c : Batch M.N} (d : Fresh s.U p.box c) (e : s.Before c.use b.text) :
    Fresh s.U (b.sheet _ * p).box c := by
  have t := (Meter.ofMarked (h.marked (D := Idle))).clean.use_mul a.clean
  change ∀ᶠ i in s.U.f, ((b.sheet _ * p).box.use i) ⊆ b.batch.use i ∪ p.box.use i at t
  rw [Stamp.use] at t
  filter_upwards [t,d,e.disjoint] with i w d e
  exact (Finset.disjoint_union_left.mpr ⟨e.symm,d⟩).mono_left w

theorem BroadL.stamped (a : BroadL M s r p) {b : Stamp M} (h : b.Final s)
    {r'} (t : BroadL M s r' q) (d : Fresh s.U p.box q.box) :
    MeterL s b.mark (b.sheet _ * p * q) := by
  have e := h.2 _ t.allowed t.usage.spare
  exact (a.meter_stamp h.1 (h.2 _ a.allowed a.usage.spare)).mul
    t (a.stamped_fresh h.1 d e) e

namespace Stock

theorem MarkedPositive.final [Serre.Available.{0}] {S : Stock M} {n} {X : Board M Idle n}
    (pass : S.MarkedPositive X) {b : Stamp M} (h : b.Final S.s) {r r'}
    (ctx : BroadL M S.s r p) (broad : ∀ v, BroadL M S.s r' (X.obj v))
    (fresh : ∀ v, Fresh S.U p.box (X.obj v).box)
    (inside : ∀ v, Inside S.F (p.tag.width + (X.obj v).tag.width)) :
    S.reader.Exact (X.wl (b.sheet _ * p)) := by
  obtain ⟨_,m⟩ := (ctx.meter_stamp h.1 (h.2 _ ctx.allowed ctx.usage.spare)).hasMass
  refine pass m (fun v => (ctx.stamped h (broad v) (fresh v)).glint ?_)
  change Inside S.F (0 + p.tag.width + (X.obj v).tag.width)
  rw [zero_add]
  exact inside v

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
