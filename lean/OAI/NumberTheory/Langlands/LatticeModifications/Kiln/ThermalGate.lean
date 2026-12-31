module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.TollRank
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.ThermalTeam

/-!
# Actor gate test

Telescope first differences using coal; at grain sufficiently small
the debt of the signed assignment fits the margin allowed in the gate test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y Z : Badges}
variable {L : Face} {c : Cell Badge} {J : Finset Badges} {a g : ℝ}
variable {R ε δ : ℝ}

namespace Baked

variable (b : Baked U S d r p v)
include b

section

variable [ChartKit] [SemiRotorKit.{0,0}] [Mirror.BoardKit] (f : S.Fee s L c a g)
include f

local notation "P" => curve v s L

lemma tally (j : J ⊆ c.G) :
    Cap U (scale r c.A)
      (fun i => - (p i).G.rank ((p i).g.weave.v ⟨c.A,J⟩))
      (- P a + (P (a+g) - P (a+g-J.card*g))) := by
  induction J using Finset.induction_on with
  | empty =>
    simpa [curve,f.width_base] using (b.fresh f.base).neg.cap
  | @insert Y J y ih =>
    have step := b.drop (fee_smaller f j (Finset.insert_nonempty ..)) y
    refine ((ih ((Finset.subset_insert ..).trans j)).add step).congr ?_ |>.mono ?_
    · exact .of_forall fun i => neg_add_eq_sub _ _ |>.trans (by ring)
    · rw [Finset.card_insert_of_notMem y,Nat.cast_add,Nat.cast_one,
        show a+g - (J.card + 1 : ℝ)*g = a-J.card*g by ring]
      exact le_of_eq (by ring)

lemma debt (ha : a ≤ R) (grain : g ≤ d.tune.grain R ε δ) :
    Cap U (scale r c.A) (fun i => (p i).debt c) (iceScore P c.G a g + d.room R ε δ) := by
  simp only [Stove.debt,sub_eq_add_neg]
  refine ((b.column f).cap.add (b.tally f (Finset.Subset.refl _))).mono ?_
  have law := b.steam.curve_law f
  have m : P (a-c.G.card*g) ≤ P (a+g-c.G.card*g) :=
    law.mono (sub_pos.mpr f.surplus) (by linarith [f.grain_pos])
  have q : P (a+g) - P a ≤ d.room R ε δ := calc
    _ ≤ (a+g-a)*d.slope R :=
      law.slope (fee_base_pos f) (by linarith [f.grain_pos]) (by linarith [fee_cost_pos f])
    _ ≤ _ := by rw [add_sub_cancel_left]; exact (le_div_iff₀ (d.slope_pos _)).mp grain
  unfold iceScore
  linarith

end

lemma gate [Mirror.MirrorKit] [SemiRotorKit.{0,0}] [RotorKit.{0,0}] [ChartKit] :
    Gate U S d.tune r (fun i => (p i).G.counter) (fun i => (p i).g.weave) := by
  intro R ε δ hR he hd s L c a g X f x k ha hx hg grain
  let score := iceScore (curve v s L) c.G a g
  have room := d.room_lt hR he hd
  obtain ⟨z,hz,zlt⟩ := exists_between (add_lt_add_right room score)
  obtain ⟨w,wpos,wle,hw⟩ := yield_gt c.G (sub_lt_iff_lt_add.mpr zlt)
  have fog := b.steam.frost hR (show 0 < ε/4 by positivity) hd f x k ha hx hg _ wpos
  have tiny := b.errors f.base (fee_right f)
  have cap : Cap (era U p) (span p r c.A) (fun w => (p w.1).debt c) (score+d.room R ε δ) :=
    (Cap.reindex_iff (u := scale r c.A) (a := fun i => (p i).debt c)
      (U.bindFst (fun i => (p i).V))).mpr (b.debt f ha grain)
  have paid := (cap.add_zero tiny).bound (fun w => scale_pos w.1) hz
  have load := Load.one x.sub f.base.sub k.lags
  have width' : UpTo (2*R) (X ∪ c.A) := by
    intro i
    rw [width_union k.disj,Pi.add_apply,f.width_base,ray]
    split <;> linarith only [ha,hR,hx i]
  refine (((b.burns.and (b.mild he (.unary x))).and
    (b.quiet hR he (load.used x) load width')).and (U.eventually_bind.mp paid)).and
    (U.eventually_bind.mp fog) |>.mono ?_
  rintro i ⟨⟨⟨⟨hb,m⟩,q⟩,t⟩,n⟩
  intro u hu
  rw [show ε = 4*(ε/4) by ring]
  exact
    hb.gate (u := (r i).unit c.A) (fee_fits f) (.unary f.base) (fee_used f) (.unary x) (load.used x) k.disj
      (unit_pos ..).le wpos.le wle (d.tolerance_pos hR he hd).le (d.offset_pos _ he).le
      (d.offset_lt ..)
      (mul_lt_mul_of_pos_right (sub_lt_iff_lt_add.mp hw) (unit_pos ..)) m q t n u hu

end Baked

theorem thermostat [Mirror.MirrorKit] [SemiRotorKit.{0,0}] [RotorKit.{0,0}] [ChartKit] : Thermostat := by
  refine ⟨fun d => ⟨d.tune,?_⟩⟩
  intro I U S r p v b
  exact ⟨⟨fun h => b.rise h,fun h => b.rank h,fun h => b.emit h,fun h => b.square h,
    fun h => b.null h⟩,b.gate,b.joint⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
