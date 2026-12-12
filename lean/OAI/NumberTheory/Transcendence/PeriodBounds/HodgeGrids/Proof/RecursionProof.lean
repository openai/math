module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.Comparators
import OAI.Analysis.DirectedMetric

/-!
# Diamond induction and exactness of the grid recursion

*Arithmetic estimates* §G8. Both comparator variants. Reuses
`Neg.Oppose.close` from PeriodRelations; compare also `OAI.NumberTheory.Transcendence.IteratedPeriods.Zig.Grid`
(a related but different grid).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid.PuiseuxBounds

open LimitStates Filter Topology OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable [Digit] {α : Type} {B : Batch α} {t : Therm}
variable {P : PairGauge} {r : GridRateBounds} {K : LogScale B.U}

lemma cools (tr : B.Trace K) {a b : ComplexBandFamily B t Unit} (h : P.LowCost K a b) :
    Tendsto (fun i => P.H (a i) (b i)) B.U (𝓝 0) := by
  unfold PairGauge.LowCost at h
  have g := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp K.grows).mul h
  rw [zero_mul] at g
  exact g.congr fun i => by
    rw [Function.comp_apply,id_eq,← mul_assoc,
      div_mul_div_cancel₀ (tr.pos i).ne', div_self (tr.log_pos i).ne', one_mul]

variable [FullBandLaws] [B.VanishingBatch]

/-! ### Node recursion -/

variable {W : Square B t} {x : ℤ → ComplexBandFamily B t Unit} {m : Bool} {S : Sheet}

def mix {A : Type*} [Lattice A] (hi : Bool) (a b : A) : A :=
  bif hi then a ⊔ b else a ⊓ b

lemma GridComparators.mix (h : GridComparators S P r K W) (w : Recurs m S.z x W)
    {i hi} (f : Beyond S.z hi i) (g : S.s i) :
    W.node i = mix hi (W.node (left hi i)) (W.node (right hi i)) := by
  obtain ⟨a,b⟩ := S.fork f g
  rw [Square.node,f.raw w]
  cases m <;> cases hi
  · exact ((h.good a).shows.lowOut (h.good b).shows).2
  · exact ((h.good a).shows.highOut (h.good b).shows).2
  · exact ((h.good a).shows_normalizedLow (h.good b)).2
  · exact ((h.good a).shows_normalizedHigh (h.good b)).2

/-! ### Calibration of a square -/

structure Cell (lo a b hi : ComplexBand B t Unit) : Prop where
  meet : a ⊓ b = lo
  join : a ⊔ b = hi
  lowLeft : Step false lo a
  lowRight : Step true lo b
  highLeft : Step true a hi
  highRight : Step false b hi

/-- Length and metric data across a diagonal. -/
private structure Shape (a b : ComplexBand B t Unit) : Prop where
  fwd : a.D b = algebraMap ℝ _ t.width
  rev : b.D a = algebraMap ℝ _ t.width
  sq : a.sq b = algebraMap ℝ _ (2 * t.width ^ 2)

section
variable {lo a b hi : ComplexBand B t Unit}

private lemma Shape.below (meet : a ⊓ b = lo) (x : Step false lo a) (y : Step true lo b) :
    Shape a b where
  fwd := by rw [FullBand.D_via_inf, meet, x.length]
  rev := by rw [FullBand.D_via_inf, inf_comm, meet, y.length]
  sq := by rw [FullBand.sq_via_inf, meet, x.sq, y.sq, two_mul, map_add]

private lemma Shape.above (join : a ⊔ b = hi) (x : Step true a hi) (y : Step false b hi) :
    Shape a b where
  fwd := by rw [FullBand.D_via_sup, join, y.length]
  rev := by rw [FullBand.D_via_sup, sup_comm, join, x.length]
  sq := by rw [FullBand.sq_via_sup, join, x.sq, y.sq, two_mul, map_add]

private lemma Shape.cell (s : Shape a b) (meet : a ⊓ b = lo) (join : a ⊔ b = hi)
    (signs :
      (a ⊓ b).Signed true b ∧ a.Signed true (a ⊔ b) ∧
      (a ⊓ b).Signed false a ∧ b.Signed false (a ⊔ b)) : Cell lo a b hi := by
  subst lo hi
  have d : (a ⊓ b).Saturated (a ⊔ b) := by
    rw [FullBand.Saturated.diagonal_iff]
    refine ⟨⟨t.width + t.width, ?_⟩, ?_⟩
    · rw [s.fwd,s.rev,← map_add]
    · rw [s.fwd,s.rev,s.sq,← map_add,← map_mul]
      congr 1
      ring
  have build {x y : ComplexBand B t Unit} {p} (h : x.Saturated y) (g : x.Signed p y)
      (e : y.length - x.length = algebraMap ℝ _ t.width) :
      Step p x y :=
    ⟨h.le, e, by rw [h.sq,e,← map_mul,pow_two], g⟩
  obtain ⟨pl,ph,nl,nh⟩ := signs
  refine ⟨rfl,rfl,build d.left nl ?_,build d.right pl ?_,
    build (FullBand.Saturated.opposite'.mp d.right) ph ?_,
    build (FullBand.Saturated.opposite.mp d.left) nh ?_⟩
  · rw [← FullBand.D_via_inf,s.fwd]
  · rw [inf_comm, ← FullBand.D_via_inf,s.rev]
  · rw [sup_comm, ← FullBand.D_via_sup,s.rev]
  · rw [← FullBand.D_via_sup,s.fwd]

end

def floor (i : Pt) : Pt := i - (0,1)
def roof (i : Pt) : Pt := i + (1,0)

/-- The cell with upper-left vertex i. -/
abbrev Covers {X : Type*} (C : X → X → X → X → Prop) (f : Pt → X) (i : Pt) :=
  C (f (floor i)) (f i) (f (i+d)) (f (roof i))

section
omit [B.VanishingBatch]
variable {f : Pt → ComplexBand B t Unit} {i : Pt}

/-- Cells of weight one lower establish the lower sides. -/
lemma lowerSides
    (l : Covers Cell f (left true i))
    (r : Covers Cell f (right true i)) :
    Step false (f (floor i)) (f i) ∧ Step true (f (floor i)) (f (i+d)) := by
  -- left: top=i; right vertex=i−v=bottom
  -- right: top=i−v+h=i+d
  have a := l.highRight
  have b := r.highLeft
  rw [left_add, show roof (left true i) = i by simp [roof,left]] at a
  rw [show roof (right true i) = i+d by ext <;> simp [roof,right,d,sub_eq_add_neg]] at b
  exact ⟨a,b⟩

lemma higherSides
    (l : Covers Cell f (left false i))
    (r : Covers Cell f (right false i)) :
    Step true (f i) (f (roof i)) ∧ Step false (f (i+d)) (f (roof i)) := by
  have a := l.lowRight
  have b := r.lowLeft
  rw [left_add, show floor (left false i) = i by simp [floor,left]] at a
  rw [show floor (right false i) = i+d by ext <;> simp [floor,right,d,sub_eq_add_neg]] at b
  exact ⟨a,b⟩

end

/-- Main square induction. -/
lemma GridComparators.cells [Vec.MoreSpeed] (h : GridComparators whole P r K W) (tr : B.Trace K)
    (signs : Signs P B K t)
    (cheap : CheapSteps whole P K W) (recipe : Recipe m x W)
    {minus plus b c} (path : Path P K minus plus b c x) :
    ∀ i, Covers Cell W.node i := by
  have complete (i : Pt)
      (meet : W.node i ⊓ W.node (i+d) = W.node (floor i))
      (join : W.node i ⊔ W.node (i+d) = W.node (roof i))
      (shape : Shape (W.node i) (W.node (i+d))) :
      Covers Cell W.node i := by
    apply shape.cell meet join
    exact signs.diamond (h.good trivial) (h.good trivial) (h.lip trivial trivial)
      (by simpa using tr.weight_tendsto.mul (cools tr (cheap i trivial trivial)))
  have low (i : Pt) (e : total i ≤ 1) :
      W.node i ⊓ W.node (i+d) = W.node (floor i) := by
    have f : Beyond 1 false (floor i) := by
      simp [Beyond,floor,total]
      unfold total at e
      omega
    rw [h.mix recipe f trivial, ← left_add,
      show left false (floor i) = i by simp [left,floor]]
    rfl
  have high (i : Pt) (e : 1 ≤ total i) :
      W.node i ⊔ W.node (i+d) = W.node (roof i) := by
    have f : Beyond 1 true (roof i) := by
      simp [Beyond,roof,total]
      unfold total at e
      omega
    rw [h.mix recipe f trivial, ← left_add,
      show left true (roof i) = i by simp [left,roof]]
    rfl
  apply induction 1
  · intro i e
    apply complete i (low i e.le) (high i e.ge)
    unfold Square.node
    rw [recipe.line i e, recipe.line (i+d) ((total_d i).trans e)]
    exact ⟨path.D i.1, path.D' i.1,path.sq i.1⟩
  · intro i hi f l r
    cases hi
    · obtain ⟨a,b⟩ := higherSides l r
      have join := (signs.entering
        (h.good trivial) (h.good trivial) (h.good trivial) (h.trine trivial trivial trivial)
        a.saturated b.saturated a.signed b.signed).1
      exact complete i (low i (le_of_lt f)) join (.above join a b)
    · obtain ⟨a,b⟩ := lowerSides l r
      have meet := (signs.leaving
        (h.good trivial) (h.good trivial) (h.good trivial) (h.trine trivial trivial trivial)
        b.saturated a.saturated b.signed a.signed).1
      rw [inf_comm] at meet
      exact complete i meet (high i (le_of_lt f)) (.below meet a b)

/-! ### Pasting via Negative Ladder -/

section
omit [Digit] [FullBandLaws]
open Relation
variable {L : Type*} [Lattice L]

private def graph (f : Pt → L) (i : Pt) : Pt × L := (i,f i)
private def Edge (f : Pt → L) (v : Pt) (x y : Pt × L) :=
  ∃ i, x = graph f i ∧ y = graph f (i+v)

/-- Unit squares tile. -/
theorem paste (f : Pt → L)
    (meet : ∀ i, f i ⊓ f (i+d) = f (floor i))
    (join : ∀ i, f i ⊔ f (i+d) = f (roof i))
    (x y : Pt) :
    f x ⊓ f y = f (x ⊓ y) ∧ f x ⊔ f y = f (x ⊔ y) := by
  have tile (i : Pt) :
      graph f i ⊓ graph f (i+d) = graph f (floor i) ∧
      graph f i ⊔ graph f (i+d) = graph f (roof i) := by
    refine ⟨Prod.ext ?_ (meet i), Prod.ext ?_ (join i)⟩ <;>
      ext <;> simp [graph,d,floor,roof, sub_eq_add_neg]
  have h : OAI.Analysis.DirectedMetric.Diamond (Edge f (1,0)) (Edge f (0,1)) := by
    constructor
    · rintro _ _ ⟨i,rfl,rfl⟩
      exact le_sup_left.trans_eq (tile i).2
    · rintro _ _ ⟨i,rfl,rfl⟩
      have lo := (tile (i + (0,1))).1
      rw [floor,add_sub_cancel_right] at lo
      exact lo.ge.trans inf_le_left
    · rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,e⟩
      have : j = i+d := by
        simp [graph,Prod.ext_iff] at e
        ext <;> simp [d] <;> omega
      subst j
      rw [(tile i).1]
      refine ⟨(tile i).2, ⟨_,rfl,?_⟩, ⟨_,rfl,?_⟩⟩
      · congr 1
        ext <;> simp [d,floor, sub_eq_add_neg]
      · rw [floor,sub_add_cancel]
  have h := h.close
  have start {v i u} (g : ReflTransGen (Edge f v) u (graph f i)) : u.2 = f u.1 := by
    rcases g.cases_head with e|⟨_,⟨_,rfl,_⟩,_⟩
    · subst u; rfl
    · rfl
  have row (i : ℤ) {j k : ℤ} (le : j ≤ k) :
      ReflTransGen (Edge f (1,0)) (graph f (j,i)) (graph f (k,i)) := by
    induction k, le using Int.leInduction with
    | base => exact .refl
    | succ _ _ ih => exact ih.tail ⟨_,rfl, by simp⟩
  have col (i : ℤ) {j k : ℤ} (le : j ≤ k) :
      ReflTransGen (Edge f (0,1)) (graph f (i,j)) (graph f (i,k)) := by
    induction k, le using Int.leInduction with
    | base => exact .refl
    | succ _ _ ih => exact ih.tail ⟨_,rfl, by simp⟩
  wlog xy : x.1 ≤ y.1 generalizing x y
  · rw [inf_comm, sup_comm, inf_comm x, sup_comm x]
    apply this
    exact le_of_not_ge xy
  rcases le_total x.2 y.2 with v|v
  · have le : x ≤ y := ⟨xy,v⟩
    have g : graph f x ≤ graph f y :=
      (h.pos (row x.2 xy)).trans (h.neg (col y.1 v))
    rw [inf_of_le_left le,sup_of_le_right le]
    exact ⟨inf_of_le_left g.2,sup_of_le_right g.2⟩
  · obtain ⟨top,l,_⟩ := h.cross (row x.2 xy) (col y.1 v)
    have s : x ⊔ y = (y.1,x.2) :=
      Prod.ext (sup_of_le_right xy) (sup_of_le_left v)
    rw [s]
    exact ⟨start l,congrArg Prod.snd top⟩

end

lemma GridComparators.conjugate (h : GridComparators whole P r K W)
    (re : Recipe m x W) (c : ∀ j, (x j).obj.conj = (x (1-j)).obj) :
    ∀ i, (W.node i).conj = W.node i.swap := by
  have tot (i : Pt) : total i.swap = total i := add_comm _ _
  apply induction 1
  · intro i e
    unfold Square.node
    rw [re.line i e,re.line i.swap ((tot i).trans e),c,
      show 1 - i.1 = i.swap.1 by unfold total at e; rw [Prod.fst_swap]; omega]
  · intro i hi g l r
    have g' : Beyond 1 hi i.swap := by rwa [Beyond,tot]
    rw [h.mix re g trivial,h.mix re g' trivial,
      show left hi i.swap = (right hi i).swap by cases hi <;> ext <;> simp [left,right],
      show right hi i.swap = (left hi i).swap by cases hi <;> ext <;> simp [left,right]]
    rw [← l,← r]
    cases hi
    · simp only [PuiseuxBounds.mix,Bool.cond_false]
      rw [FullBand.conj_inf,inf_comm]
    · simp only [PuiseuxBounds.mix,Bool.cond_true]
      rw [FullBand.conj_sup,sup_comm]

lemma GridComparators.identify (h : GridComparators S P r K W)
    (re : Recurs m S.z x W) (f : Pt → ComplexBand B t Unit)
    (line : ∀ i, total i = S.z → S.s i → (x i.1).obj = f i)
    (combine : ∀ i hi, Beyond S.z hi i → S.s i →
      f i = PuiseuxBounds.mix hi (f (left hi i)) (f (right hi i))) :
    ∀ i, S.s i → W.node i = f i := by
  apply induction S.z
  · intro i e v
    rw [Square.node,re.line i e]
    exact line _ e v
  · intro i hi g l r v
    obtain ⟨a,b⟩ := S.fork g v
    rw [h.mix re g v,l a,r b]
    exact (combine _ _ g v).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid.PuiseuxBounds
