module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Pulse
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Slots
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Cell
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Active.Reentry

/-!
# Cosets and mixed increments from unmatched windows

Generalize `Jet.Active.Reentry` to a subgroup with possibly nontrivial kernel.
Same argument for splitting and crossing. For mixed increments the same
unmatched criterion gives support on matches; the mixed increment
literally measures a common part of two grades.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {e : P.Eval p} {D : Set (TimeGroup G)}

structure Ready (l : t.Label G) (e : P.Eval p) (D : Set (TimeGroup G)) : Prop
    extends Active l p where
  shift {z z'} : Match l p e z z' → z⁻¹ * z' ∈ D
  time : ∀ z ∈ D, ∃ j : ℤ, z.1.toAdd = j * logPrime p

variable {A B C : Box L} {j : ℤ} {w d x y : ℝ} {U V : Set G}

namespace Ready
variable (h : Ready l e D)
include h

-- Time calculation as in Cadence.label
theorem stamp (band : B.band = A.band.shift (j * logPrime p))
    {z z' : TimeGroup G} (lo : z.1.toAdd ∈ Cadence.Closed A) (hi : z'.1.toAdd ∈ Cadence.Closed B)
    (hit : Match l p e z z') :
    ∃ g ∈ slice D p j, z * (Multiplicative.ofAdd (j * logPrime p), g) = z' := by
  have mem := h.shift hit
  obtain ⟨k,time⟩ := h.time _ mem
  have dist : |(k:ℝ)-j| < 1 := by
    rw [Cadence.Closed, band, FBand.shift_lo, FBand.shift_hi] at hi
    change -z.1.toAdd + z'.1.toAdd = _ at time
    have ppos := logPrime_pos p
    rw [← mul_lt_mul_iff_of_pos_right ppos, one_mul]
    conv_lhs => rw [← abs_of_pos ppos]
    rw [← abs_mul,abs_lt]
    constructor <;> linarith [A.band.short,h.tape.lt_logPrime p,lo.1,lo.2,hi.1,hi.2]
  have : |k-j| < 1 := by exact_mod_cast dist
  rw [abs_lt] at this
  have kj : k = j := by omega
  subst k
  have eq : (Multiplicative.ofAdd (j * logPrime p), (z⁻¹*z').2) = z⁻¹*z' :=
    Prod.ext (congrArg Multiplicative.ofAdd time.symm) rfl
  refine ⟨(z⁻¹*z').2,?_,by rw [eq,mul_inv_cancel_left]⟩
  change (_,_) ∈ D
  rwa [eq]

theorem blind (band : B.band = A.band.shift (j * logPrime p))
    (u : IsClosed U) (v : IsClosed V)
    (disj : ∀ k ∈ slice D p j, ∀ g ∈ U, g * k ∉ V) :
    ∀ z ∈ tsupport (A.bar u.measurableSet), ∀ z' ∈ tsupport (B.bar v.measurableSet),
      ¬Match l p e z z' := by
  intro z hz z' hz' hit
  obtain ⟨lo,hu⟩ := Cadence.trace A _ hz
  obtain ⟨hi,hv⟩ := Cadence.trace B _ hz'
  rw [u.closure_eq] at hu
  rw [v.closure_eq] at hv
  obtain ⟨k,hk,rfl⟩ := h.stamp band lo hi hit
  exact disj k hk _ hu hv

variable [Ambient R] [T2Space G] [SecondCountableTopology G] [EvalRank] [SpCylAPI]
local notation:max "cell" A:arg => l.spCell p A w x y
local notation:max "loc" A:arg =>
  Place.isLocal_reduce (P.place p) x y (Bundle.obj (t.S A w))

theorem split (u : MeasurableSet U) (inv : Invariant D U) : Split l e A w x y U := by
  let a := h.toActive
  change e.subrank (loc A) (cell A U ⊓ cell A Uᶜ) = 0
  rw [← e.subrank_bot (loc A), ← sub_eq_zero, ← Subrank.gap_of_ge _ bot_le]
  refine le_antisymm (le_of_forall_pos_le_add ?_) ((e.subrank (loc A)).gap_nonneg ..)
  intro ε pos

  obtain ⟨I,i,iU,ci,_⟩ := a.close e A w x y u (half_pos pos)
  obtain ⟨J,j,jU,cj,_⟩ := a.close e A w x y u.compl (half_pos pos)
  have q := a.unmatched e (Active.identity (A := A) (x := x) (y := y) (w := w))
    (Box.bar_le_profile i.measurableSet.compl) le_rfl
    (Box.bar_le_profile j.measurableSet.compl) le_rfl (by
      rw [Cadence.sub_bar A i.measurableSet,Cadence.sub_bar A j.measurableSet]
      apply h.blind (j := 0) (by simp [FBand.shift_zero]) i j
      intro k hk g gi gk
      exact jU gk ((inv k (by simpa [slice] using hk) g).mp (iU gi)))
  rw [Subrank.common,a.bot,a.flash,a.flash,compl_compl,compl_compl,
    Mor.aid_pull,Mor.aid_pull,bot_sup_eq] at q
  let r := e.subrank (loc A)
  apply (r.gap_triangle _ (cell A I ⊓ cell A J) _).trans
  rw [q, add_zero, zero_add]
  refine (le_add_of_nonneg_left (r.gap_nonneg ..)).trans ((r.gap_sup_inf ..).trans ?_)
  exact (add_le_add ci cj).trans_eq (add_halves _)

local notation "arrow" => t.cross p A B w x y

theorem enter (n : Cross p j A B x y) (u : MeasurableSet U) (v : MeasurableSet V)
    (into : ∀ k ∈ slice D p j, ∀ g ∈ U, g * k ∈ V) :
    e.gap ((arrow).push (cell A U)) (cell B V) = 0 := by
  let a := h.toActive
  refine le_antisymm (le_of_forall_pos_le_add ?_) (e.gap_nonneg (loc B) ..)
  intro ε pos
  obtain ⟨I,i,iU,ci,_⟩ := a.close e A w x y u (half_pos pos)
  obtain ⟨J,j,jV,_,cj⟩ := a.close e B w x y v.compl (half_pos pos)
  rw [compl_compl] at cj
  have q := a.unmatched e (a.cross (w := w) n)
    (Box.bar_le_profile i.measurableSet.compl) le_rfl
    (c := 0) bot_le (Box.bar_le_profile j.measurableSet) (by
      rw [Cadence.sub_bar A i.measurableSet,tsub_zero]
      exact h.blind n.band i j (fun _ hk _ gi gk => jV gk (into _ hk _ (iU gi))))
  rw [Subrank.common,a.bot,a.top,a.flash,a.flash,compl_compl,
    Mor.pull_top,inf_top_eq,bot_sup_eq,e.subrank_gap,
    ← e.gap_gc (loc A) (loc B)] at q
  refine (e.gap_triangle (loc B) _ ((arrow).push (cell A I)) _).trans ?_
  rw [zero_add,← add_halves ε]
  apply add_le_add ((e.gap_push (loc A) (loc B) ..).trans ci)
  apply (e.gap_triangle (loc B) _ (cell B Jᶜ) _).trans
  rwa [q,zero_add]

theorem cosets : Cosets l e D := by
  have c := counts h.tape h.label h.mem e
  refine ⟨c, ?_, ?_⟩
  · intro _ _ _ _ _ _ u inv; exact h.split u inv
  intro _ _ _ _ _ _ _ _ n u v inv _ map
  exact c.onto (h.toActive.cross n).epic u v (h.split u inv)
    (h.enter n u v (fun k hk g => (map k hk g).mp))
    (h.enter n u.compl v.compl (fun k hk g => mt (map k hk g).mpr))

omit h [EvalRank] [SpCylAPI] in
private theorem mixed_eq {α} [Lattice α] [OrderTop α] [IsModularLattice α]
    (r : Subrank α) {a b c d} (ab : a ≤ b) (cd : c ≤ d) :
    (r.gap ⊤ (a⊔c) - r.gap ⊤ (b⊔c)) - (r.gap ⊤ (a⊔d) - r.gap ⊤ (b⊔d)) =
      r.common a b c d := by
  simp only [r.common_eq ab cd, Subrank.gap, top_inf_eq]
  linarith only [r.mod a c, r.mod b c, r.mod a d, r.mod b d]

omit [SecondCountableTopology G] in
theorem increments (r : Range p j A B C w d) : Mixed l e D j A B w d := by
  constructor
  intro f f' g g' left hf right hg
  have a := h.toActive
  let k := e.subrank ((P.place p).isLocal_reduce (-d) 0 (t.S C w).obj)
  let u := l.spSlotK p C w (-d) 0
  let cross := t.cross p C B w (-d) 0
  let v G := cross.pull (l.spSlotK p B w (-d) 0 G)
  have eq {F G} (hF : F ≤ A.profile) (hG : G ≤ B.profile) :
      contact l e w d F G = k.gap ⊤ (u F ⊔ v G) :=
    contact_panel h.tape h.label h.mem e r hF hG (show 0 - -d = d by simp)
  rw [mixed, eq hf hg, eq (left.trans hf) hg, eq hf (right.trans hg),
    eq (left.trans hf) (right.trans hg), mixed_eq k (a.anti left) (cross.pull_mono (a.anti right))]
  refine ⟨k.gap_nonneg .., fun pos => ?_⟩
  by_contra bad
  apply pos.ne'
  apply a.unmatched e (a.cross r.cross) left (hf.trans (Box.profile_mono r.sub)) right hg
  intro z hz z' hz' hit
  obtain ⟨g,hgD,rfl⟩ := h.stamp r.move
    (time_closed (tsub_le_self.trans hf) hz) (time_closed (tsub_le_self.trans hg) hz') hit
  exact bad ⟨g,hgD,z,hz,hz'⟩

end Ready

public theorem reentry [Ambient R] [T2Space G] [SecondCountableTopology G]
    [EvalRank] [SpCylAPI] {m : PrimeMotion P G}
    (phase : l.Phase m) (hp : p ∈ t.uses) (motion : CoreMotionLaws l m.sample)
    (action : m.sample.Action) (e : P.Eval p) :
    Cosets l e (tangent m p e) ∧
    ∀ {j A B C w d}, Range p j A B C w d → Mixed l e (tangent m p e) j A B w d := by
  have r : Ready l e (tangent m p e) := by
    refine ⟨⟨phase.tape,phase.label,hp⟩, ?_, fun _ => motion.time hp⟩
    -- as Rotor.of_match
    intro z z' hit C Y hy
    have q := hit _ _ (motion.tested _ _ (hy.act_core z⁻¹))
    rwa [← action.act_mul hy, ← action.act_mul hy, inv_mul_cancel, hy.act_one] at q
  exact ⟨r.cosets, fun h => r.increments h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
