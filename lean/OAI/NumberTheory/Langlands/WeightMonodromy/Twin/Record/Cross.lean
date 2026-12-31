module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Contact
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Lens
import OAI.NumberTheory.Langlands.SessionTurn
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! Crossing from edge layouts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
namespace Record

open Geometry.Langlands
open _root_.NumberField _root_.Filter Vertical Panel Session
open scoped Topology

variable [BookAPI]

section
variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
    {Ω : Type} [Finite Ω] [Nonempty Ω]
    (P : Panel Ω C D)

private lemma weak (X : C) {x y : BookPoint Ω} {a b}
    (hx : P.amp x ≤ a) (hy : P.amp y ≤ b) :
    -(len _ X * (a^2 + b^2)) ≤ pairing (P.book X x) (P.book X y) := by
  apply le_trans _ (abs_le.mp (abs_pairing_le ..)).1
  apply neg_le_neg
  have h (z : BookPoint Ω) (c) (h : P.amp z ≤ c) :
      dist (P.book X z) 0 ^ 2 ≤ len _ X * c ^ 2 := by
    rw [Book.dist_zero_sq, book_rate, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((P.amp_le_iff _ _).mp h).2 ((len _).nonneg _)
  rw [mul_add]
  apply le_trans _ (add_le_add (h _ _ hx) (h _ _ hy))
  nlinarith

private lemma split_lower {ι : Type} [Fintype ι] {X : C} (S : Split X ι)
    (bad : Set ι) {x y : ι → BookPoint Ω} {a b e}
    (hx : P.Calm x a) (hy : P.Calm y b)
    (hg : ∀ j ∉ bad, ∀ Q : C,
      -(len _ Q * e) ≤ pairing (P.book Q (x j)) (P.book Q (y j))) :
    -((∑ j, len _ (S.block j).obj) * |e| + (len _).sb (S.part bad) * (a^2 + b^2)) ≤
      ∑ j, pairing (P.book (S.block j).obj (x j)) (P.book (S.block j).obj (y j)) := by
  classical
  have hpart : (len _).sb (S.part bad) =
      ∑ j, if j ∈ bad then len _ (S.block j).obj else 0 := by
    have he : ((Finset.univ.filter (· ∈ bad) : Finset ι) : Set ι) = bad := by simp
    rw [← Finset.sum_filter]
    conv_lhs => rw [← he, Split.len_part_finset]
    rfl
  rw [hpart, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact le_trans (neg_le_neg (le_add_of_nonneg_left (mul_nonneg
      ((len _).nonneg _) (abs_nonneg _)))) (weak P _ (hx.2 j) (hy.2 j))
  · rename_i h
    rw [zero_mul, add_zero]
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (le_abs_self e)
      ((len _).nonneg _))) (hg j h _)

end

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)
variable [Session.API]

private lemma eval_nonneg {δ : ℕ → Type} [∀ i, Fintype (δ i)]
    {P : R.S.Layouts δ} (hP : R.S.Clean P)
    (bad : ∀ i, Set (δ i))
    (ht : Tendsto (fun i => (len _).sb ((P i).split.part (bad i))) U.f (𝓝 0))
    {u v} (hu : R.S.Calm u) (hv : R.S.Calm v) {e : ℕ → ℝ}
    (he : Tendsto e U.f (𝓝 0))
    (hg : ∀ᶠ i in U.f, ∀ j ∉ bad i, ∀ Q : R.S.C i,
      -(len _ Q * e i) ≤ pairing ((R.S.P i).book Q (u i j)) ((R.S.P i).book Q (v i j))) :
    0 ≤ pairing (R.S.eval P u) (R.S.eval P v) := by
  have h := R.S.spec.pair hP hu hv
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  have h' := ((hP.blocks.mul he.abs).add (ht.mul_const (a^2+b^2))).neg
  rw [abs_zero, mul_zero, zero_mul, add_zero, neg_zero] at h'
  apply le_of_tendsto_of_tendsto h' h
  filter_upwards [ha,hb,hg] with i hx hy hi
  exact split_lower _ (P i).split _ hx hy hi

private def bad (y : ℕ → ℝ) (t g : AbsGal F) (i) : Set (R.Slot i × R.Slot i) :=
  {p | ¬ (A.board R.T).Linked R.c (R.n i) R.sample (y i) (R.mark t i p.1) (R.mark g i p.2)}

omit [BookAPI] [Session.API] in
private lemma edge {v y} (hv : v ∈ R.T) (hy : R.Height y) (t g) :
    ∃ P : R.S.Layouts (fun i => R.Slot i × R.Slot i), R.S.Clean P ∧
      R.S.Refines P (R.low t) (fun _ => Prod.fst) ∧
      R.S.Refines P (R.high v y g) (fun _ => Prod.snd) ∧
      Tendsto (fun i => (len _).sb ((P i).split.part (R.bad y t g i))) U.f (𝓝 0) := by
  have foo (i) : Nonempty (Layout (R.S.X i) (R.Slot i × R.Slot i)) :=
    ⟨(R.low t i).map (fun j => (j,j))⟩
  choose! P h₁ h₂ h₃ h₄ using fun i hw => (R.scene i).edge hv (y := y i) hw t g
  refine ⟨P, Clean.of_rate R.tiny (hy.window.mono h₁),
    Refines.of_rate R.tiny (hy.window.mono h₂), Refines.of_rate R.tiny (hy.window.mono h₃), ?_⟩
  have h := R.tiny.add (hy.missing.const_mul R.c)
  rw [mul_zero, add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => (len _).nonneg _)
    (hy.window.mono fun i hi => h₄ i hi _)

class TileAPI : Prop where
  estimate : ∃ K, Tile.Twin.{0} K

variable [Session.Moves] [TileAPI]
variable {v : FinPlace F} {m : ℕ → ℝ}

theorem xy (hv : v ∈ R.T) (hm : R.Height m)
    (o p : Cut) (b d : Bool) (z : 𝓞 E) (t g : AbsGal F) :
    0 ≤ pairing (R.x o b t) (R.scalar z (R.y p d (R.high v m) g)) := by
  obtain ⟨K,hK⟩ := TileAPI.estimate
  obtain ⟨e,he,h⟩ := R.contact hK o p b d z hm t g
  obtain ⟨P,hP,hl,hr,hbad⟩ := R.edge hv hm t g
  have hu := R.calm_x o b t
  have hw := R.calm_y p d g
  have hw' := hw.comap (fun i _ => A.scalar (R.n i) z)
  rw [x, scalar, y, R.S.gate_eval (R.clean_high ..) hw,
    ← R.S.spec.refines hP (R.clean_low t) hl hu,
    ← R.S.spec.refines hP (R.clean_high ..) hr hw']
  refine eval_nonneg R hP _ hbad (hu.comp _) (hw'.comp _) he (h.mono fun i hi j hj => ?_)
  exact hi _ _ (not_not.mp hj)

theorem cross_scalar (hv : v ∈ R.T) (hm : R.Height m)
    (o : Cut) (ho : A.Full o.pre) (p : Cut) (hp : A.Full p.post)
    (g : AbsGal F) (b d : Bool) (z : 𝓞 E) :
    0 ≤ pairing (R.soft o ho b)
      (R.scalar z (R.loud p hp (R.high v m) g d)) := by
  have h := R.S.ops.gate (fun i => A.scalar (R.n i) z)
  rw [scalar, loud, frameSum_isometry h.isometry h.zero (R.S.gate_surj _)]
  apply frameSum_cross
  exact fun _ _ => R.xy hv hm o p b d z _ _

theorem cross (hv : v ∈ R.T) (hm : R.Height m)
    (o : Cut) (ho : A.Full o.pre) (p : Cut) (hp : A.Full p.post)
    (g : AbsGal F) (b d : Bool) :
    0 ≤ pairing (R.soft o ho b) (R.loud p hp (R.high v m) g d) := by
  have h := R.cross_scalar hv hm o ho p hp g b d 0
  have e : (fun i => A.scalar (R.n i) 0) = 1 := by
    funext i
    ext x : 1
    simp [ArrayPair.scalar, ArrayPair.slide]
  rwa [scalar, e, R.S.ops.gate_one] at h

variable [FrameAPI]


def peak (b : Bool) := coneAdd (R.base b) (R.reg b).full

def Live : Prop := ∃ (v : FinPlace F) (m : ℕ → ℝ), v ∈ R.T ∧ R.Height m

theorem recovery_loud (hv : v ∈ R.T) (hm : R.Height m)
    (p : Cut) (hp : A.Full p.post) (g : AbsGal F) (b : Bool) :
    FrameRecovery (R.base b) (R.loud p hp (R.high v m) g b)
      (R.reg b).full (R.reg b).neg (Nat.card A.I) (Nat.card A.I) :=
  ⟨(R.ends p b).opp, R.energy_full b,
    (R.soft_spec (front _) A.longest b).1, (R.loud_spec p hp (R.clean_high _ _) g b).1,
    R.cross hv hm (front _) A.longest p hp g b b⟩

theorem loud_eq (hv : v ∈ R.T) (hm : R.Height m)
    (p : Cut) (hp : A.Full p.post) (g) (b) :
    R.loud p hp (R.high v m) g b = R.peak b :=
  (R.recovery_loud hv hm p hp g b).add.symm

namespace Live
variable {R} (h : R.Live)
include h

theorem recovery (b) :
    FrameRecovery (R.base b) (R.peak b) (R.reg b).full (R.reg b).neg
      (Nat.card A.I) (Nat.card A.I) := by
  obtain ⟨v,m,hv,hm⟩ := h
  rw [← R.loud_eq hv hm (back false) A.longest 1]
  exact R.recovery_loud hv hm _ _ _ _

theorem soft_eq (o : Cut) (ho : A.Full o.pre) (b) : R.soft o ho b = R.base b := by
  obtain ⟨v,m,hv,hm⟩ := h
  exact (R.recovery_loud hv hm (back false) A.longest 1 b).low_unique
    (R.soft_spec o ho b).1 (R.cross hv hm _ _ _ _ _ _ _)

theorem opp_base (o : Cut) (ho : A.Full o.pre) (b) :
    ConeOpposite (R.base b) (R.L o b) := by
  have hr := h.recovery b
  rw [← h.soft_eq o ho] at hr ⊢
  exact hr.opposite (R.soft_spec o ho b).2 (R.energy_L o b).le

theorem opp_peak (p : Cut) (hp : A.Full p.post) (b) :
    ConeOpposite (R.peak b) (R.J p b) := by
  obtain ⟨v,m,hv,hm⟩ := h
  rw [← R.loud_eq hv hm p hp 1]
  exact (R.recovery_loud hv hm p hp 1 b).symm.opposite
    (R.loud_spec p hp (R.clean_high _ _) _ _).2 (R.energy_J p b).le

theorem cross (b d) : 0 ≤ pairing (R.base b) (R.peak d) := by
  obtain ⟨v,m,hv,hm⟩ := h
  rw [← R.loud_eq hv hm (back false) A.longest 1]
  exact R.cross hv hm _ _ _ _ _ _ _

theorem cross_scalar (b d z) : 0 ≤ pairing (R.base b) (R.scalar z (R.peak d)) := by
  obtain ⟨v,m,hv,hm⟩ := h
  rw [← R.loud_eq hv hm (back false) A.longest 1]
  exact R.cross_scalar hv hm _ _ _ _ _ _ _ _

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Live
