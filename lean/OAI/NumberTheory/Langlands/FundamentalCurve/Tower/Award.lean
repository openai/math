module

public import OAI.NumberTheory.Langlands.KeepsOpt

/-!
# Interval optimization in regular realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac


variable {L : Type*} [Lattice L] [Ranked L]

/-- Tilted objective on a wire. -/
def award (d : L → EReal) (w : ℝ) (τ : CutTilt L) (x : L) : EReal :=
  d x + (w * rk x : ℝ) + (-τ.charge x : ℝ)

theorem award_flag (d : L → EReal) (w : ℝ) (τ : CutTilt L) (x : L) :
    award d (w + τ.weightSum) τ x = d x + (w * rk x + τ.bonus x : ℝ) := by
  rw [award, add_assoc, ← EReal.coe_add, CutTilt.charge_eq]
  congr 2
  ring

/-- Award relative to a lower endpoint. -/
def relativeAward (d : L → EReal) (a : L) (w : ℝ) (τ : CutTilt L) (x : L) : EReal :=
  award d w τ x - award d w τ a

/-- Least and greatest optimizers on the interval. -/
def Extremes (d : L → EReal) (a b : L) (w : ℝ) (τ : CutTilt L) (lo hi : L) : Prop :=
  let s := { x ∈ Set.Icc a b | ∀ y ∈ Set.Icc a b, award d w τ y ≤ award d w τ x }
  IsLeast s lo ∧ IsGreatest s hi

theorem Extremes.unique {d : L → EReal} {a b} {w τ lo hi lo' hi'}
    (h : Extremes d a b w τ lo hi) (h' : Extremes d a b w τ lo' hi') :
    lo = lo' ∧ hi = hi' :=
  ⟨h.1.unique h'.1,h.2.unique h'.2⟩

theorem relativeAward_le {d : L → EReal} {a : L} (ha : d a ≠ ⊥) (ha' : d a ≠ ⊤)
    (w : ℝ) (τ : CutTilt L) (x y : L) :
    relativeAward d a w τ x ≤ relativeAward d a w τ y ↔
      award d w τ x ≤ award d w τ y := by
  have e : award d w τ a = (((d a).toReal + w * rk a + -τ.charge a : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_add, EReal.coe_toReal ha' ha]
    rfl
  unfold relativeAward
  rw [e,sub_eq_add_neg,sub_eq_add_neg,← EReal.coe_neg]
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right

open WireSys ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} (M : S.ArithModel) {X : C}
    (a b : S.pred X) (w : ℝ) (τ : CutTilt (S.pred X))

theorem award_map (p : S.pred X) :
    award (M.bundle X).d w (τ.refMap M.cut) (M.cut p) =
      award M.d w τ p := by
  have hc : (τ.refMap M.cut).charge (M.cut p) = τ.charge p := by
    induction τ with
    | nil => rfl
    | cons i τ ih =>
      rw [CutTilt.refMap_cons,CutTilt.charge_cons,CutTilt.charge_cons,ih]
      rw [show gap (M.cut p) (M.cut i.2) = _ from M.emb.gap_app p i.2]
  rw [award,award,hc, show rk (M.cut p) = _ from M.emb.rk_app p]
  rfl

theorem reflects_extremes (lo hi : S.pred X)
    (h : Extremes (M.bundle X).d (M.cut a) (M.cut b) w (τ.refMap M.cut)
      (M.cut lo) (M.cut hi)) :
    Extremes M.d a b w τ lo hi := by
  let f := award M.d w τ
  let g := award (M.bundle X).d w (τ.refMap M.cut)
  let s := { x ∈ Set.Icc a b | ∀ y ∈ Set.Icc a b, f y ≤ f x }
  let t := { x ∈ Set.Icc (M.cut a) (M.cut b) | ∀ y ∈ Set.Icc (M.cut a) (M.cut b), g y ≤ g x }
  have ord {x y : S.pred X} : M.cut x ≤ M.cut y ↔ x ≤ y := M.emb.app_le_app
  have bounds x : M.cut x ∈ Set.Icc (M.cut a) (M.cut b) ↔ x ∈ Set.Icc a b :=
    and_congr ord ord
  have eq x : g (M.cut x) = f x := award_map ..
  have rev {x} (hx : M.cut x ∈ t) : x ∈ s :=
    ⟨(bounds _).mp hx.1, fun y hy =>
      (eq y).symm.trans_le ((hx.2 _ ((bounds y).mpr hy)).trans_eq (eq x))⟩
  have fwd {x} (hx : x ∈ s) : M.cut x ∈ t := by
    refine ⟨(bounds _).mpr hx.1, fun y hy => (h.1.1.2 _ hy).trans ?_⟩
    change g _ ≤ g _
    rw [eq,eq]
    exact hx.2 _ (rev h.1.1).1
  exact ⟨⟨rev h.1.1,fun _ hx => ord.mp (h.1.2 (fwd hx))⟩,
    ⟨rev h.2.1,fun _ hx => ord.mp (h.2.2 (fwd hx))⟩⟩

theorem exists_extremes_map (h : M.Regular) (hab : a ≤ b) (ha : M.d a ≠ ⊥) :
    ∃ lo hi, Extremes (M.bundle X).d (M.cut a) (M.cut b) w
      (τ.refMap M.cut) (M.cut lo) (M.cut hi) := by
  have := h.coherent
  let u := τ.refMap M.cut
  let D := (M.bundle X).degree + u.charges
  have hu : u.Uses (Set.range M.cut) := by
    intro i hi; obtain ⟨j,-,rfl⟩ := List.mem_map.mp hi; exact ⟨_,rfl⟩
  have hab' : M.cut a ≤ M.cut b := M.emb.app_le_app.mpr hab
  obtain ⟨⟨hi,hhi⟩,⟨lo,hlo⟩⟩ :=
    (h.keepsOpt X).charged_mem ⟨a,rfl⟩ ⟨b,rfl⟩ hab' ha u hu w
  refine ⟨lo,hi,?_⟩
  have eq : award (M.bundle X).d w u = D.reward w := by
    funext
    exact (Degree.add_charges_reward (M.bundle X).degree u w _).symm
  unfold Extremes
  rw [hlo,hhi,eq]
  exact ⟨⟨D.mem_opts.mp (D.botOpt_mem hab' w),fun _ hp => D.botOpt_le (D.mem_opts.mpr hp)⟩,
    ⟨D.mem_opts.mp (D.topOpt_mem hab' w),fun _ hp => D.le_topOpt (D.mem_opts.mpr hp)⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
