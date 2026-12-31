module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.FlagClip
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Family
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Box.BoxBasic

/-!
# The base cost flag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set
variable {I : Type}

namespace Vec

variable [Fintype I]

def linear (z : Vec I) (x : I → ℝ) : ℝ := ∑ i, z i * x i

/-- Cost sublevel. -/
def sub (z : Vec I) (t : ℝ) := {x | -t ≤ z.linear x}


variable (z : Vec I)

theorem mono : Monotone z.linear :=
  fun _ _ h => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (z.pos i).le

theorem meas : Measurable z.linear :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable

theorem upper (t) : UpperEvent (z.sub t) := .ge z.meas z.mono _

theorem range {w : Vec I} {x : I → ℝ} (hx : x ∈ Icc (-w.val) 0) :
    z.linear x ∈ Icc (-z.linear w.val) 0 :=
  ⟨by simpa [linear] using z.mono hx.1, by simpa [linear] using z.mono hx.2⟩

end Vec

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [Fintype I]

namespace Family

variable (F : Family D) (w : Vec I)

abbrev box : Box D w.val := F.raw.box _ w.pos

abbrev field : Ground where
  L := (F.box w).L
  positive := (F.box w).rk_top_pos w.pos

theorem vol_eq : (F.field w).vol = ∏ i, w i := (F.box w).rk_top w.pos

/-- Base flag. -/
def cost (z : Vec I) : Flag (F.field w) where
  score := (F.box w).cube.score z.linear z.meas z.mono
  bounded := by
    refine ⟨-z.linear w.val, 0, ?_⟩
    apply (((F.box w).cube.realizes_score _ _ _).inRange_iff _ _).mpr
    exact (F.box w).ae_mem.mono fun _ hx => z.range hx

theorem cut (z : Vec I) (t) : (F.cost w z).cut t = (F.box w).cube.cut (z.sub t) := rfl


theorem level (z : Vec I) (t) : (F.cost w z).cut t = (F.box w).level z t := rfl

theorem realizes (z : Vec I) : (F.box w).cube.Realizes (F.cost w z).score z.linear :=
  (F.box w).cube.realizes_score z.linear z.meas z.mono

theorem blend_cost {x y z : Vec I} (p : Fraction) (e : ∀ i, y i = (1-p.val)*x i+p.val*z i) :
    blend p (F.cost w x) (F.cost w z) = F.cost w y := by
  apply Flag.ext
  apply ((Flag.mix_on (F.realizes w x) (F.realizes w z) p).eq_iff (F.realizes w y)).mpr
  apply Eventually.of_forall
  intro u
  dsimp only [Vec.linear]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [e i]; ring

abbrev act (p : Label D I) : Clip (Flag (F.field w)) :=
  (F.field w).clip ((F.box w).test p)

abbrev acts (l : List (Label D I)) : Clip (Flag (F.field w)) :=
  (F.field w).clip ((F.box w).tests l)

theorem stationary (p : Label D I) : (F.act w p).Stationary := (F.field w).stationary _

theorem commute (p q : Label D I) : Commute (F.act w p) (F.act w q) := by
  unfold Commute SemiconjBy act
  rw [← Ground.clip_mul, ← Ground.clip_mul,(F.box w).commute p q]


theorem acts_prod (l : List (Label D I)) : F.acts w l = (l.map (F.act w)).prod := by
  unfold acts
  induction l with
  | nil => rw [Box.tests_nil,Ground.clip_one]; rfl
  | cons p l ih => rw [Box.tests_cons,Ground.clip_mul,ih]; rfl

/-- Finite-box pay at the ordinary price. -/
def pay (z : Vec I) (l : List (Label D I)) (c : ℝ) :=
  (F.acts w l).pay (F.cost w z) c

end Family

variable {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {L : Type}
  [CompleteLattice L] [Ranked L]
  (G : Grid Ω L) {s t : Set Ω}

theorem cut_le (hs : UpperEvent s) (ht : UpperEvent t)
    (h : ∀ᵐ x ∂G.law, x ∈ s → x ∈ t) : G.cut s ≤ G.cut t := by
  have e : G.cut s = G.cut (s ∩ t) := G.cut_congr hs (hs.inter ht) <| by
    filter_upwards [h] with x hx
    exact propext ⟨fun k => ⟨k,hx k⟩,fun k => k.1⟩
  exact e.trans_le (G.cut_mono (hs.inter ht) ht inter_subset_right)


theorem cut_union [CutOK L] {J} (R : Finset J) (f : J → Set Ω) (h : ∀ j, UpperEvent (f j)) :
    UpperEvent (⋃ j ∈ R, f j) ∧ G.cut (⋃ j ∈ R, f j) = R.sup (fun j => G.cut (f j)) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert j _ _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert, G.cut_union (h j) ih.1,ih.2]
    exact ⟨(h j).union ih.1,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
