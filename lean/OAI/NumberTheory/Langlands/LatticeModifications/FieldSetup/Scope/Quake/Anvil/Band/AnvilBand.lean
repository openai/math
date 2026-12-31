module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Axis
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.SenDensity

/-!
# Choosing a narrow band

Set parameters for the proofs of variation and windows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}


structure Band (q : l.Quake) (r : S.Reading) where
  c : ℝ
  h : ℝ
  v : ℝ
  toll : q.Toll c
  pos : 0 < h
  flat : 0 < v
  tag (j) : (q.tag j).α - (p : ℕ) ∈ Tags.integralDepth p (Grain p) h
  lo : S.clock.Osc → ℝ
  b : S.clock.Osc → unitBall (Grain p)
  norm (i) : ‖b i‖ = Real.exp (-lo i)
  above (i) : v + c ≤ lo i
  clear : q.shape.Clear r p (p*c+h) lo

namespace Band
variable (B : Band q r)

def hi i := B.lo i + B.h

lemma low (i) : 0 < B.lo i :=
  (add_pos_of_pos_of_nonneg B.flat B.toll.1).trans_le (B.above i)

lemma pc : B.c ≤ p * B.c :=
  le_mul_of_one_le_left B.toll.1 pgt.le

end Band


namespace Band

variable (B : Band q r)

abbrev lag (i) := B.lo i - B.c

lemma lag_ge (i) : B.v ≤ B.lag i :=
  le_sub_iff_add_le.mpr (B.above i)

lemma earlier {i j : S.Leg} (h : q.shape.prevails r i j) (k l) :
    B.hi ⟨.inl j,l⟩ ≤ B.lag ⟨.inl i,k⟩ := by
  unfold hi lag; linarith [B.pc, B.clear.leg h k l]

lemma cut (i j : S.Leg) (k l) :
    B.hi ⟨.inl j,l⟩ ≤ p * B.lag ⟨.inl i,k⟩ := by
  unfold hi lag; linarith [B.clear.cut i j k l]

/-- Obtain one pivot usable on every panel coordinate. -/
lemma pivot {X : q.Loupe r} {y : q.Pair} (hy : y ∈ X.shell B.lo) (j) :
    ∃ d a f, Scribe X y j d a f ∧ ∀ k, B.hi ⟨j,k⟩ ≤ d := by
  cases isEmpty_or_nonempty (Key (S := S) j) with
  | inl hem =>
    have hi := (shell_accuracy hy (j := j) (d := 1) (fun k => isEmptyElim k)).1
    obtain ⟨a,f,h⟩ := exists_scribe hy (fun _ => B.low _) one_pos hi
    exact ⟨_,a,f,h,fun k => isEmptyElim k⟩
  | inr hne =>
    obtain ⟨k,hk⟩ := Finite.exists_max (fun k => B.hi ⟨j,k⟩)
    have hi := predecessor B.toll B.pos.le B.clear hy ⟨j,k⟩

    obtain ⟨a,f,h⟩ := exists_scribe hy (fun _ => B.low _) (add_pos (B.low _) B.pos) hi
    exact ⟨_,a,f,h,hk⟩

def Valid (m : ℝ) := Set.Icc B.lo B.hi ⊆ (q.pit r m).D

open Filter Topology

lemma find {c m u : ℝ} (hc : q.Toll c) (hu : 0 ≤ u) (hm : (p : ℝ) * c + u ≤ m)
    {z} (hz : q.shape.Clear r p m z) :
    ∃ B : Band q r, B.Valid m ∧ u < B.v ∧ ∀ i, B.lo i < z i ∧ z i < B.hi i := by
  have pc := le_mul_of_one_le_left hc.1 (@pgt p).le
  obtain ⟨e,he,hze⟩ := hz.exists_gt
  let f (h : ℝ) := m + 2*h + p*h
  have ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ f h < e ∧
      ∀ j, (q.tag j).α - (p : ℕ) ∈ Tags.integralDepth p (Grain p) h := by
    apply Eventually.and self_mem_nhdsWithin
    apply eventually_nhdsWithin_of_eventually_nhds
    have hf : ContinuousAt f 0 := by unfold f; fun_prop
    refine (hf.eventually (gt_mem_nhds (show f 0 < e by simpa [f]))).and ?_
    apply eventually_all.mpr
    intro j
    obtain ⟨s,hs,ht⟩ := (q.tag j).deep
    filter_upwards [ge_mem_nhds hs] with h hh using Tags.intDepth_anti hh ht
  obtain ⟨h,hh,eh,tag⟩ := ev.exists
  unfold f at eh
  have hp := @pgt p
  have ph := le_mul_of_one_le_left hh.le hp.le

  have prep (i) : ∃ l : ℝ, ∃ b : unitBall (Grain p),
      ‖b‖ = Real.exp (-l) ∧ l < z i ∧ z i - h < l := by
    let := denselyNormedFieldOfIsAlgClosed (Grain p)
    obtain ⟨x,hx,hy⟩ := NormedField.exists_lt_norm_lt (Grain p) (Real.exp_pos (-(z i))).le
      (Real.exp_lt_exp.mpr (show -(z i) < -(z i - h) by linarith))
    have xn := (Real.exp_pos _).trans hx
    refine ⟨-Real.log ‖x‖, ⟨x,show ‖x‖ ≤ 1 from hy.le.trans ?_⟩,
      by rw [neg_neg, Real.exp_log xn]; rfl, ?_, ?_⟩
    · exact Real.exp_le_one_iff.mpr (by linarith [hze.pos i,hc.1])
    · exact neg_lt.mp ((Real.lt_log_iff_exp_lt xn).mpr hx)
    · exact lt_neg.mpr ((Real.log_lt_iff_lt_exp xn).mpr hy)
  choose l b norm lt gt using prep
  have valid (w) (ha : ∀ i, l i ≤ w i) (hb : ∀ i, w i ≤ l i + h) :
      q.shape.Clear r p (m+h) w := by
    have bot (i) := (gt i).trans_le (ha i)
    have top (i) := (hb i).trans_lt (by exact add_lt_add_left (lt i) h)
    constructor
    · intro i; linarith [bot i,hze.pos i]
    · intro i j hij k l; linarith [bot ⟨.inl i,k⟩,top ⟨.inl j,l⟩,hze.leg hij k l]
    · intro i j k l
      linarith [mul_lt_mul_of_pos_left (bot ⟨.inl i,k⟩) (one_pos.trans hp),top ⟨.inl j,l⟩,
        hze.cut i j k l]

  have lgood := valid l (fun _ => le_rfl) (fun _ => le_add_of_nonneg_right hh.le)
  let C : Band q r :=
    ⟨c,h,u+h,hc,hh,add_pos_of_nonneg_of_pos hu hh,tag,l,b,norm,
      fun i => by linarith [lgood.pos i], lgood.mono_margin (by linarith)⟩
  refine ⟨C, ?_, lt_add_of_pos_right _ hh,
    fun i => ⟨lt i,sub_lt_iff_lt_add.mp (gt i)⟩⟩
  exact fun w hw => (valid w hw.1 hw.2).mono_margin (le_add_of_nonneg_right hh.le)
end Band
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
