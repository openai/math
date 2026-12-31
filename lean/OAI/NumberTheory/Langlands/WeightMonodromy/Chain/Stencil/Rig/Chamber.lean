module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Endpoints

import OAI.NumberTheory.Langlands.Tensor.BlendOps

/-!
# KS chamber interpolation

Two connectors, with the static and sheared profiles at opposite
ends, one in each order. Between them use joint affine presentations
of both readings Y and Y+Z. **At the midpoint** the readings
fall into a single chamber — here in fact equal-level. Now we
can split off a single slit pad with this level, plus a copy of
the same slit test on Z. We deduce connector charges from a lower
bound on test cost.

Variant of the manuscript's KS3, simplified to a single chamber
step because connector charges already use joint readings (rather
than making a switch between two branches).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)

open Triple

def meanFee (x y : EReal) :=
  (↑(1/2 : ℝ) : EReal) * x + (↑(1/2 : ℝ) : EReal) * y

lemma meanFee_mono {x y u v} (h : x ≤ u) (k : y ≤ v) :
    meanFee x y ≤ meanFee u v := by
  have e : (0 : EReal) ≤ ↑(1/2 : ℝ) := EReal.coe_nonneg.mpr (by norm_num)
  exact add_le_add (mul_le_mul_of_nonneg_left h e) (mul_le_mul_of_nonneg_left k e)

lemma meanFee_add (x y : EReal) (c : ℝ) :
    meanFee (x+c) (y+c) = meanFee x y + c := by
  have e : (0 : EReal) ≤ ↑(1/2 : ℝ) := EReal.coe_nonneg.mpr (by norm_num)
  simp only [meanFee,EReal.left_distrib_of_nonneg_of_ne_top e (EReal.coe_ne_top _)]
  rw [add_add_add_comm, ← EReal.coe_mul, ← EReal.coe_add,
    show (1/2)*c + (1/2)*c = c by ring]


variable {K F : Type} [Field K] [Fintype F] {p : Price Space K} {τ : Tariff K}
  (b : ℝ) (v : F → K)

def padTest (m : Lens Space) :=
  g.plate g.base (id : F → F) * m.sheet b v

def center := g.padTest b v (g.twin g.base g.sky)

lemma static (hp : p.SheetLaw τ) :
    g.charge b v p last last = bill p totalBack (g.ports b v 0 Prod.fst Prod.snd)
      + bill p totalBack (g.center b v) := by
  rw [← total_pair hp]
  apply congrArg (bill p totalBack)
  simp only [ports,center,padTest,pull_mul,pull_plate,pull_stop,pull_lens]
  rw [← g.twin_burst]
  rfl

variable [ChordAPI] {b v}

lemma pad_restore (H : ReadLaw p τ b (totalBack (L := F)))
    (hv : ∀ t, τ.charge (v t) ≤ 0) {m : Lens Space}
    (hm : m.Upgrade g.common g.slit) :
    bill p totalBack (g.center b v) ≤ bill p totalBack (g.padTest b v m) + g.restore b := by
  have start := g.plate_read H hv g.base id
  rw [g.joint_base] at start
  exact g.topup H start hm


/-- The chamber split. -/
lemma chamber (hp : p.SheetLaw τ) (H : ReadLaw p τ b (totalBack (L := Triple F)))
    (hv : ∀ t, τ.charge (v t) ≤ 0)
    {m n : Lens Space} (hm : m.Upgrade g.common g.slit)
    (hn : n.Upgrade g.common g.slit) :
    g.quotePad b v p m n =
      bill p totalBack (g.trial b v n) + bill p totalBack (g.padTest b v m) := by
  have z : Reads p b totalBack (g.frame b v) (Z J v) g.common :=
    (H.mono (g.read_product H hv left right) g.pl_common g.common_le).right _
  have y : Reads p b totalBack (g.frame b v) (Y v) g.common := by
    rw [← g.joint_base]
    exact (g.plate_read H hv g.base last).left _
  obtain ⟨a,c⟩ := H.upgrade_add hn (z.right _) (H.upgrade_read hm y)
  rw [quotePad,le_antisymm c.le a.le, ← total_pair hp]
  apply congrArg (bill p totalBack)
  rw [pull_trial,padTest,pull_mul,pull_plate,pull_lens]
  unfold frame Y Z
  ac_rfl


/-- Interpolate into this chamber. -/
lemma diagonal [SheetAPI] (hp : p.MetricLaw τ) (hsd : τ.side = 0)
    (H : ReadLaw p τ b (totalBack (L := Triple F)))
    {k} (ha : g.Accurate v k τ b) :
    ∃ m n : Lens Space, m.Upgrade g.common g.slit ∧ n.Upgrade g.common g.slit ∧
      g.quotePad b v p m n ≤
        meanFee (g.charge b v p last k) (g.charge b v p k last) + g.totalFreight b := by
  have nf : g.common =ᶠ[𝓝 0] g.untilted := by
    filter_upwards [g.roof_near] with z hz
    exact le_antisymm (g.common_untilted z) ((g.untilted_le z).trans_eq hz.symm)
  have nt : g.common =ᶠ[𝓝 0] g.tilted := by
    filter_upwards [g.roof_near] with z hz
    exact le_antisymm (g.common_tilted z) ((g.tilted_le z).trans_eq hz.symm)
  obtain ⟨m₀,m₁,hm₀,hm₁,hm⟩ := ChordAPI.chord g.pl_untilted g.pl_tilted
    g.common_untilted g.common_tilted nf nt
  obtain ⟨n₀,n₁,hn₀,hn₁,hn⟩ := ChordAPI.chord g.pl_tilted g.pl_untilted
    g.common_tilted g.common_untilted nt nf
  have e : (0 : ℝ) ≤ 1/2 := by norm_num
  have one : (1/2 : ℝ)+1/2 = 1 := by norm_num
  obtain ⟨m,mm,bm⟩ := hm e e one
  obtain ⟨n,nn,bn⟩ := hn e e one
  rw [show (fun z => (1/2) * g.common z + (1/2) * g.common z) = g.common by
    funext; ring] at mm nn
  rw [show (fun z => (1/2) * g.tilted z + (1/2) * g.untilted z) = g.slit from
    funext fun _ => add_comm ..] at nn
  refine ⟨m,n,mm,nn,?_⟩
  rw [← g.level_zero] at hm₀ hn₁
  have forward := g.endpoint H ha (.inl ⟨rfl,rfl⟩) hm₀ hn₀
  have backward := g.endpoint H ha (.inr ⟨rfl,rfl⟩) hm₁ hn₁
  rw [charge,charge, mul_comm (burst _ _ 0 b v k), ← meanFee_add]
  apply le_trans _ (meanFee_mono forward backward)
  simp only [quotePad,total_bill]
  exact hp.toLaw.sheet.blend hsd (Price.flatGap_dist hp.gap_eq) e e one
    ((((Sheet.Blend.refl one _).mul (bm b _)).mul (bn b _)).map _)


/-- Transfer from slit test to mean connector charge. -/
theorem from_test [SheetAPI] [ReadAPI]
    (hp : p.MetricLaw τ) (hsd : τ.side = 0) (hb : 0 < b)
    {k} (ha : g.Accurate v k τ b) {gain : ℝ}
    (test : ∀ n : Lens Space, n.Upgrade g.common g.slit →
      bill p totalBack (g.ports b v 0 Prod.fst Prod.snd) + g.totalFreight b +
        g.restore b + gain ≤ bill p totalBack (g.trial b v n)) :
    g.charge b v p last last + gain ≤
      meanFee (g.charge b v p last k) (g.charge b v p k last) := by
  have H := ReadAPI.law hp hsd hb (totalBack (L := Triple F))
  obtain ⟨m,n,hm,hn,q⟩ := g.diagonal hp hsd H ha
  rw [g.chamber hp.toLaw.sheet H ha.integral hm hn] at q
  rw [g.static b v hp.toLaw.sheet]
  apply (EReal.addLECancellable_coe (g.totalFreight b)).add_le_add_iff_right.mp
  apply le_trans _ ((add_le_add (test n hn) le_rfl).trans q)
  apply le_trans (add_le_add (add_le_add (add_le_add le_rfl
    (g.pad_restore (ReadAPI.law hp hsd hb _) ha.integral hm)) le_rfl) le_rfl)
  exact le_of_eq (by ac_rfl)

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
