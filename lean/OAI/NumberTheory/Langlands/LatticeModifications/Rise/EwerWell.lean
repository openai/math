module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ewer
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DayRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise

/-!
# Basin well for a point footprint

Jacobian and lease rent, using radio-stabilizer print from Drift.
The variable `r` is a rational lower floor below all speeds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace Rise

variable (g : Rise l Unit)

def tideline (x : l.RootDay (g.y ())) : (g.shape g.base).Coast :=
  fun _ => l.field.station x

def brim (r : ℚ) (v : S.clock.Panel → ℝ) : (g.shape g.base).Depths :=
  fun _ => (g.arr g.base ()).brim p r v

def cup (x : l.RootDay (g.y ())) (b : Blot S) (r : ℚ) (d : ℝ) :
    Basin (l.setting Unit) (g.shape g.base) where
  y := g.tideline x
  w := g.brim r b.w
  cap := d
  U := Drift.print (g.tideline x) (b.foot l)

variable {b : Blot S} {x : l.RootDay (g.y ())} {r : ℚ} {d : ℝ}

lemma tideline_reads (h : b.Reads x) :
    Drift.Reads (g.tideline x) (b.foot l) := by
  let := l.action
  change (b.foot l).Reads (l.dayK x) at h
  rw [l.dayK_eq] at h
  exact h

lemma cup_valid [HaveLocale] (x) (hr : 0 < r)
    (hn : S.clock.Native p ((g.y ()).order false) b.w) (hq : AllQuot b.w)
    (hd : 0 < d) (hc : ∃ q : ℚ, d = q * Real.log p) :
    (g.cup x b r d).Valid where
  native _ := (g.arr g.base ()).brim_native p.property.pos hr hn
  rat _ := (g.arr g.base ()).brim_quot p r hq
  cap_pos := hd
  cap_rat := hc
  large := Drift.print_large ..
  fixed := Drift.print_fixed _ _

lemma cup_jacobian (x d) (hr : ∀ i, r ≤ b.w i) :
    (g.cup x b r d).w.jacobian = b.jac := by
  unfold Shape.Depths.jacobian Blot.jac
  rw [Fintype.prod_unique]
  refine Fintype.prod_equiv (g.arr g.base ()).panelEquiv _ _ fun j => ?_
  change ((g.arr g.base ()).brim _ r b.w _) ^ (g.arr g.base ()).profile.panelDim j = _
  rw [Arrangement.brim_out _ _ hr, Arrangement.panelDim_eq]

lemma cup_rank [HaveLocale] (h : b.Reads x) (hr : ∀ i, r ≤ b.w i) :
    letI := (l.setting Unit).action
    (g.cup x b r d).rank (l.setting Unit).plaques.μ
      (fun H => (l.roster Unit).Haar.real (H : Set _)) = b.rent := by
  let := (l.setting Unit).action
  have hm : (g.cup x b r d).mass (l.setting Unit).plaques.μ
      (fun H => (l.roster Unit).Haar.real (H : Set _)) = b.area := by
    unfold Basin.mass
    refine (div_eq_iff (Drift.stab_vol_pos (g.tideline x)).ne').mpr ?_
    exact Drift.print_mass _ (g.tideline_reads h)
  dsimp only
  funext a
  rw [Basin.rank, hm, g.cup_jacobian _ _ hr, g.dim, Fintype.card_unit, mul_one, Blot.rent]

open Filter
open scoped _root_.Topology

lemma cup_small (x) (b : Blot S) (r : ℚ) {a : ℝ} (ha : 0 < a) :
    ∃ d > 0, (∃ q : ℚ, d = q * Real.log p) ∧
      ∀ᶠ v in 𝓝 b.w, (g.cup x {b with w := v} r d).Mild a := by
  have size : ∀ᶠ d : ℝ in 𝓝 0, ∀ i j, d * g.brim r b.w i j < a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : Continuous (fun d : ℝ => d * g.brim r b.w i j) := continuous_id'.mul continuous_const
    exact (h.tendsto _).eventually (gt_mem_nhds (by simpa using ha))
  obtain ⟨e,he,hs⟩ := Metric.eventually_nhds_iff.mp size
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.property.one_lt)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_pos he hl)
  have hd := mul_pos hq hl
  have sm := hs (show dist (q * Real.log p) 0 < e by
    rwa [Real.dist_eq,sub_zero,abs_of_pos hd, ← lt_div_iff₀ hl])
  refine ⟨_,hd,⟨q,rfl⟩,eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  have h : Continuous (fun v => q * Real.log p * g.brim r v i j) :=
    continuous_const.mul (continuous_pi_iff.mp ((g.arr g.base ()).continuous_brim p r) j)
  exact ((h.tendsto _).eventually (gt_mem_nhds (sm i j))).mono fun _ k => le_of_lt k

open Tags.String

/-- A positive height at the *retagged* site endorses a genuine
threshold spot at the actual tags and original (possibly slower)
speeds, provided centers are synchronized. -/
lemma cup_spray [HaveLocale] {v} (hvw : b.w ≤ v)
    {H} (valid : (g.cup x {b with w := v} r d).Valid)
    (mild : (g.cup x {b with w := v} r d).Mild H)
    {z z' : g.Tags} (i : (g.quake z ()).Pair) (i' : (g.quake z' ()).Pair)
    (lab : i.label = i'.label) (sync : Synch H (i.string false) (i'.string false))
    {c : (g.quake z ()).String false} (near : Synch H c (Drift.radio (g.tideline x)))
    {s : ℝ} (hs : 0 ≤ s)
    (fee : s < (g.cup x {b with w := v} r d).height (Rise.strings g.base (fun _ => i'))
      (Rise.label (fun _ => i'))) :
    ∃ w : l.Window, w.1 = 1 ∧ i.window w ∈ b.spot c s := by
  let B := g.cup x {b with w := v} r d
  obtain ⟨w,h1,hlabel,hlink⟩ := Drift.thaw_hit B (f := b.foot l) (fun _ => id)
    (valid.hit hs fee)
  refine ⟨w,h1,?_,?_⟩
  · have sh : ∀ j, (s • B.w) () j ≤ H :=
      fun j => ((valid.depth_mono (fee.le.trans (valid.height_le ..))) () j).trans (mild () j)
    have along := ((l.field.shift_link w.2.1⁻¹ (LinkBox.mono sync sh)).trans hlink).trans
      (LinkBox.mono near.symm sh)

    apply LinkBox.box
    refine along.symm.mono fun j => ?_
    change _ * s ≤ s * (g.arr g.base ()).brim p r v j
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((g.arr g.base ()).speed_le_brim p r hvw j) hs
  · change l.view i.label w ∈ _
    rw [lab]
    exact hlabel

end Rise
end OAI.NumberTheory.Langlands.LatticeModifications
