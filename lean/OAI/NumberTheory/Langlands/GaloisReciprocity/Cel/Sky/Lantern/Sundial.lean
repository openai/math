module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern.Postulates
import Mathlib.MeasureTheory.Integral.Average

/-! Equal grid calibration. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

namespace Lantern

open MeasureTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {S : RankPP Mat} {d : ℝ} {l : Label K C} {W : Wire K ℤ S d} {t : ℤ} {V : ℝ → S.Window}
  {e A : Amp} {I : Finset ℤ} {J : Links C} {F : Palette l} {s : Segment e}



lemma contact_rule (e i j z) :
    contact e i j z = contact e i j 0 * Real.exp z := by
  simp [contact, tick, min_add_add_right, Real.exp_add, mul_assoc]

lemma warm (e i j z) : 0 < contact e i j z := mul_pos e.pos (Real.exp_pos _)

lemma warms (e i j) : Monotone (contact e i j) := by
  intro a b h
  rw [contact_rule, contact_rule e i j b]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (warm ..).le

lemma weights (F : Palette l) : ∑ t, (haarProb K).real (F.patch t).set = 1 := by
  rw [← measureReal_biUnion_finset _ (fun t _ => (F.patch t).jordan.measurableSet)]
  · convert probReal_univ (μ := haarProb K) using 2
    ext k
    simpa [F.pull] using (F.partition (l.mark k)).exists
  intro a _ b _ h
  simp only [Function.onFun, F.pull, Set.disjoint_left]
  intro k x y
  exact h ((F.partition (l.mark k)).unique x y)

lemma snap (s : Segment e) : ∃ z : Level e, z.val ∈ s.set ∧
    ∀ i j, charge s i j = (s.b-s.a) * contact e i j z.val := by
  have dh := sub_pos.mpr s.lt
  obtain ⟨z, hz, ha⟩ := exists_eq_setAverage (μ := volume)
    (isConnected_Ico s.lt) Real.continuous_exp.continuousOn
    (Real.continuous_exp.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (by simp) (by rw [Real.volume_Ico]; positivity)
  rw [setAverage_eq, Real.volume_real_Ico, max_eq_left dh.le, smul_eq_mul] at ha
  refine ⟨⟨z,s.apos.trans hz.1,hz.2.le.trans s.ble⟩,hz,fun i j => ?_⟩
  change charge s i j = _ * contact _ _ _ z
  rw [charge, Segment.set, show contact e i j = _ from funext (contact_rule e i j)]
  dsimp only
  rw [integral_const_mul, ha, mul_left_comm (s.b-s.a), mul_inv_cancel_left₀ dh.ne']

/-- Grid with actual segments and calibrated samples. -/
structure Rays (e : Amp) (I : Finset ℤ) extends Grid e I where
  seg : Col → Segment e
  disjoint : Pairwise fun a b => Disjoint (seg a).set (seg b).set
  eq : ∀ a i, arc a i = (seg a).arc i
  wid : ∀ a, (seg a).b - (seg a).a = w
  in_seg : ∀ a, (sample a).val ∈ (seg a).set
  charge : ∀ a i j, charge (seg a) i j = w * contact e i j (sample a).val

lemma rays (e : Amp) (I) {δ : ℝ} (hδ : 0 < δ) : ∃ g : Rays e I, g.w < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (e.val / δ)
  have np := (div_pos e.pos hδ).trans hn
  let w := e.val / n
  have wp : 0 < w := div_pos e.pos np
  have nw : n*w = e.val := mul_div_cancel₀ _ np.ne'
  have wd : w < δ := (div_lt_iff₀ np).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  let s (a : Fin n) : Segment e :=
    ⟨a*w, ((a:ℝ)+1)*w, by positivity, by nlinarith,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt : (a:ℝ)+1 ≤ n) wp.le).trans nw.le⟩
  have width (a) : (s a).b - (s a).a = w := by dsimp [s]; ring
  have part (z) (hz : z ∈ Set.Ico 0 e.val) : ∃! a, z ∈ (s a).set := by
    have zp := div_nonneg hz.1 wp.le
    have lt : ⌊z/w⌋₊ < n :=
      (Nat.floor_lt zp).mpr ((div_lt_iff₀ wp).mpr (nw.symm ▸ hz.2))
    have iff (a) : z ∈ (s a).set ↔ ⌊z/w⌋₊ = a.val := by
      rw [Nat.floor_eq_iff zp, le_div_iff₀ wp, div_lt_iff₀ wp]
      rfl
    exact ⟨⟨_,lt⟩,(iff _).mpr rfl,fun a h => Fin.ext ((iff a).mp h).symm⟩
  choose z hz zs using fun a => snap (s a)
  refine ⟨{
    Col := Fin n, w := w, pos := wp, sum := by simpa using nw
    arc := fun a i => (s a).arc i, sample := z
    seg := s, eq := fun _ _ => rfl, wid := width, in_seg := hz
    charge := fun a i j => by rw [zs,width]
    disjoint := by
      intro a b ne
      refine Set.disjoint_left.mpr (fun x ax bx => ne ((part x ?_).unique ax bx))
      exact ⟨(s a).apos.trans ax.1, ax.2.trans_le (s a).ble⟩
    length := by
      intro a i
      simp [Segment.arc, tick, Real.volume_real_Ico, width, wp.le]
    inside := fun a i => Set.Ico_subset_Ico
      (add_le_add le_rfl (s a).apos) (add_le_add le_rfl (s a).ble)
    close := by
      intro a i x hx
      simp only [Segment.arc, tick, Set.mem_Ico] at hx
      rw [abs_le]
      unfold tick
      constructor <;> linarith [(hz a).1, (hz a).2, width a]
    partition := by
      intro i x hx
      simpa [Segment.arc, tick, Segment.set, le_sub_iff_add_le', sub_lt_iff_lt_add'] using
        part (x - i.val * e.val)
          ⟨(le_sub_iff_add_le').mpr hx.1, (sub_lt_iff_lt_add').mpr hx.2⟩
  }, wd⟩

/-- Uniform duration bound. -/
structure Light (e A : Amp) (I : Finset ℤ) where
  c : ℝ
  pos : 0 < c
  maxc : ∀ (s : Segment e) (i j : I), (A.val + A.val) * contact e i j s.b ≤ c

lemma light (e A I) : Nonempty (Light e A I) := by
  obtain ⟨d,h⟩ := (Set.finite_range (fun p : ↥I × ↥I =>
    (A.val + A.val) * contact e p.1 p.2 e.val)).bddAbove
  exact ⟨⟨max 1 d, by positivity, fun s i j =>
    (mul_le_mul_of_nonneg_left (warms e i j s.ble) (add_nonneg A.pos.le A.pos.le)).trans
      (le_max_of_le_right (h ⟨(i,j),rfl⟩))⟩⟩

def Light.long (b : Light e A I) := max b.c (I.card * (I.card * b.c))

lemma Light.long_pos (b : Light e A I) : 0 < b.long := b.pos.trans_le (le_max_left _ _)

lemma rays_ratio (g : Rays e I) (a : g.Col) (i j : ℤ) :
    Real.exp g.w * contact e i j (g.seg a).a = contact e i j (g.seg a).b := by
  rw [contact_rule, contact_rule e i j (g.seg a).b,
    mul_left_comm, ← Real.exp_add, ← g.wid a, sub_add_cancel]

/-- Calibration. -/
def gauge (b : Light e A I) (F : Palette l) (g : Rays e I) :
    Calibration A F g.toGrid b.long where
  r a :=
    { w := g.w, w_pos := g.pos
      R := Real.exp g.w, one_le := Real.one_le_exp g.pos.le
      p := fun t => (haarProb K).real (F.patch t).set
      nonneg := fun _ => measureReal_nonneg, sum_one := weights F
      α := fun i j => contact e i j (g.seg a).a
      pos := fun _ _ => warm ..
      symm := fun _ _ => by unfold contact; rw [min_comm]
      γ := fun i j => charge (g.seg a) i j
      lo := fun i j => by
        rw [g.charge]
        exact mul_le_mul_of_nonneg_left (warms e i j (g.in_seg a).1) g.pos.le
      hi := fun i j => by
        rw [g.charge, mul_left_comm (Real.exp _), rays_ratio]
        exact mul_le_mul_of_nonneg_left (warms e i j (g.in_seg a).2.le) g.pos.le
      long := b.long, long_pos := b.long_pos
      deep := fun i j => by
        rw [rays_ratio]
        exact le_max_of_le_left (b.maxc _ _ _) }
  width _ := rfl
  ratio _ := rfl
  weights _ _ := rfl
  duration _ := le_rfl
  gamma a i j := g.charge ..

lemma Rays.narrow (g : Rays e I) (a : g.Col) (i : I) {δ : ℝ} (h : g.w < δ) :
    Narrow δ (g.arc a i) := by
  rw [g.eq]
  intro x hx y hy
  simp only [Segment.arc, tick, Set.mem_Ico] at hx hy
  linarith [g.wid a]

end Lantern
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
