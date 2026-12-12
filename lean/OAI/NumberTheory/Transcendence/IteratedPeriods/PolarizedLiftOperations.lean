module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLineLift
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedVariationOperations
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

/-! Polarized lifts are preserved by tensor products, quotients and analytic base change. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MumfordTate.H MumfordTate.Spec Matrix Filter Topology

open scoped Kronecker

class PolarizedLiftTensorTheory : Prop where
  tensor {ι m n : Type} [Fintype ι] {x : ι → ℂ} {B : PuncturedLineFamily x}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : PuncturedLineVariation B m} {V : PuncturedLineVariation B n} (f : PolarizedNilpotentLift W) (g : PolarizedNilpotentLift V) :
    ∃ h : PolarizedNilpotentLift (W.tensor V), h.N = f.N ⊗ₖ (1 : Mat n) + (1 : Mat m) ⊗ₖ g.N

variable {ι κ : Type} {x : ι → ℂ} {x' : κ → ℂ} {B : PuncturedLineFamily x} {C : PuncturedLineFamily x'}
variable {m n m' n' : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
variable {W : PuncturedLineVariation B m} {V : PuncturedLineVariation B n} {W' : PuncturedLineVariation B m'} {V' : PuncturedLineVariation B n'}

private lemma cast_kron {a b c d R : Type} [CommRing R] (f : R →+* ℂ)
    (A : Matrix a b R) (B : Matrix c d R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext i j; exact map_mul f (A i.1 j.1) (B i.2 j.2)

namespace PuncturedLineVariation.Map

variable {D : Matrix n m ℚ}

lemma one (W : PuncturedLineVariation B m) : W.Map W 1 := by
  simp [PuncturedLineVariation.Map]

lemma comp {E : Matrix m' n ℚ} (he : V.Map W' E) (hd : W.Map V D) :
    W.Map W' (E * D) := by
  constructor
  · intro y p hp
    rw [Matrix.map_mul, Matrix.mul_assoc, hd.1 y p hp,
      ← Matrix.mul_assoc, he.1 y p hp, Matrix.mul_assoc]
  · intro y p hp z
    rw [Matrix.map_mul, Matrix.mul_assoc, hd.2 y p hp z,
      ← Matrix.mul_assoc, he.2 y p hp z, Matrix.mul_assoc]

lemma tensor {D' : Matrix n' m' ℚ} (h : W.Map V D) (h' : W'.Map V' D') :
    (W.tensor W').Map (V.tensor V') (D ⊗ₖ D') := by
  constructor
  · intro y p hp
    dsimp only [PuncturedLineVariation.tensor]
    simp only [Groups.glTens_val, cast_kron, ← mul_kronecker_mul,
      h.1 y p hp, h'.1 y p hp]
  · intro y p hp z
    dsimp only [PuncturedLineVariation.tensor]
    simp only [Groups.glTens_val, cast_kron, ← mul_kronecker_mul,
      h.2 y p hp z, h'.2 y p hp z]

variable [Fintype ι] [Fintype κ]

lemma pull (h : W.Map V D) (i : C.BasechangeMap B) :
    (W.pull i).Map (V.pull i) D :=
  ⟨fun _ p hp => h.1 _ p (i.valid hp), fun _ p hp => h.2 _ p (i.mark hp)⟩

lemma atArc (h : W.Map V D) (i : C.ArcMap B) :
    (W.atArc i).Map (V.atArc i) D := by
  constructor
  · simp [PuncturedLineVariation.atArc, PuncturedLineVariation.constantAlongLine]
  · exact fun _ _ hp => h.2 _ _ (i.valid (hp.2 0).1).mark

end PuncturedLineVariation.Map

variable [Fintype ι] [Fintype κ]

lemma PolarizedNilpotentLift.quotient (h : PolarizedNilpotentLift W) (D : Matrix n m ℚ) (hd : W.Map V D)
    (hs : Function.Surjective D.mulVec) (hz : D.map (Rat.castHom ℂ) * h.N = 0) :
    V.HasPolarizedLift :=
  ⟨{ m, l := m
     P := W, polarization := h, L := W
     inject := 1
     project := D
     into := .one W
     onto := hd
     inj := fun _ _ e => by simpa using e
     surj := hs
     N := h.N
     lift := by simp
     zero := hz }⟩

lemma PuncturedLineVariation.HasPolarizedLift.quotient (h : W.HasPolarizedLift) (D : Matrix n m ℚ) (hd : W.Map V D)
    (hs : Function.Surjective D.mulVec) :
    V.HasPolarizedLift := by
  obtain ⟨p⟩ := h
  exact ⟨{ p with
    project := D * p.project
    onto := hd.comp p.onto
    surj := Groups.msurj_mul hs p.surj
    zero := by rw [Matrix.map_mul, Matrix.mul_assoc, p.zero, Matrix.mul_zero] }⟩

lemma PuncturedLineVariation.HasPolarizedLift.tensor [PolarizedLiftTensorTheory] (h : W.HasPolarizedLift) (k : V.HasPolarizedLift) : (W.tensor V).HasPolarizedLift := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := k
  obtain ⟨f, hf⟩ := PolarizedLiftTensorTheory.tensor p.polarization q.polarization
  refine ⟨{
    m := p.m × q.m
    l := p.l × q.l
    P := p.P.tensor q.P
    polarization := f
    L := p.L.tensor q.L
    inject := p.inject ⊗ₖ q.inject
    project := p.project ⊗ₖ q.project
    into := p.into.tensor q.into
    onto := p.onto.tensor q.onto
    inj := Groups.minj_kronecker p.inj q.inj
    surj := Groups.msurj_kronecker p.surj q.surj
    N := p.N ⊗ₖ (1 : Mat q.l) + (1 : Mat p.l) ⊗ₖ q.N
    lift := ?_
    zero := ?_ }⟩
  · rw [hf, cast_kron, Matrix.add_mul, Matrix.mul_add]
    simp only [← mul_kronecker_mul, p.lift, q.lift, Matrix.mul_one, Matrix.one_mul]
  · rw [cast_kron, Matrix.mul_add]
    simp only [← mul_kronecker_mul, p.zero, q.zero, kronecker_zero, zero_kronecker, add_zero]

/-! ## Depth -/

omit [Fintype ι] in
lemma PuncturedLineFamily.AvoidsPole.eventually_shallow_nhds {y : ι → ℂ} {z : ℂ} (h : B.AvoidsPole y z) :
    ∃ r, 0 ≤ r ∧ ∀ᶠ u : (ι → ℂ) × ℂ in 𝓝 (y, z), B.shallow u.1 r u.2 := by
  have hl : ∀ᶠ r in (atTop : Filter ℝ), ∀ a,
      Real.exp (-r) < ‖z - B.pole y a‖ := by
    rw [eventually_all]
    intro a
    exact Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h.2 ⟨a, e.symm⟩)))
  obtain ⟨r, hr, hr', hr''⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((Real.tendsto_exp_atTop.eventually (eventually_gt_atTop ‖z‖)).and hl)).exists
  refine ⟨r, hr, ?_⟩
  unfold PuncturedLineFamily.shallow
  rw [eventually_and, eventually_all]
  have hz := continuous_snd.tendsto (y, z)
  refine ⟨hz.norm.eventually (ge_mem_nhds hr'), fun a => ?_⟩
  exact (hz.sub ((tendsto_pi_nhds.mp
    ((B.pole_cont h.1).tendsto.comp (continuous_fst.tendsto (y, z)))) a)).norm.eventually
    (le_mem_nhds (hr'' a))

lemma PuncturedLineFamily.BasechangeMap.shallow (i : C.BasechangeMap B) {y r t} (hy : y ∈ C.U) (h : C.shallow y r t) :
    B.shallow (i.f y) r t := by
  refine ⟨h.1, fun a => ?_⟩
  obtain ⟨b, hb⟩ : B.pole (i.f y) a ∈ Set.range (C.pole y) := by
    by_contra ha
    exact (i.ord ⟨hy, ha⟩).2 ⟨a, rfl⟩
  rw [← hb]
  exact h.2 b

/-! ## Pullbacks -/

/-- Pullback test for horizontality using moving marks. -/
lemma PolarizedNilpotentLift.horizontalAt (f : PolarizedNilpotentLift W) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {y : E → ι → ℂ} {t : E → ℂ} (p : ∀ z, Path 0 (t z)) {z : E}
    (hy : AnalyticAt ℂ y z) (ht : AnalyticAt ℂ t z)
    (hp : B.Valid (y z) (p z)) (hp' : PathLimit p (𝓝 z) (p z)) :
    VHS.Horizontal (fun b => W.hodgeFiltration (y b) (p b).toContinuousMap) z := by
  have ha : AnalyticAt ℂ (fun b => (y b, t b)) z := hy.prod ht
  apply (VHS.Horizontal.comp (φ := fun b => (y b, t b)) (z := z)
    (f.horiz _ _ _ hp) ha).congr
  exact (W.hod_near hp hy.continuousAt.tendsto hp').mono fun _ e => congrArg hodgeF e.symm

def PolarizedNilpotentLift.pull (f : PolarizedNilpotentLift W) (i : C.BasechangeMap B) : PolarizedNilpotentLift (W.pull i) where
  d := f.d
  pos := f.pos
  N := f.N
  Q := f.Q
  iso _ p hp := f.iso _ p (i.valid hp)
  comm _ p hp := f.comm _ p (i.valid hp)
  nil := f.nil
  skew := f.skew
  lowers _ p hp := f.lowers _ p (i.mark hp)
  mw := f.mw
  horiz y t p hp := by
    have ha : AnalyticAt ℂ (fun z : (κ → ℂ) × ℂ => (i.f z.1, z.2)) (y, t) :=
      ((i.analytic _ hp.source.1).comp analyticAt_fst).prod analyticAt_snd
    exact VHS.Horizontal.comp (φ := fun z => (i.f z.1, z.2)) (z := (y, t))
      (f.horiz _ _ _ (i.valid hp)) ha
  polarized := by
    obtain ⟨c, hc⟩ := f.polarized
    refine ⟨c, ?_⟩
    have ht : Tendsto i.f (𝓝 x') (𝓝 x) :=
      by simpa only [i.center] using (i.analytic x' C.center).continuousAt.tendsto
    filter_upwards [ht.eventually hc] with y hy
    intro p hp r hr hs
    exact hy p (i.mark hp) r hr (i.shallow (hp.2 0).1 hs)

def PolarizedNilpotentLift.atArc (f : PolarizedNilpotentLift W) (i : C.ArcMap B) : PolarizedNilpotentLift (W.atArc i) where
  d := f.d
  pos := f.pos
  N := f.N
  Q := f.Q
  iso := by simp [PuncturedLineVariation.atArc, PuncturedLineVariation.constantAlongLine, Pairing.Isom]
  comm := by simp [PuncturedLineVariation.atArc, PuncturedLineVariation.constantAlongLine]
  nil := f.nil
  skew := f.skew
  lowers _ _ hp := f.lowers _ _ (i.valid (hp.2 0).1).mark
  mw := f.mw
  horiz y t p hp := by
    have ha : AnalyticAt ℂ (fun z : (κ → ℂ) × ℂ => i.f z.1) (y, t) :=
      (i.analytic_f _ hp.source.1).comp analyticAt_fst
    have hb : AnalyticAt ℂ (fun z : (κ → ℂ) × ℂ => i.g z.1) (y, t) :=
      (i.analytic_g _ hp.source.1).comp analyticAt_fst
    exact f.horizontalAt (y := fun z : (κ → ℂ) × ℂ => i.f z.1)
      (t := fun z => i.g z.1) (fun z => .segment 0 (i.g z.1)) ha hb (i.valid hp.source.1)
      (.segment tendsto_const_nhds hb.continuousAt.tendsto)
  polarized := by
    obtain ⟨c, hc⟩ := f.polarized
    obtain ⟨s, hs, hsh⟩ := (i.valid C.center).target.eventually_shallow_nhds
    refine ⟨max 0 (c * (s + 1)), ?_⟩
    have ht := (i.analytic_f x' C.center).continuousAt.tendsto
    have ht' := (i.analytic_g x' C.center).continuousAt.tendsto
    have hx : Tendsto i.f (𝓝 x') (𝓝 x) := by simpa only [i.center] using ht
    filter_upwards [hx.eventually hc, (ht.prodMk_nhds ht').eventually hsh] with y hy hsh
    intro p hp r hr _ Y hY
    refine hy _ (i.valid (hp.2 0).1).mark s hs ?_ Y ?_
    · simpa using hsh
    · exact le_trans (le_max_right _ _)
        ((le_mul_of_one_le_right (le_max_left ..) (by linarith : 1 ≤ r + 1)).trans hY)

lemma PuncturedLineVariation.HasPolarizedLift.pull (h : W.HasPolarizedLift) (i : C.BasechangeMap B) : (W.pull i).HasPolarizedLift := by
  obtain ⟨p⟩ := h
  exact ⟨{ p with
    P := p.P.pull i
    polarization := p.polarization.pull i
    L := p.L.pull i
    into := p.into.pull i
    onto := p.onto.pull i }⟩

lemma PuncturedLineVariation.HasPolarizedLift.atArc (h : W.HasPolarizedLift) (i : C.ArcMap B) : (W.atArc i).HasPolarizedLift := by
  obtain ⟨p⟩ := h
  exact ⟨{ p with
    P := p.P.atArc i
    polarization := p.polarization.atArc i
    L := p.L.atArc i
    into := p.into.atArc i
    onto := p.onto.atArc i }⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
