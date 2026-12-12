module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeEquivalence
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SharedLabels

/-!
# CutCalibration control

Generators with the row label locally visible can relay control to a wire.
Adapts particularly Conjecture.Template.Width.Endpoint, Conjecture.Cloud.Weave.Literal
(one-place tensor and compression cost computation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ThermalPrice
open Filter Matrix

section Finite
open scoped Classical Kronecker
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {u : ℝ}

/-- The row label is locally visible at u. -/
def Visible (u : ℝ) (p : Gen X) : Prop :=
  ∃ c : p.portLayout.port → X, p.portLayout.net.Local (PortLayout.atom u X).net c ∧
    ∀ x z, x ≠ c z → p.mat x z = 0

lemma Visible.wire (u : ℝ) : Visible u (Gen.wire u X) :=
  ⟨fun x => x, fun _ _ _ h => h, fun x z hx => by rw [Gen.wire_mat, one_apply, ite_eq_right hx]⟩

lemma Visible.prod {p : Gen X} {q : Gen Y} (hp : Visible u p) (hq : Visible u q) :
    Visible u (p.prod q) := by
  obtain ⟨c,hc,h⟩ := hp
  obtain ⟨d,hd,k⟩ := hq
  refine ⟨fun z => (c z.1, d z.2), fun _ _ _ r s => Prod.ext (hc _ r.1 s) (hd _ r.2 s), ?_⟩
  rintro ⟨x,y⟩ z e
  change p.mat x z.1 * q.mat y z.2 = 0
  by_cases r : x = c z.1
  · rw [k y _ (fun v => e (Prod.ext r v)), mul_zero]
  · rw [h x _ r, zero_mul]

lemma low_atom {f : ValuationType} {t : ℝ} (u : ℝ)
    {M : Matrix X X ℂ} (h : f.On M 1) :
    f.Low t (.atom u X) (.atom u X) M 0 := by
  cases f
  · exact Cost.atom _ _ (ValuationType.on_arch.mp h)
  · exact ValuedColumnCost.atom _ _ ((PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp h)

variable {f : ValuationType} {t : ℝ} {m n k l : PortLayout}

lemma low_probe {s : m.port → n.port} (hi : Function.Injective s) (hl : m.net.Local n.net s) :
    f.Low t n m (probe s) 0 := by
  cases f
  · exact Cost.probe _ hi hl
  · exact ValuedColumnCost.probe _ hl

lemma low_transpose {E : Matrix n.port m.port ℂ}
    (h : f.Low t m n E 0) : f.Low t n m Eᵀ 0 := by
  cases f
  · exact Cost.transpose h
  · exact ValuedColumnCost.transpose h

lemma low_one [DecidableEq m.port] : f.Low t m m 1 0 := by
  cases f
  · exact Cost.one _ _
  · exact ValuedColumnCost.one _ _

lemma low_mul {E : Matrix n.port m.port ℂ} {F : Matrix m.port k.port ℂ}
    (h : f.Low t m n E 0) (g : f.Low t k m F 0) :
    f.Low t k n (E*F) 0 := by
  rw [← zero_add (0 : ℝ)]
  cases f
  · exact Cost.mul h g
  · exact ValuedColumnCost.mul h g

lemma low_kron {E : Matrix n.port m.port ℂ} {F : Matrix l.port k.port ℂ}
    (w : f.Low t m n E 0) (v : f.Low t k l F 0) :
    f.Low t (m.prod k) (n.prod l) (E ⊗ₖ F) 0 := by
  rw [← zero_add (0 : ℝ)]
  cases f
  · exact Cost.kron w v
  · change ValuedColumnCost _ _ _ _ _ at w v ⊢
    refine ⟨add_nonneg le_rfl le_rfl, ?_, ?_⟩
    · refine (w.tp.tmul v.tp).pull
        (f := fun z : (n.port × l.port) × m.port × k.port => ((z.1.1,z.2.1),(z.1.2,z.2.2))) ?_
      intro _ _ _ i
      exact ⟨⟨fun _ e => (i.1 _ e).1, fun _ e => (i.2 _ e).1⟩,
        fun _ e => (i.1 _ e).2, fun _ e => (i.2 _ e).2⟩
    · rw [add_div, Real.exp_add]
      exact w.op.kronecker v.op

private lemma relay_low {m n : PortLayout} (s : n.port → m.port × X)
    (hi : Function.Injective s) (hl : n.net.Local (m.prod (.atom u X)).net s)
    {f : ValuationType} {t : ℝ} {M : Matrix X X ℂ} (h : f.On M 1) :
    f.Low t n n (((1 : Matrix m.port m.port ℂ) ⊗ₖ M).submatrix s s) 0 := by
  have p := low_probe (t := t) (f := f) hi hl
  simpa only [mul_probe, probe_mul, submatrix_submatrix, Function.id_comp, Function.comp_id]
    using! low_mul (low_mul p (low_kron (low_one (m := m)) (low_atom u h))) (low_transpose p)

def CanRun (f : ValuationType) (t : ℝ) (p : Gen X) (M : Matrix X X ℂ) : Prop :=
  ∃ E, f.Low t p.portLayout p.portLayout E 0 ∧ p.mat * E = M * p.mat

lemma Visible.relay {p : Gen X} (hp : Visible u p)
    {f : ValuationType} (t : ℝ) {M : Matrix (X × Y) (X × Y) ℂ} (h : f.On M 1)
    (hz : ∀ i j, i.1 ≠ j.1 → M i j = 0) :
    CanRun f t (p.prod (Gen.wire u Y)) M := by
  obtain ⟨c,hc,hx⟩ := hp
  let s : p.portLayout.port × Y → p.portLayout.port × X × Y := fun z => (z.1,c z.1,z.2)
  have hi : Function.Injective s := Function.LeftInverse.injective
    (g := fun z => (z.1,z.2.2)) (fun _ => rfl)
  refine ⟨_, relay_low (m := p.portLayout) (u := u)
    (n := p.portLayout.prod (.atom u Y)) s hi
    (fun _ _ _ e => ⟨e.1, fun h => Prod.ext (hc _ e.1 h) (e.2 h)⟩) h, ?_⟩
  change (p.mat ⊗ₖ (show Matrix Y Y ℂ from (Gen.wire u Y).mat)) * (show Matrix (p.portLayout.port × Y) (p.portLayout.port × Y) ℂ from _) = M * (p.mat ⊗ₖ (show Matrix Y Y ℂ from (Gen.wire u Y).mat))
  rw [Gen.wire_mat]
  ext ⟨a,b⟩ ⟨x,y⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, s, kroneckerMap_apply, one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases he : a = c x
    · rw [he,mul_comm]
    · rw [hx a x he, zero_mul, mul_zero]
  · intro x' _ he
    rw [hz _ _ (Ne.symm he), zero_mul]
  · simp

lemma wire_canRun {f : ValuationType} (t u : ℝ)
    {M : Matrix X X ℂ} (h : f.On M 1) :
    CanRun f t (Gen.wire u X) M := ⟨M, low_atom u h, by
    erw [Gen.wire_mat]
    exact (Matrix.one_mul M).trans (Matrix.mul_one M).symm⟩

omit [Nonempty X] in
open scoped Matrix.Norms.L2Operator in
private lemma chill {f : ValuationType} (x : ℝ)
    {M : Matrix X X ℂ} (h : f.On M (Real.exp x)) :
    f.On ((f.blot x)⁻¹ • M) 1 := by
  suffices f.On ((f.blot x)⁻¹ • M) (f.v (f.blot x)⁻¹ * Real.exp x) from
    this.mono (by rw [map_inv₀]; exact (inv_mul_le_one₀ (f.v_blot_pos x)).2 (f.blot_spec x).2.1)
  cases f
  · rw [ValuationType.on_arch,norm_smul]
    exact mul_le_mul_of_nonneg_left (ValuationType.on_arch.mp h) (norm_nonneg _)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.smul h _

end Finite

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X Y : Safe C.mood}

lemma fixed (x : Hall C X) (p : Track X) (hx : x.val = p.lat C)
    (g : X ⇝ X) (hf : AdmissibleGate.Tight C.mood g.mat)
    (h : ∀ i (d : ℂ), C.fire.On (d • g.mat i) 1 →
      CanRun C.fire (C.t i) (p.tile i).gen (d • g.mat i)) :
    run g x = x := by
  apply ShiftedLattice.eq_of_le_of_vol _ (LatticeAction.vol_run ..).ge
  change (run g x).val ≤ x.val
  rw [Hall.val_run, hx, Twist.move, AmbientLattice.rescale_self, AmbientLattice.push_le]
  apply AmbientLattice.Arrow.of_shift p.briq.scroll.dim
  intro r hr
  let d i := C.fire.blot (r / C.t i)
  have lit : p.briq.scroll.Lit p.briq.scroll (fun i => (d i)⁻¹ • g.mat i) := by
    apply Scroll.lit_zero_budget
    filter_upwards [hf _ hr] with i hi
    obtain ⟨E,hE,e⟩ := h i _ (chill _ hi)
    refine ⟨E,hE,?_⟩
    change (p.briq.gen i).pp.Action (p.briq.gen i).pp _ E
    intro v x hx
    rw [PP.sol_pp] at hx ⊢
    rw [← hx,mulVec_mulVec,mulVec_mulVec]
    change (((_ : ℂ) • (p.tile i).gen.mat) * E) *ᵥ _ = (_ * ((_ : ℂ) • (p.tile i).gen.mat)) *ᵥ _
    rw [smul_mul, Matrix.mul_smul, e]
  apply (lit.arrow C).scaled p.briq.scroll.dim
  intro s hs
  filter_upwards [(C.mood.blot_tendsto (fun _ => r)).eventually
    (ge_mem_nhds (sub_pos.mpr hs))] with i hi
  exact ⟨d i, (Real.log_le_iff_le_exp (C.fire.v_blot_pos _)).mp
    ((le_div_iff₀' (C.t_pos i)).mpr ((sub_le_sub_iff_right r).mp hi)),
    (smul_inv_smul₀ (C.fire.blot_ne _) _).symm⟩

structure Zipper (C : PriceSystem ι) : Prop where
  prod {X Y : Safe C.mood} {x : Hall C X} {y : Hall C Y} {p : Track X} {q : Track Y} :
    x.val = p.lat C → y.val = q.lat C → (x ⊠ y).val = (p.prod q).lat C
  relabel {X Y : Safe C.mood} {x : Hall C X} {p : Track X} (e : ∀ i, X i ≃ Y i) :
    x.val = p.lat C → (run (AdmissibleGate.perm e) x).val = (p.relabel e).lat C

structure Fountain (C : PriceSystem ι) : Prop extends Zipper C where
  allShared {X : Safe C.mood} (hX : X.Warm) {a b : ℝ} (p : Taps a b) :
    (C.ghz X a b).val =
      (Track.shared X (fun _ => p) (.const _) (.const _) (.const _)).lat C

lemma Fountain.visible (h : Fountain C) {t : ℝ} {x : Hall C X} (hx : TapProd C t X x) :
    ∃ p : Track X, x.val = p.lat C ∧ ∀ i, Visible (t*C.step i) (p.tile i).gen := by
  induction hx with
  | @ghz X hX a b ha hb =>
    let q := Taps.rich {t} (ha.trans hb)
    obtain ⟨j,hj⟩ := (q.mem_palette t).mp (Taps.rich_mem _ (Finset.mem_singleton_self t) ha hb)
    refine ⟨_, h.allShared hX q, fun i => ?_⟩
    change Visible _ ((q.scale _ _).tile (X i)).gen
    refine ⟨fun z => z j, fun s _ _ he k => he j ?_, ?_⟩
    · change s = q.site j * _
      rw [hj]
      exact k
    · intro x z hx
      rw [Taps.mat_tile, ite_eq_right]
      exact fun k => hx (congrFun k j)
  | wire _ w => exact ⟨_, w, fun _ => Visible.wire _⟩
  | pack _ _ j k =>
    obtain ⟨_,e,f⟩ := j
    obtain ⟨_,w,v⟩ := k
    exact ⟨_, h.prod e w, fun i => (f i).prod (v i)⟩
  | relabel _ e k =>
    obtain ⟨_,w,v⟩ := k
    refine ⟨_, h.relabel e w, fun i => ?_⟩
    obtain ⟨c,hc,hx⟩ := v i
    exact ⟨e i ∘ c, fun s _ _ h k => congrArg (e i) (hc s h k),
      fun x z he => hx _ _ (fun r => he ((e i).symm_apply_eq.mp r))⟩

lemma Fountain.tap_ctrl (h : Fountain C) {t : ℝ} {x : Hall C X} (hx : TapProd C t X x)
    {y : Hall C Y} (hy : y.val = (Track.wireAt Y t).lat C)
    (g : X ◇ Y ⇝ X ◇ Y) (hf : AdmissibleGate.Tight C.mood g.mat)
    (hz : ∀ i (p q : X i × Y i), p.1 ≠ q.1 → g.mat i p q = 0) :
    run g (x ⊠ y) = x ⊠ y := by
  obtain ⟨_,e,w⟩ := h.visible hx
  exact fixed _ _ (h.prod e hy) g hf fun i _ hd =>
    (w i).relay _ hd (fun _ _ h => by rw [Matrix.smul_apply, hz i _ _ h, smul_zero])

lemma wire_fixed {t : ℝ} {x : Hall C X} (hx : x.val = (Track.wireAt X t).lat C)
    (g : X ⇝ X) (hf : AdmissibleGate.Tight C.mood g.mat) :
    run g x = x :=
  fixed _ _ hx g hf fun _ _ hd => wire_canRun _ _ hd

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
