module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TensorSplitting
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.FusionProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Stacking
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Operations

/-!
# Tensor Q, then split (proof)

Use raw duplication from Fusion, then placement on a tray with no extra
slots from the Q side (avoiding a second tray shuffle).
Uses/adapts Supply.SplitProof (including `plus_perm`, itself giving the block
formula on Hall; generalize here), CentroidCosts.Stack, RayFusion card and proof,
RayPatio, Supply.Focus, OperatorBounds.Scroll.origin, FlagTests.SpoolCut
(for `back`), OperatorBounds.Draft, etc.;
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TensorSplitting

open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation
open Supply

variable {ι : Type} [OperatorBounds] {C : PriceSystem ι}

private theorem block (d : Bulk ι) (X₁ X₂ Y₁ Y₂ : Frame ι)
    (e : ∀ i, X₁ i ≃ Y₁ i) (f : ∀ i, X₂ i ≃ Y₂ i)
    (x : AmbientLattice C d X₁) (y : AmbientLattice C d X₂) :
    (x.sum y).push (Y₁.sum Y₂) _ (fun i => .pmat ((e i).sumCongr (f i))) =
      (x.push Y₁ _ (fun i => .pmat (e i))).sum (y.push Y₂ _ (fun i => .pmat (f i))) := by
  rw [AmbientLattice.sum_push]
  refine AmbientLattice.push_congr _ (.of_forall fun i => ?_)
  ext (_|_) (_|_) <;> simp [Equiv.pmat_apply]

private def cold (C : PriceSystem ι) (A : Safe C.mood) : BoundedGenerator C.mood A.bulk A :=
  BoundedGenerator.wire C.mood A (fun _ => 0) (by simp; exact Cap.const _)

private lemma fruit (C : PriceSystem ι) (A : Safe C.mood) : TransverseComparison.Fruit (Q C A) :=
  ⟨cold C A, rfl⟩

private lemma halve (p : TransverseComparison.Rack C) (g : TransverseComparison.Garden p)
    (X S D : Safe C.mood) (e : ∀ i, S i ≃ D i ⊕ D i)
    (x : StrictComponent C X) :
    let j : ∀ i, (X ◇ S) i ≃ ((X ◇ D).sum (X ◇ D)) i :=
      fun i => (Equiv.prodCongr (.refl _) (e i)).trans (.prodSumDistrib ..)
    let b := p.put x (Q C D)
    perm (B := (X ◇ D).sum (X ◇ D)) j (p.put x (Q C S)) = b.plus b := by
  intro j
  dsimp only
  induction x using Zone.induction with
  | closed =>
    have a := (g.iso X (fruit C D)).continuous
    exact isClosed_eq
      ((g.gate _).continuous.comp (g.iso X (fruit C S)).continuous)
      (Zone.continuous_plus a a)
  | valid x hx =>
    obtain ⟨t,ht⟩ := hx
    obtain ⟨_,emul⟩ := (Fusion.solve _ C).raw _ _ t S D e
    apply Zone.ext
    rw [perm, AdmissibleGate.val_act, Twist.move, Zone.val_plus,
      g.pack _ _ t (cold C S) ht.symm rfl, g.pack _ _ t (cold C D) ht.symm rfl]
    simp only [stack, Scroll.pack, Scroll.lat_rescale, AmbientLattice.rescale_rescale]
    rw [← AmbientLattice.rescale_push]
    erw [emul]
    simp only [AmbientLattice.rescale_sum, AmbientLattice.rescale_rescale]
    rfl

private lemma fixed (p : TransverseComparison.Rack C) (g : TransverseComparison.Garden p)
    (X S D Y : Safe C.mood) (e : ∀ i, S i ≃ D i ⊕ D i)
    (l r : ∀ i, (X ◇ D) i ≃ Y i) (x : StrictComponent C X) :
    let b := p.put x (Q C D)
    (perm (B := Y.sum Y) (diptych (D := D) (Y := Y) e l r) (p.put x (Q C S))).val =
      stack (perm (B := Y) l b).val (perm (B := Y) r b).val := by
  intro b
  let j : ∀ i, (X ◇ S) i ≃ ((X ◇ D).sum (X ◇ D)) i :=
    fun i => (Equiv.prodCongr (.refl _) (e i)).trans (.prodSumDistrib ..)
  let u : X ◇ S ⇝ ((X ◇ D).sum (X ◇ D)) := AdmissibleGate.perm j
  let v : ((X ◇ D).sum (X ◇ D)) ⇝ Y.sum Y :=
    AdmissibleGate.perm fun i => (l i).sumCongr (r i)
  rw [perm, ← show u ⨟ v = AdmissibleGate.perm (diptych (D := D) (Y := Y) e l r) from
    AdmissibleGate.PermTrace.perm_seq .., AdmissibleGate.val_act]
  refine (Twist.move_seq C u.twist v.twist _).trans ?_
  change v.twist.move C (perm j _).val = _
  rw [halve p g]
  change v.twist.move C (b.plus b).val = _
  simp only [perm, AdmissibleGate.val_act, Twist.move, Zone.val_plus, stack, AmbientLattice.rescale_push,
    AmbientLattice.rescale_sum, AmbientLattice.rescale_rescale]
  exact block (C := C) _ (X ◇ D).toFrame (X ◇ D).toFrame Y Y l r _ _

public lemma small (a : TransverseComparison.Claim)
    (X S D Y : Safe C.mood) (e : ∀ i, S i ≃ D i ⊕ D i)
    (l r : ∀ i, (X ◇ D) i ≃ Y i) (x : Hall C X) :
    let b := x ⊠ hallO C D
    run (AdmissibleGate.perm (diptych (D := D) (Y := Y) e l r)) (x ⊠ hallO C S) =
      (run (AdmissibleGate.perm (Y := Y) l) b).plus (run (AdmissibleGate.perm (Y := Y) r) b) := by
  obtain ⟨p,g⟩ := a.2 _ C
  have z := fixed p g.toGarden X S D Y e l r x.toStrictComponent
  simp only [Q, g.hall x (fruit C S), g.hall x (fruit C D)] at z
  dsimp only
  apply Zone.ext
  simp only [Hall.val_run, Zone.val_plus]
  exact z

section
variable {m : ValuedScale ι}

/-- Coordinate reordering for a tray T: the extra branch permutation needed
in the fixed split when we commute past T. -/
private def branch {X D Y : Safe m} (T : Safe m) (l : ∀ i, (X ◇ D) i ≃ Y i)
    (i : ι) : ((X ◇ T) ◇ D) i ≃ (Y ◇ T) i :=
  (((Equiv.prodAssoc ..).trans
    (Equiv.prodCongr (.refl _) (.prodComm ..))).trans
    (Equiv.prodAssoc ..).symm).trans ((l i).prodCongr (.refl _))

open AdmissibleGate.PermTrace

omit [OperatorBounds] in
private lemma path {X D Y : Safe m} (T : Safe m) (l : ∀ i, (X ◇ D) i ≃ Y i) :
    (wakeG ⨟ (AdmissibleGate.perm l ⨷ idG) : ((X ◇ T) ◇ D) ⇝ (Y ◇ T)) =
      AdmissibleGate.perm (branch T l) := by
  simp only [wakeG, perm_idG, perm_assocG, perm_swapG, perm_par, perm_seq, perm_invG]
  rfl

omit [OperatorBounds] in
private lemma reorder {X S D Y : Safe m} (T : Safe m)
    (e : ∀ i, S i ≃ D i ⊕ D i)
    (l r : ∀ i, (X ◇ D) i ≃ Y i) :
    (AdmissibleGate.perm (branch T (diptych (D := D) (Y := Y) e l r)) :
      ((X ◇ T) ◇ S) ⇝ (Y.sum Y ◇ T)) =
      AdmissibleGate.perm (diptych (D := D) (Y := Y ◇ T) e
        (branch (Y := Y) T l) (branch (Y := Y) T r)) ⨟ file Y Y T := by
  rw [file, perm_seq]
  apply perm_ext
  rintro i ⟨⟨x,t⟩,s⟩
  obtain ⟨(d|d),rfl⟩ := (e i).symm.surjective s <;>
    simp [diptych, branch]

end

section
open Whole
variable [Stabilize.{1,1}] {M : Mask (Safe C.mood)} (L : Nook C M)
  {I J K : L.D → Type 1} {u : Rename I K} {v : Rename J K}
  (h : Separate u v) (X S Y : Safe C.mood)

local notation "P" => table C L

/-- Specialization of tensor_put_base in the tray coordinates. -/
private lemma view (p : ∀ i, (X ◇ S) i ≃ Y i) (s : Supply.Tray L.reg I)
    (x : Hall C (X ◇ s.reg)) :
    (P).gate (AdmissibleGate.perm (Y := Y) p) ((P).tensor h (place C L s x) (o C L J S)) =
      place C L (s.map u)
        (run (AdmissibleGate.perm (Y := Y ◇ s.reg) (branch s.reg p)) (x ⊠ hallO C S)) := by
  rw [o, solo, place, Stock.tensor_put_base, Stock.gate_put, ← run_seq,
    ← AuxiliaryCompletion.put_pack, ← AuxiliaryCompletion.put_run]
  erw [path s.reg p]
  rfl

end

section
open Matrix ShiftedLattice CentroidCosts MeasureTheory
open scoped NNReal ENNReal
variable {X : Reg ι}

omit [OperatorBounds] in
private lemma back (C : PriceSystem ι) (X : Reg ι) :
    C.Fits (X.sum X).bulk X.bulk :=
  Pace.fits_of_bound (C := 2) (.of_forall fun i => by
    rw [div_le_iff₀ (X.bulk.pos i)]
    change (Fintype.card (X i ⊕ X i) : ℝ) ≤ 2 * Fintype.card (X i)
    rw [Fintype.card_sum, Nat.cast_add, two_mul])

private lemma pieces (x y : Ground C X) :
    let z := (stack x y).rescale (back C X)
    z.push X _ (fun _ => .fst _ _) = x ∧ z.push X _ (fun _ => .codiag 0) = y := by
  simp only [stack, AmbientLattice.rescale_sum, AmbientLattice.rescale_rescale, AmbientLattice.rescale_self]
  constructor
  · apply eq_of_forall_ge_iff
    intro z
    rw [AmbientLattice.push_le]
    exact (AmbientLattice.arrow_cols (T := 1) (N := 0)).trans (by
      rw [AmbientLattice.arrow_one_iff]; exact and_iff_left (AmbientLattice.arrow_zero ..))
  · apply eq_of_forall_ge_iff
    intro z
    rw [AmbientLattice.push_le]
    exact (AmbientLattice.arrow_cols (T := 0) (N := 1)).trans (by
      rw [AmbientLattice.arrow_one_iff]; exact and_iff_right (AmbientLattice.arrow_zero ..))

private lemma same (x y x' y' : Ground C X) :
    Same (stack x y) (stack x' y') ↔ Same x x' ∧ Same y y' := by
  refine ⟨fun e => ?_, fun h => same_stack h.1 h.2⟩
  have b := (Draft.rescale (back C X)).same e
  constructor
  · rw [← (pieces x y).1, ← (pieces x' y').1]
    exact (Draft.push ..).same b
  · rw [← (pieces x y).2, ← (pieces x' y').2]
    exact (Draft.push ..).same b

private lemma point (k : Kind) (x y : Ground C X) :
    Settled k (stack x y) ↔ Settled k x ∧ Settled k y := by
  refine ⟨fun e => ?_, fun h => h.1.stacked h.2⟩
  have b := e.same
  rw [← stack_zeroPt, same] at b
  constructor
  · rw [← (pieces x y).1]
    refine e.push X _ _ _ (fun _ => .cols .one .zero) ?_
    erw [(pieces x y).1]; exact b.1
  · rw [← (pieces x y).2]
    refine e.push X _ _ _ (fun _ => .cols .zero .one) ?_
    erw [(pieces x y).2]; exact b.2

private lemma mixed (x y x' y' : Ground C X) {μ ν} (a : HasRelative x x' μ)
    (b : HasRelative y y' ν) : HasRelative (stack x y) (stack x' y')
      ((1/2 : ℝ≥0) • μ + (1/2 : ℝ≥0) • ν) := by
  have ha := a.1
  have hb := b.1
  refine ⟨⟨?_⟩, fun s =>
    (a.2.1 s).smul_measure_nnreal.add_measure (b.2.1 s).smul_measure_nnreal, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  intro s
  rw [stack, stack, AmbientLattice.call_sum, AmbientLattice.call_rescale _ (a.2.2 s),
    AmbientLattice.call_rescale _ (b.2.2 s)]
  unfold curve
  rw [integral_add_measure (a.2.1 s).smul_measure_nnreal (b.2.1 s).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  have h : C.ratio X.bulk (X.sum X).bulk = 1/2 := Zone.ratio_half C ⟨X⟩
  rw [h, map_add]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, mul_comm (1/2 : ℝ)]
  rfl

private lemma beyond (area : CentroidCosts.AreaClaim) (X : Reg ι) : Beyond C X := by
  refine ⟨same, mixed, ?_, point⟩
  intro x y x' y'
  have p (Z) : HallSpace.Pairs C Z := ((area.2 _ C).1 Z).1
  by_cases h : Same (stack x y) (stack x' y')
  · obtain ⟨l,r⟩ := (same ..).mp h
    obtain ⟨μ,a,_,_,i,_,f⟩ := (p X).law l
    obtain ⟨ν,b,_,_,j,_,g⟩ := (p X).law r
    obtain ⟨w,c,_,_,_,_,e⟩ := (p _).law h
    rw [← f, ← g, ← e, (p _).unique c (mixed _ _ _ _ a b),
      integral_add_measure i.smul_measure_nnreal j.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [ENNReal.ofReal_add, mul_comm (1/2 : ℝ), mul_comm (1/2 : ℝ),
      ← div_eq_mul_one_div, ← div_eq_mul_one_div,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_ofNat]
    all_goals positivity
  have z := h
  rw [← (p _).cost, not_lt_top_iff] at h
  rw [h]
  rw [same, ← (p X).cost, ← (p X).cost, not_and_or, not_lt_top_iff, not_lt_top_iff] at z
  rcases z with u | u <;> rw [u, ENNReal.top_div_of_ne_top (by simp)] <;> simp

end

omit [OperatorBounds] in
public theorem solve : Claim := by
  intro a area ι k C
  refine ⟨beyond area, block, fruit C, fixed, ?_⟩
  intro _ _ L c I J K _ _ u v h X S D Y e l r x
  dsimp only
  induction x using Whole.induction with
  | cl =>
    apply isClosed_eq
    · fun_prop
    · have z (g : X ◇ D ⇝ Y) : Continuous fun x : Whole C L I X =>
          (table C L).gate g ((table C L).tensor h x (Whole.o C L J D)) := by fun_prop
      exact c.continuous.comp ((z (AdmissibleGate.perm l)).prodMk (z (AdmissibleGate.perm r)))
  | h s x =>
    rw [view, view, view, reorder, run_seq, small a]
    obtain ⟨z,hz,h⟩ := c.place (s.map u)
      (run (AdmissibleGate.perm (Y := Y ◇ s.reg) (branch s.reg l)) (x ⊠ hallO C D))
      (run (AdmissibleGate.perm (Y := Y ◇ s.reg) (branch s.reg r)) (x ⊠ hallO C D))
    rw [h]
    rw [← Zone.val_plus] at hz
    rw [Zone.ext hz]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TensorSplitting
