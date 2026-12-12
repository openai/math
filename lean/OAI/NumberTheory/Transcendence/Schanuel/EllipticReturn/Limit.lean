module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Theta
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Activation
import OAI.NumberTheory.Transcendence.Schanuel.Register.GradeLaws
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Limits of elliptic theta returns

Apply the finite theta transport estimates along each edge of a
quadrilateral. After passage to the limit, the composite fixes the
initial state both at full width and on the specified high band.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Return Filter
open scoped Topology
open Seed

namespace ThetaLimit

open Growth Circuit CAT MovingFlags
open scoped Alphabet MatrixGroups

variable {ι : Type}

/-- CAT triangle bookkeeping for a return quadrilateral. -/
private theorem quad_error {X : Type*} [MetricSpace X] [Space X] [WSpace X]
    {p q r t : ι → BoundaryRotation Deck} (i : ι) (act : GaussianGL → X → X) (h : ∀ g, Isometry (act g))
    {x y I a b : X} {d : ℝ} (hx : dist x I ≤ d) (hy : dist y I ≤ d)
    (hp : dist ((p i).run (act ∘ cayley) I) b ≤ d)
    (hq : dist ((q i).run (act ∘ cayley) I) a ≤ d)
    (hr : dist ((r i).run (act ∘ cayley) a) b ≤ d)
    (ht : dist ((t i).run (act ∘ cayley) b) I ≤ d) :
    dist ((quad p q r t).run i act x) y ≤ 5 * d := by
  have step (s : ι → BoundaryRotation Deck) {u v z : X} {e : ℝ} (he : dist u v ≤ e)
      (hs : dist ((s i).run (act ∘ cayley) v) z ≤ d) :
      dist ((s i).run (act ∘ cayley) u) z ≤ e + d := by
    refine (dist_triangle ..).trans (add_le_add ?_ hs)
    have k := (arcTree s).dist_run_le i h u v
    rw [arcTree_run, arcTree_run] at k
    exact k.trans he
  let u := (p i).run (act ∘ cayley) x
  let v := (r i).run (act ∘ cayley) ((q i).run (act ∘ cayley) x)
  have du : dist u b ≤ d + d := step p hx hp
  have dv : dist v b ≤ d + d + d := step r (step q hx hq) hr
  have mid : dist (chord u v halfTime) b ≤ d + d + d := by
    have hmid := dist_chord_le u v b b halfTime
    rw [chord_same] at hmid
    have d0 : 0 ≤ d := dist_nonneg.trans hx
    refine hmid.trans ?_
    simp only [halfTime]
    linarith only [du,dv,d0]
  rw [quad_run]
  refine (dist_triangle _ I _).trans ?_
  rw [dist_comm I]
  exact (add_le_add (step t mid ht) hy).trans (le_of_eq (by ring))

/-! ### Scale choices -/

section
variable (M : DigitScale ι)

private def H (i : ι) : ℝ := 8 * M.k i

private def ρ (i : ι) : ℝ := M.N i / M.k i

private def Y (i : ι) : ℝ := M.k i * √(ρ M i)

private def R (i : ι) : ℝ := √(M.r i)

private def thin : Prop :=
  Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0)

private lemma root_pos (i) : 0 < R M i := Real.sqrt_pos_of_pos (M.r_pos i)

private lemma deep_ratio : Tendsto (ρ M) M.U atTop :=
  tendsto_atTop.2 fun c => (M.deep c).mono fun i h => (le_div_iff₀ (M.k_pos i)).2 h

private lemma ratio_k (i) : ρ M i * M.k i = M.N i :=
  div_mul_cancel₀ _ (M.k_pos i).ne'

private lemma deep_root : Tendsto (fun i => √(ρ M i)) M.U atTop :=
  Real.tendsto_sqrt_atTop.comp (deep_ratio M)

private lemma deep_height : Tendsto (H M) M.U atTop :=
  M.K.grows.const_mul_atTop (by norm_num)

private lemma deep_span : Tendsto (fun i => Y M i / H M i) M.U atTop := by
  refine ((deep_root M).atTop_div_const (by norm_num : (0:ℝ) < 8)).congr fun i => ?_
  dsimp only [Y, H]
  field_simp [(M.k_pos i).ne']

private lemma ratio_one : ∀ᶠ i in M.U, 1 ≤ ρ M i :=
  (deep_ratio M).eventually (eventually_ge_atTop 1)

private lemma span_lower : ∀ᶠ i in M.U, M.k i ≤ Y M i := by
  filter_upwards [(deep_root M).eventually (eventually_ge_atTop 1)] with i hi
  exact le_mul_of_one_le_right (M.k_pos i).le hi

private lemma span_upper {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in M.U, Y M i ≤ c * M.N i := by
  filter_upwards [ratio_one M, (deep_root M).eventually (eventually_ge_atTop (1/c))]
      with i hr hi
  have hr0 := zero_le_one.trans hr
  have hs := (div_le_iff₀ hc).mp hi
  rw [← ratio_k, ← Real.sq_sqrt hr0]
  calc
    Y M i ≤ Y M i * (√(ρ M i) * c) :=
      le_mul_of_one_le_right (mul_nonneg (M.k_pos i).le (Real.sqrt_nonneg _)) hs
    _ = _ := by unfold Y; ring

private def margin (c : ℝ) (i : ι) : ℝ := 3 * c * ρ M i

private lemma tight_margin (hm : thin M) (c : ℝ) :
    Tendsto (fun i => margin M c i / R M i) M.U (𝓝 0) := by
  simpa only [margin, mul_div_assoc, ρ, div_div, R, mul_zero]
    using hm.const_mul (3*c)

private lemma healthy_margin (hm : thin M) {c} (hc : 1 ≤ c) :
    ∀ᶠ i in M.U, 1 ≤ margin M c i ∧ margin M c i ≤ R M i := by
  filter_upwards [ratio_one M, (tight_margin M hm c).eventually (ge_mem_nhds one_pos)]
      with i hr hi
  exact ⟨one_le_mul_of_one_le_of_one_le (by linarith) hr, (div_le_one (root_pos M i)).mp hi⟩

private lemma margin_room {L : ι → ℕ} (h : L ≤ M.N) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ i in M.U, c * (Y M i + ((L + M.N) i : ℝ)) ≤ M.k i * margin M c i := by
  filter_upwards [span_upper M one_pos] with i hi
  rw [one_mul] at hi
  calc
    _ ≤ c * (3 * M.N i) := by
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc)
      rw [Pi.add_apply, Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ) |>.mpr (h i)]
    _ = _ := by rw [← ratio_k]; unfold margin; ring

private def err (c : ℝ) (δ : ι → ℝ) (i : ι) : ℝ :=
  5 * (c * (√(margin M c i * R M i) + δ i * R M i))

private lemma tight_err (hm : thin M) (c : ℝ) {δ : ι → ℝ} (hd : Tendsto δ M.U (𝓝 0)) :
    Tendsto (fun i => err M c δ i / R M i) M.U (𝓝 0) := by
  have l := (((tight_margin M hm c).sqrt.add hd).const_mul c).const_mul 5
  rw [Real.sqrt_zero, zero_add, mul_zero, mul_zero] at l
  refine l.congr fun i => ?_
  have hi := root_pos M i
  have e : margin M c i / R M i =
      (margin M c i * R M i) / ((R M i)^2) := by field_simp
  dsimp only [err]
  rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hi.le]
  field_simp

private lemma raw_sq_zero (hm : thin M) (c : ℝ) {δ : ι → ℝ} (hd : Tendsto δ M.U (𝓝 0))
    {X : ι → Type} (x y : StateFamily M.toScaledFamily X)
    (h : ∀ᶠ i in M.U, dist (x i) (y i) ≤ err M c δ i) :
    x.sq y = 0 := by
  have l : Tendsto (fun i => dist (x i) (y i) / R M i) M.U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tight_err M hm c hd)
      (.of_forall fun i => div_nonneg dist_nonneg (root_pos M i).le)
      (h.mono fun i hi => div_le_div_of_nonneg_right hi (root_pos M i).le)
  have k := l.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at k
  rw [StateFamily.sq, Scale.eval_eq_zero_iff]
  refine k.congr fun i => ?_
  dsimp only [R]
  rw [div_pow, Real.sq_sqrt (M.r_pos i).le, M.weight_eq, div_eq_inv_mul]

end

variable {M : DigitScale ι} {S : Set SL(2, ℤ)} {δ : ι → ℝ}
  {p q r t : ι → BoundaryRotation Deck} {a b : ι → CompactRegion}

/-! ### Monodromy growth -/

private lemma wide_cayley (g : ι → Deck) (h : ∀ᶠ i in M.U, TileSize (Y M i) (g i)) :
    M.Wide (matrixGerm M.U fun i => (cayley (g i)).val.map GaussianInt.toComplex) := by
  intro j k
  rw [matrixGerm_apply]
  refine (LogScale.sub_seqGerm ..).mpr fun c hc => ?_
  filter_upwards [h, span_lower M, span_upper M (half_pos hc)] with i hi hl hy
  calc
    _ ≤ 2 * Real.exp (Y M i) := norm_cayley_le hi j k
    _ ≤ Real.exp (Y M i) * Real.exp (Y M i) := by
      gcongr
      linarith [Real.add_one_le_exp (Y M i), M.two_le i]
    _ ≤ Real.exp (c * M.N i) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

private lemma limited_arc (h : Arc M.U S (H M) (Y M) δ a b p) :
    (arcTree p).Limited (BoundedGaussianGL M) := by
  refine (limited_arcTree ..).mpr fun z => ?_
  have hz : ∀ᶠ i in M.U, TileSize (Y M i) ((p i).g (z i)) := by
    filter_upwards [h] with i hi
    exact hi.some.size _
  refine ⟨wide_cayley _ hz, ?_⟩
  simpa only [map_inv] using wide_cayley (M := M) (fun i => ((p i).g (z i))⁻¹)
    (hz.mono fun _ hi => hi.inv)

/-! ### Macro and finite representatives -/

variable {L : ι → ℕ}

private def rawPair {n : ι → ℕ} (x y : StateFamily M.toScaledFamily (fun i => ComplexDigits (n i) Unit)) :
    StateFamily M.toScaledFamily (fun i => PairBus (n i)) :=
  StateFamily.run (fun _ => (ComplexDigits.binary ..).symm.toEquiv) (x.pack y)

private def wickSeed (W : ScalarTest M) (L : ι → ℕ) : StateFamily M.toScaledFamily (fun i => PairBus ((L+M.N) i)) :=
  rawPair (W.spark false L) (W.spark true L)

private lemma rawTest_apply (W : ScalarTest M) (i) :
    wickSeed W L i = run (pairEquiv ((L+M.N) i))
      ((W.actionFamily i).spark false (L i) (M.N i) rfl ⊠
       (W.actionFamily i).spark true (L i) (M.N i) rfl) := by
  unfold wickSeed rawPair ScalarTest.spark StateFamily.run StateFamily.pack
  rw [← run_par, ← run_seq]
  rfl

private lemma pair_fixed [StateSpace.Facts] (W : ScalarTest M) {s : RotationTree ι GaussianGL}
    (fix : (paintRaw s (wickSeed W L)).sq (wickSeed W L) = 0)
    (x y : Register M.toScaledFamily (L+M.N) Unit)
    (hx : x.rep.sq (W.spark false L) = 0) (hy : y.rep.sq (W.spark true L) = 0) :
    (paint s (Register.pair x y)).sq (Register.pair x y) = 0 := by
  let z := rawPair x.rep y.rep
  have hz : z.Represents (Register.pair x y) :=
    (x.represents.pack y.represents).run fun _ => (ComplexDigits.binary ..).symm
  have zd : z.sq (wickSeed W L) = 0 := by
    unfold z wickSeed rawPair
    rw [StateFamily.sq_run, StateFamily.sq_pack, hx, hy, add_zero]
  have zp : (paintRaw s z).sq (paintRaw s (wickSeed W L)) = 0 :=
    le_antisymm (by rw [← zd]; exact s.sq_applyRaw ..) (StateFamily.sq_ge_zero ..)
  rw [← (paint_represents s hz).sq_eq hz]
  exact StateFamily.sq_trans (StateFamily.sq_trans zp fix) ((StateFamily.sq_comm ..).trans zd)

/-! ### Hand-off -/

private lemma fixed_rawTest
    (rwv : ThetaTransport) (W : ScalarTest M) (hm : thin M) (hS : S.Finite)
    (hd : ∀ i, 0 < δ i) (hd0 : Tendsto δ M.U (𝓝 0))
    (hL : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i)
    (hp : Arc M.U S (H M) (Y M) δ (fun _ => regionI) b p)
    (hq : Arc M.U S (H M) (Y M) δ (fun _ => regionI) a q)
    (hr : Arc M.U S (H M) (Y M) δ a b r)
    (ht : Arc M.U S (H M) (Y M) δ b (fun _ => regionI) t) :
    (paintRaw (quad p q r t) (wickSeed W L)).sq (wickSeed W L) = 0 := by
  obtain ⟨i₀, -⟩ := hk.exists
  obtain ⟨c, hc, weave⟩ := rwv W.C (W.actionFamily i₀).one_le_C S hS
  refine raw_sq_zero M hm c hd0 _ _ ?_
  filter_upwards [hk, healthy_margin M hm hc, margin_room M hL hc, span_lower M, hp, hq, hr, ht]
    with i ik im room span ip iq ir it
  let F : ThetaScale W.C :=
    { A := M.arena i
      k := M.k i
      T := W.actionFamily i
      n := (L+M.N) i
      lo := L i
      hi := M.N i
      split := rfl
      H := H M i
      Y := Y M i
      m := margin M c i
      lk := ik
      kH := le_rfl
      kY := span
      m₁ := im.1
      mR := im.2 }
  obtain ⟨f, seed, play⟩ := weave F room
  have base : dist (wickSeed W L i) (f regionI) ≤ c * (F.loss + δ i * F.R) := by
    rw [rawTest_apply]
    exact seed.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (hd i).le F.R₀.le)) (zero_le_one.trans hc))
  rw [paintRaw_apply, rotorAct_eq]
  exact quad_error (p := p) (q := q) (r := r) (t := t)
    (I := f regionI) (a := f (a i)) (b := f (b i)) (d := c * (F.loss + δ i * F.R))
    i (fun g => run (spin ((L+M.N) i) Unit g)) (fun _ => isometry_run _)
    base base (play ip.some) (play iq.some) (play ir.some) (play it.some)

end ThetaLimit

open ThetaLimit

public theorem SeedReturn.of_estimates [ScalarTest.Bounds] (rwv : ThetaTransport) : SeedReturn := by
  intro ι _ M hm L hL hk W S hS _
  refine ⟨H M, Y M, deep_height M, deep_span M, ?_⟩
  intro δ hd hd0 a b p q r t hp hq hr ht
  constructor
  · rw [quad, RotationTree.limited_comp, RotationTree.limited_mix, RotationTree.limited_comp]
    exact ⟨limited_arc ht, limited_arc hp, limited_arc hr, limited_arc hq⟩
  · have k : ∀ᶠ i in M.U, M.k i ≤ 2 ^ M.N i :=
      hk.mono fun i h => h.trans (pow_le_pow_right₀ (by norm_num) (hL i))
    exact pair_fixed W
      (fixed_rawTest rwv W hm hS hd hd0 le_rfl k hp hq hr ht)
      _ _ (W.fullTest_glint false) (W.fullTest_glint true)
  · have le : L + M.N ≤ M.width := fun i => Nat.add_le_add_right (hL i) _
    rw [Register.highBits_pair le]
    exact pair_fixed W
      (fixed_rawTest rwv W hm hS hd hd0 hL hk hp hq hr ht)
      _ _ (W.high_fullTest_glint false hL hk) (W.high_fullTest_glint true hL hk)
