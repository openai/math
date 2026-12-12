module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeTateTwist
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeSplittingFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonFamily
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
import OAI.NumberTheory.Transcendence.IteratedPeriods.FiltrationProjectors
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-!
# Splitting frames after a Tate twist

The twisted Hodge action shifts the weight and Hodge filtrations. For
every sufficiently high twist, a weight-adapted comparison family admits
a local continuous splitting frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix Filter
open scoped Topology

variable {n : Type} [DecidableEq n] [Fintype n]

lemma twistHodgeAction_val (q : ℤ) (hod : HT → GL n ℂ) (t : HT) :
    (twistHodgeAction q hod t).val = (((t.1 * t.2)⁻¹ ^ q : ℂˣ) : ℂ) • (hod t).val := by
  rfl

lemma twistHodgeAction_add (q r : ℤ) (hod : HT → GL n ℂ) :
    twistHodgeAction (q+r) hod = twistHodgeAction q (twistHodgeAction r hod) := by
  funext t
  unfold twistHodgeAction
  rw [_root_.zpow_add, mul_smul]

lemma twistHodgeAction_zero (hod : HT → GL n ℂ) : twistHodgeAction 0 hod = hod := by
  funext t
  simp [twistHodgeAction]

lemma twistHodgeAction_intertwine {m : Type} [DecidableEq m] [Fintype m]
    (q : ℤ) (h : HT → GL n ℂ) (H : HT → GL m ℂ) (M : Matrix m n ℂ) (t : HT) :
    M * (twistHodgeAction q h t).val = (twistHodgeAction q H t).val * M ↔ M * (h t).val = (H t).val * M := by
  rw [twistHodgeAction_val, twistHodgeAction_val, Matrix.mul_smul, Matrix.smul_mul]
  exact (smul_right_injective _ (Units.ne_zero _)).eq_iff

lemma continuous_twistHodgeAction (q : ℤ) :
    Continuous (twistHodgeAction (n := n) q) := by
  refine continuous_pi (fun t => ?_)
  unfold twistHodgeAction
  have h : Continuous (fun H : HT → GL n ℂ => H t) := continuous_apply _
  let z := (t.1*t.2)⁻¹ ^ q
  convert continuous_const (y := z • (1 : GL n ℂ)) |>.mul h using 1
  funext H
  apply Units.ext
  change z.val • _ = z.val • (1 : Matrix n n ℂ) * (H t).val
  rw [Matrix.smul_mul, Matrix.one_mul]

lemma twistHodgeAction_eq_tateTwist {K : IntermediateField ℚ ℂ} (q : ℤ) (X : RSys K HT n) :
    twistHodgeAction q X.T = (X.tateTwist (archTate K) q).T := by
  funext t
  simp [twistHodgeAction]

lemma twistHodgeAction_W (q : ℤ) (h : HT → GL n ℂ) (w : ℤ) :
    hodgeW (twistHodgeAction q h) w = hodgeW h (w + 2*q) := by
  let X := hodgeSystem h
  rw [show h = X.T from rfl, twistHodgeAction_eq_tateTwist]
  exact (archTate_tateAction _).tateTwist_W X q w

lemma twistHodgeAction_F (q : ℤ) (h : HT → GL n ℂ) (p : ℤ) :
    hodgeF (twistHodgeAction q h) p = hodgeF h (p + q) := by
  let X := hodgeSystem h
  rw [show h = X.T from rfl, twistHodgeAction_eq_tateTwist]
  exact (archTate_tateAction _).tateTwist_F X q p

lemma isMHS_twistHodgeAction {q : ℤ} {X : RSys ⊤ HT n} (h : X.IsMHS id) :
    (hodgeSystem (twistHodgeAction q X.T)).IsMHS id := by
  rw [twistHodgeAction_eq_tateTwist]
  obtain ⟨M, mh⟩ := h.tateTwist (archTate_tateAction _) q
  exact ⟨M, mh.act, fun _ => definedOver_top _⟩

section
variable {ι : Type} [Fintype ι] {U : Set (ι → ℂ)}

/-- A local choice of weights, degrees and splitting frames for a high twist. -/
structure TwistedComparisonFrame (x : ι → ℂ) (P : ComparisonFamily U n) (wt : n → ℤ) where
  q : ℕ
  c : n → ℕ
  d : n → ℕ
  g : (ι → ℂ) → GL n ℂ
  wt_eq (i) : (c i : ℤ) = 2*q - wt i
  adapted : ∀ᶠ y in 𝓝 x, IsWeightAdapted (twistHodgeAction q (P.hodgeAction y)) c
  split : ∀ᶠ y in 𝓝 x, IsHodgeSplitting (twistHodgeAction q (P.hodgeAction y)) c d (g y)
  cont : ∀ᶠ y in 𝓝 x, ContinuousAt g y

variable {x : ι → ℂ} {P : ComparisonFamily U n} {wt : n → ℤ}

omit [Fintype ι] in
lemma TwistedComparisonFrame.le (s : TwistedComparisonFrame x P wt) (i : n) : s.d i ≤ s.c i :=
  s.split.self_of_nhds.le_weight s.adapted.self_of_nhds i

lemma eventually_exists_twistedComparisonFrame (good : P.IsAnalytic) (hw : P.HasCoordinateWeights wt) (hx : x ∈ U) :
    ∀ᶠ q : ℕ in atTop, ∃ s : TwistedComparisonFrame x P wt, s.q = q := by
  obtain ⟨l, u, _, bot⟩ := good.eventually_bounded_deRhamFiltration hx
  filter_upwards [eventually_ge_atTop u.toNat,
    eventually_all.2 (fun i => eventually_ge_atTop (wt i).toNat)] with q hq wq
  let c i := (2*(q:ℤ) - wt i).toNat
  have cw i : (c i : ℤ) = 2*q - wt i :=
    Int.toNat_of_nonneg (by specialize wq i; omega)
  have hU := good.isOpen.mem_nhds hx
  have a : ∀ᶠ y in 𝓝 x, IsWeightAdapted (twistHodgeAction q (P.hodgeAction y)) c := by
    filter_upwards [bot, hU] with y hb hy
    refine ⟨isMHS_twistHodgeAction (good.isMHS hy), ?_, ?_⟩
    · intro w v
      rw [twistHodgeAction_W]
      refine (hw y hy _ v).trans (forall_congr' fun i => imp_congr ?_ Iff.rfl)
      rw [cw]
      omega
    rw [twistHodgeAction_F]
    have b := hb.2
    rw [RSys.FdR, RSys.dRSub_eq_glSub] at b
    have b := (glSub (P.fiber y).P).injective
      (b.trans (BotHomClass.map_bot _).symm)
    exact bot_unique (((P.fiber y).anti_F id (show u ≤ 1+(q:ℤ) by omega)).trans b.le)
  obtain ⟨d, g, p⟩ := exists_eventual_continuous_splitting_frame a (by
    filter_upwards [hU] with y hy
    exact (continuous_twistHodgeAction _).continuousAt.comp (continuousAt_pi.mpr (good.continuous hy)))
  exact ⟨⟨q, c, d, g, cw, a, (eventually_and.mp p).1, (eventually_and.mp p).2⟩, rfl⟩

end

lemma twistHodgeAction_piece (q : ℤ) (h : HT → GL n ℂ) (p : ℤ × ℤ) :
    hodgeSpace (twistHodgeAction q h) p = hodgeSpace h (p + (q,q)) := by
  let X := hodgeSystem h
  rw [show h = X.T from rfl, twistHodgeAction_eq_tateTwist]
  exact (archTate_tateAction _).tateTwist_hodgePiece X q p

variable (n) in
lemma isHodgeSplitting_tate (q : ℕ) :
    IsHodgeSplitting (twistHodgeAction q (fun _ => 1)) (fun _ : n => 2*q) (fun _ => q) 1 := by
  intro i
  rw [twistHodgeAction_piece, mem_hodgeSpace]
  intro t
  simp [hodgeBidegree, hodgeChar_apply, two_mul]

variable (n) in
lemma isWeightAdapted_tate (q : ℕ) :
    IsWeightAdapted (twistHodgeAction q (fun _ => 1)) (fun _ : n => 2*q) :=
  (isHodgeSplitting_tate n q).adapted (fun _ _ lt => (lt_irrefl _ lt).elim)
    (fun _ _ _ => .inl (by simp [hodgeBidegree, two_mul]))

lemma twistHodgeAction_nat (q : ℕ) (h : HT → GL n ℂ) (t : HT) :
    twistHodgeAction q h t = ((t.1 * t.2)⁻¹ ^ q) • h t := rfl

lemma IsWeightAdapted.twistHodgeAction {h : HT → GL n ℂ} {wt : n → ℕ} (a : IsWeightAdapted h wt) (q : ℕ) :
    IsWeightAdapted (twistHodgeAction q h) (fun i => wt i + 2*q) where
  isMHS := isMHS_twistHodgeAction a.isMHS
  mem_W w v := by
    rw [twistHodgeAction_W, a.mem_W]
    exact forall_congr' fun i => imp_congr (by omega) Iff.rfl
  F_one := by
    rw [twistHodgeAction_F]
    exact bot_unique (((hodgeSystem h).anti_F id (show (1:ℤ) ≤ 1+q by omega)).trans a.F_one.le)

lemma IsHodgeSplitting.twistHodgeAction {h : HT → GL n ℂ} {wt d : n → ℕ} {g : GL n ℂ}
    (s : IsHodgeSplitting h wt d g) (q : ℕ) :
    IsHodgeSplitting (twistHodgeAction q h) (fun i => wt i + 2*q) (fun i => d i + q) g := by
  intro i
  rw [twistHodgeAction_piece]
  convert s i using 2
  simp [hodgeBidegree]
  omega

end OAI.NumberTheory.Transcendence.IteratedPeriods
