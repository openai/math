module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.LocalMidpoint
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireEvaluation
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Primed
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PairRules
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Budgeting and evaluating the local recipe

Credits as in LocalMidpoint; in particular adapting HasSeedFactorization (including
its moving temperatures, through-index permutations),
the original ConvoyProof (coordinate rearrangements, filler half-chord;
now see SurfaceCover too). Prices like Station costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Circuit PeriodBounds FlagTests Equiv Filter Topology

local infixr:35 " ◇ₛ " => Reg.prod

variable {ι : Type} {X Y : Reg ι} {A B : Reg ι}

-- As PriceSelection.ArrivalProof paired; works for any ι.
lemma joinPow {L : ℕ} (h : Powered L X) (k : Powered L Y) :
    Powered L (X ◇ₛ Y) := by
  intro i
  obtain ⟨m,e⟩ := h i
  obtain ⟨n,f⟩ := k i
  exact ⟨m+n,(Fintype.card_prod _ _).trans (by rw [e,f,pow_add])⟩

variable [OperatorBounds] {C : PriceSystem ι}

open AdmissibleGate.PermTrace

-- cf. GateCosts.Tapping bulb_chord.
lemma filler_half (L : FlagTemplateLaws C) {R : Safe C.mood} (W : R.Warm) (x y : ℝ) :
    let g := fun t => C.ghz R t t
    chord (g x) (g y) halfTime = g ((x+y)/2) := by
  apply Eq.symm
  apply eq_chord <;>
    rw [coe_halfTime, ← sq_le_sq₀ dist_nonneg (by positivity), mul_pow,
      L.dist_ghz_sq W le_rfl le_rfl, L.dist_ghz_sq W le_rfl le_rfl] <;>
    exact le_of_eq (by ring)

section Hot

variable (X) (a : ∀ i, AddCommGroup (X i)) {s t : ι → ℝ} {S T : ℝ}
  (hs : Tendsto s C.U (𝓝 S)) (ht : Tendsto t C.U (𝓝 T))

include hs ht in
lemma eval_warm (v : Bool) :
    let q := fun j => C.ghz (X.safe C.mood) (level S T j) (level S T j)
    (warm X s t v).eval C = q 0 ⊠ q (cond v 2 4) := by
  have e (j : ℝ) : limUnder C.U (fun i => level (s i) (t i) j) = level S T j :=
    ((hs.min (hs.add ((ht.sub hs).const_mul 3))).add
      ((ht.sub hs).abs.const_mul j)).limUnder_eq
  simp only [warm, Cable.eval]
  unfold low high
  rw [e,e]

variable (L : FlagTemplateLaws C) (W : (X.safe C.mood).Warm)
include L W

private lemma plus {b d h : ℝ} (l : b ≤ d) (r : d ≤ h) :
    let R := X.safe C.mood
    let q := fun z => C.ghz R z z
    let p : R ◇ R ⇝ R ◇ R := AdmissibleGate.perm (fun i => unplus (a i))
    chord (q b ⊠ q h) (run p (q b ⊠ q d)) halfTime =
      C.ghz R b ((b+d)/2) ⊠ C.flag R a ((h+d)/2) ((h+b)/2) := by
  intro R q p
  let neg : R ⇝ R := AdmissibleGate.perm (fun i => letI := a i; Equiv.neg _)
  let m : R ◇ R ⇝ R ◇ R := neg ⨷ idG
  have : p = (neg ⨷ neg) ⨟ (shear R a ⨟ m) := by
    simp only [neg, m, shear, perm_idG, perm_par, perm_seq]
    rfl
  have fixG (x y : ℝ) : run neg (C.ghz R x y) = C.ghz R x y := L.run_ghz _ W _ _
  have fix : run m (q b ⊠ q h) = q b ⊠ q h := by
    unfold m q
    rw [run_par, run_id, fixG]
  unfold q at *
  rw [this, run_seq, run_seq, run_par, fixG, fixG, ← fix, ← (isometry_run _).map_chord,
      L.hale W a l r _ le_rfl]
  unfold m
  rw [run_par, run_id, fixG, coe_halfTime]
  ring_nf
  rfl

include hs ht

lemma portion_mid :
    let l := level S T
    let x := C.flag (X.safe C.mood) a
    chord (portion X a s t C false) (portion X a s t C true) halfTime =
      x (l 0) (l 1) ⊠ x (l 3) (l 2) := by
  dsimp only
  have mono : Monotone (level S T) := fun _ _ e =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right e (abs_nonneg _))
  unfold portion bend
  simp only [eval_warm X hs ht, Bool.cond_true, Bool.cond_false]
  rw [← perm_idG, run_id, C.flag_of_le _ a (mono zero_le_one),
      plus X a L W (mono (by norm_num)) (mono (by norm_num))]
  unfold level
  ring_nf

lemma kept_mid :
    let x := C.flag (X.safe C.mood) a
    run (flipG X s t) (chord (portion X a s t C false) (portion X a s t C true) halfTime) =
      x S T ⊠ x (mateB S T) (mateT S T) := by
  dsimp only
  rw [portion_mid X a hs ht L W]
  let P := X.safe C.mood ◇ X.safe C.mood
  rcases Ultrafilter.eventually_or.mp
    (show ∀ᶠ i in C.U, s i ≤ t i ∨ t i < s i from .of_forall fun _ => le_or_gt ..) with g | g
  · have l := le_of_tendsto_of_tendsto hs ht g
    unfold flipG
    rw [AdmissibleGate.run_perm_congr (X := P) (Y := P)
      (e := flipPair X s t) (e' := fun _ => Equiv.refl _) (g.mono fun _ hi => ite_eq_left hi),
      ← perm_idG, run_id]
    unfold level mateB mateT
    rw [min_eq_left (by linarith only [l]), abs_of_nonneg (sub_nonneg.mpr l)]
    ring_nf
  · have l := le_of_tendsto_of_tendsto ht hs (g.mono fun _ hi => hi.le)
    unfold flipG
    rw [AdmissibleGate.run_perm_congr (X := P) (Y := P)
      (e := flipPair X s t) (e' := fun _ => prodComm ..)
      (g.mono fun _ hi => ite_eq_right hi.not_ge), ← perm_swapG, run_swap]
    unfold level mateB mateT
    rw [min_eq_right (by linarith only [l]), abs_of_nonpos (sub_nonpos.mpr l)]
    ring_nf

theorem hot_mid :
    (LocalMidpoint.hot X a s t).bite.Holds (C.flag (X.safe C.mood) a S T) := by
  simp only [PairedExpression.Holds, LocalMidpoint.hot, Cable.eval, hs.limUnder_eq, ht.limUnder_eq]
  rw [← (isometry_run _).map_chord]
  exact kept_mid X a hs ht L W

end Hot

theorem pieces : Pieces C where
  local_pair X a _ _ _ _ hs ht L W :=
    ⟨portion_mid X a hs ht L W, kept_mid X a hs ht L W, eval_warm X hs ht⟩

variable {d : EvaluationScale ι} {m n : ℕ}

/-- Room for auxiliaries. -/
structure Fit (d : EvaluationScale ι) (X : Reg ι) (m : ℕ) (B : Reg ι) : Prop where
  crew : d.crew m B
  div : DivPow B X
  powered : Powered d.L B

omit [OperatorBounds] in
lemma Fit.mono (h : Fit d X m A) (l : m ≤ n) : Fit d X n A :=
  ⟨h.crew.more l, h.div, h.powered⟩

omit [OperatorBounds] in
lemma Fit.enlarge (h : Fit d X m A) (j : DivPow X Y) : Fit d Y m A :=
  ⟨h.crew, h.div.trans j, h.powered⟩

omit [OperatorBounds] in
lemma Fit.tensor (h : Fit d X m A) (k : Fit d X n B) :
    Fit d X (m+n+2) (A ◇ₛ B) :=
  ⟨(h.crew.pair k.crew).more (Nat.le_add_right ..), h.div.prod k.div, joinPow h.powered k.powered⟩

variable {G : Reg ι → Type}

/-- As in Station and its pack law. -/
def Price (d : EvaluationScale ι) (m : ℕ)
    (x : ∀ C : PriceSystem ι, Hall C (A.safe C.mood)) : Prop :=
  ∃ r : Ultrafilter ι → ℝ, ∀ C : PriceSystem ι,
    d.Trial C → Meter (x C) (r C.U) (m*d.R)

namespace Price

variable {x : ∀ C : PriceSystem ι, Hall C (A.safe C.mood)}
variable {y : ∀ C : PriceSystem ι, Hall C (B.safe C.mood)}

lemma mono (p : Price d m x) (l : m ≤ n) : Price d n x :=
  Exists.imp (fun _ e _ T => (e _ T).mono (d.pay_mono l)) p

lemma pack (p : Price d m x) (q : Price d n y) :
    Price d (m+n+2) (A := A ◇ₛ B) (fun C => x C ⊠ y C) := by
  obtain ⟨r,a⟩ := p
  obtain ⟨s,b⟩ := q
  refine ⟨r+s, fun _ T => ((a _ T).pack (b _ T)).mono ?_⟩
  rw [← add_mul, ← Nat.cast_add]
  exact d.pay_mono (Nat.le_add_right ..)

lemma origin (A : Reg ι) :
    Price d m (A := A) (fun C => hallO C _) :=
  ⟨fun _ => 0, fun _ _ =>
    (Meter.base _).mono (mul_nonneg (Nat.cast_nonneg _) d.hR.le)⟩

end Price

/-- Endpoint and layout audit. -/
structure Done (d : EvaluationScale ι) (m : ℕ) (x : Seed G X)
    (h : PairedExpression X A) : Prop where
  stage (v : Bool) : d.Stage m (h.cable v)
  price : Price d m h.spectator
  mid {C : PriceSystem ι} : d.Trial C → ∀ τ, h.Holds (x.eval C τ)

structure SpectatorBounds (d : EvaluationScale ι) (m : ℕ) (f : SideExpression B) : Prop where
  stage (v : Bool) : d.Stage m (f.cable v)
  price : Price d m f.spectator
  mid {C : PriceSystem ι} : d.Trial C → f.Holds C

lemma SpectatorBounds.origin (c : d.crew m B) : SpectatorBounds d m (.origin B) :=
  ⟨fun _ => .O c, .origin B, fun _ => .origin ..⟩

variable {x : Seed G X} {y : Seed G Y} {h : PairedExpression X A} {f : SideExpression B}

lemma Done.mono (p : Done d m x h) (l : m ≤ n) :
    Done d n x h :=
  ⟨fun v => (p.stage v).mono l, p.price.mono l, p.mid⟩

lemma Done.tensor {k : PairedExpression Y B}
    (p : Done d m x h) (q : Done d n y k) :
    Done d (m+n+2) (x.tensor y) (h.tensor k) where
  stage v := ((p.stage v).tensor (q.stage v)).perm _
  price := p.price.pack q.price
  mid T τ := by
    rw [Seed.eval]
    exact (p.mid T τ).tensor (q.mid T τ)

lemma Done.rename (e : ∀ i, X i ≃ Y i) (p : Done d m x h) :
    Done d (m+1) (x.perm e) (h.rename e) where
  stage v := (p.stage v).perm _
  price := p.price.mono (Nat.le_succ _)
  mid T τ := by rw [Seed.eval]; exact (p.mid T τ).rename _

lemma Done.append (p : Done d m x h) (q : SpectatorBounds d n f) :
    Done d (m+n+2) x (h.append f) :=
  ⟨fun v => ((p.stage v).tensor (q.stage v)).perm _,
    p.price.pack q.price, fun T τ => (p.mid T τ).append (q.mid T)⟩

lemma Done.prepend (p : SpectatorBounds d m f) (q : Done d n x h) :
    Done d (m+n+2) x (h.prepend f) :=
  ⟨fun v => ((p.stage v).tensor (q.stage v)).perm _,
    p.price.pack q.price, fun T τ => (q.mid T τ).prepend (p.mid T)⟩

structure Made (d : EvaluationScale ι) (m : ℕ) (x : Seed G X) (w : LocalMidpoint X) : Prop where
  fit : Fit d X m w.B
  done : Done d m x w.bite

namespace Made

variable {w : LocalMidpoint X} {z : LocalMidpoint Y}

lemma mono (p : Made d m x w) (l : m ≤ n) : Made d n x w :=
  ⟨p.fit.mono l, p.done.mono l⟩

lemma rephrase (p : Made d m x w) {u : Seed G X}
    (e : ∀ C : PriceSystem ι, d.Trial C → ∀ τ, x.eval C τ = u.eval C τ) :
    Made d m u w :=
  ⟨p.fit, ⟨p.done.stage, p.done.price, fun T τ => e _ T τ ▸ p.done.mid T τ⟩⟩

lemma tensor (p : Made d m x w) (q : Made d n y z) :
    Made d (m+n+2) (x.tensor y) (w.tensor z) :=
  ⟨(p.fit.enlarge .fst).tensor (q.fit.enlarge .snd), p.done.tensor q.done⟩

lemma rename (e : ∀ i, X i ≃ Y i) (p : Made d m x w) :
    Made d (m+1) (x.perm e) (w.rename e) :=
  ⟨(p.fit.enlarge (.equiv e)).mono (Nat.le_succ _), p.done.rename e⟩

omit [OperatorBounds] in
private lemma tiny_card (i : ι) : Fintype.card (tiny ι i) = 1 :=
  Fintype.card_unit

lemma cold (c : d.crew n X) :
    Made d n (Seed.O X : Seed G X) (LocalMidpoint.cold X) := by
  have hc : d.crew 0 (tiny ι) := .of_forall fun i => by simp [tiny_card]
  refine ⟨⟨hc.more (Nat.zero_le n),
      .of_dvd fun i => by simp [LocalMidpoint.cold, tiny_card],
      fun i => ⟨0, by simp [LocalMidpoint.cold, tiny_card]⟩⟩,
    fun _ => .O (c.pair hc), .origin _, ?_⟩
  intro C _ _
  simp only [PairedExpression.Holds, Seed.eval, LocalMidpoint.cold, Cable.eval, chord_same]
  exact Hall.hallO_pair ..

open EvaluationScale

def zap (n : ℕ) := max (16*n + 16*n + 1 + 1 + 1) (heat (16*n))

omit [OperatorBounds] in
lemma le_flagBudget (n : ℕ) : n ≤ zap n := by unfold zap; omega

omit [OperatorBounds] in
lemma range {u v : ℝ} (e : |u| ≤ n*d.k) (f : |v| ≤ n*d.k) :
    let R := ((16*n:ℕ):ℝ) * d.k
    |mateB u v| ≤ R ∧ |mateT u v| ≤ R ∧ ∀ j : ℝ, 0 ≤ j → j ≤ 4 → |level u v j| ≤ R := by
  dsimp only
  push_cast
  let z := n*d.k
  have b : |min u (mateB u v)| ≤ 7*z ∧ |mateB u v| ≤ 7*z ∧ |mateT u v| ≤ 7*z := by
    rw [abs_le, abs_le, abs_le, le_min_iff]
    unfold mateB mateT z
    constructor
    · constructor
      · constructor <;> linarith [abs_le.mp e, abs_le.mp f]
      · exact (min_le_left ..).trans (by linarith [abs_le.mp e])
    constructor <;> constructor <;> linarith [abs_le.mp e, abs_le.mp f]
  have g : 7*z ≤ 16*n*d.k := by unfold z; linarith [abs_le.mp e]
  refine ⟨b.2.1.trans g, b.2.2.trans g, fun j j₀ j₄ => ?_⟩
  have k := mul_le_mul j₄ ((abs_sub _ _).trans (add_le_add f e))
    (abs_nonneg _) (by norm_num)
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (mul_nonneg j₀ (abs_nonneg _))]
  refine (add_le_add b.1 k).trans ?_
  unfold z; linarith [abs_le.mp e]

lemma hot (r : d.crew n X) (p : Powered d.L X)
    (a : ∀ i, AddCommGroup (X i)) {s t : ι → ℝ}
    (e : ∀ i, |s i| ≤ n*d.k) (f : ∀ i, |t i| ≤ n*d.k) :
    Made d (zap n) (Seed.flag X a s t : Seed G X) (LocalMidpoint.hot X a s t) := by
  have wide := r.more (by omega : n ≤ 16*n)
  refine ⟨⟨r.more (le_flagBudget n), .refl _, p⟩, ?_, ?_, ?_⟩
  · intro v
    have g : d.Stage (16*n + 16*n + 1) (warm X s t v) := by
      rw [warm]
      apply Stage.tensor
      · exact ⟨wide, ⟨p, fun i => (range (e i) (f i)).2.2 0 (by norm_num) (by norm_num)⟩, Nat.zero_le _⟩
      · exact ⟨wide, ⟨p, fun i => (range (e i) (f i)).2.2 (cond v 2 4)
          (by cases v <;> norm_num) (by cases v <;> norm_num)⟩, Nat.zero_le _⟩
    exact ((g.perm (Y := X ◇ₛ X) _).perm _).mono (le_max_left ..)
  · refine ⟨fun U =>
      let u := limUnder U s
      let v := limUnder U t
      d.flagCost X U (mateB u v) (mateT u v), ?_⟩
    intro C T
    have l := range (lim_score (U := C.U) (.of_forall e)) (lim_score (U := C.U) (.of_forall f))
    exact (T.meter_flag wide p a l.1 l.2.1).mono (d.pay_mono (le_max_right ..))
  · intro C T τ
    rw [Seed.eval]
    exact hot_mid X a (tendsto_score (.of_forall e)) (tendsto_score (.of_forall f))
      T.flagTemplateLaws (r.warm T p)

lemma unsigned (r : d.crew n X) (p : Powered d.L X) {s t : ι → ℝ}
    (e : ∀ i, |s i| ≤ n*d.k) (f : ∀ i, |t i| ≤ n*d.k) :
    Made d (zap n) (Seed.ghz X s t : Seed G X)
      (LocalMidpoint.hot X (fun _ => codeAdd d.L _) s (fun i => max (s i) (t i))) := by
  refine (hot r p _ e ?_).rephrase ?_
  · intro i
    rcases max_choice (s i) (t i) with l | l <;> rw [l]
    · exact e _
    · exact f _
  · intro C _ _
    have g := ((tendsto_score (U := C.U) (.of_forall e)).max (tendsto_score (.of_forall f))).limUnder_eq
    rw [Seed.eval, Seed.eval, g, C.flag_of_le _ _ (le_max_left ..), C.ghz_max]

end Made

def reserve (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => reserve a n + reserve a n + 2

omit [OperatorBounds] in
lemma le_reserve (a l : ℕ) : a ≤ reserve a l := by
  induction l <;> rw [reserve]
  omega

open Made

theorem made (c : d.crew n X) (h : x.Stock) (f : x.Format d.L (n*d.k))
    (l : x.depth ≤ m) :
    Made d (reserve (zap n) m) x (wafer d.L x) := by
  induction h generalizing m with
  | O => exact (cold c).mono ((le_flagBudget _).trans (le_reserve ..))
  | flag => exact (hot c f.1 _ f.2.1 f.2.2).mono (le_reserve ..)
  | ghz => exact (unsigned c f.1 f.2.1 f.2.2).mono (le_reserve ..)
  | tensor _ _ i j =>
    rw [Seed.depth] at l
    obtain _|m := m
    · omega
    exact (i c.fst f.1 (by omega)).tensor (j c.snd f.2 (by omega))
  | perm e _ i =>
    rw [Seed.depth] at l
    cases m with
    | zero => omega
    | succ m =>
      have j := i (m := m) (c.perm (fun k => (e k).symm)) f (by omega)
      exact (j.rename e).mono (by rw [reserve]; omega)

end OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula
