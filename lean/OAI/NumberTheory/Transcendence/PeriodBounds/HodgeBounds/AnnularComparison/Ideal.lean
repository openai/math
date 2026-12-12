module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Probe
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Pages
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Step
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Shannon

/-!
# Ideal experiments, quantitative lower bounds

*Arithmetic estimates* Appendix H. Claim interface.
One or two sectors on the auxiliary mode register.
Cold and hot baseline displacement in the tangent cone; cold shear rectangle
lower bound via upper digits.
All distances in cloud units.
`n` is log2 of replica count; `F.k` is the large parameter k;
`uMac`, `uSig` for units.
`I` indexes the matching real wires; `A` extra main labels.
`K` band for matching main/external wires; `c` threshold.
Always **label** action; column convention.
See `Pages` (`Made`, `Ready`).

Related: prior PeriodRelations Swap. Credits to manuscripts and earlier developments,
especially D, Entropic, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Equiv Real Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- One-site main entropy quantity: conditional entropy in nats,
permutation acting on the second observation as a left action on labels.
(So the new value at label x is the old one at g⁻¹x.) -/
def entropyCost [Digit] {X Z : Type} [Alphabet X] (f : X → Z) (g : Perm X) : ℝ :=
  (unif X).CE (fun x => f (g.symm x)) f

section
variable [Digit] {X Z : Type} [Alphabet X] (f : X → Z) (g : Perm X)

lemma entropyCost_eq :
    entropyCost f g = shannon (fun x => (f (g.symm x), f x)) - shannon f := rfl

lemma entropyCost_nonneg : 0 ≤ entropyCost f g := by
  rw [entropyCost_eq, sub_nonneg]
  exact shannon_mono fun _ _ h => congr_arg Prod.snd h

lemma entropyCost_le : entropyCost f g ≤ shannon f := by
  have h := shannon_pair_le (fun x => f (g.symm x)) f
  rw [entropyCost_eq]
  rw [shannon_equiv] at h
  linarith

lemma entropyCost_inv : entropyCost f g⁻¹ = entropyCost f g := by
  rw [entropyCost_eq, entropyCost_eq,
    ← shannon_equiv g.symm (fun x => (f ((g⁻¹).symm x), f x))]
  apply congrArg (· - shannon f)
  rw [show (g⁻¹).symm = g from rfl]
  simp only [apply_symm_apply]
  apply shannon_eq
  · exact fun _ _ h => congr_arg Prod.swap h
  · exact fun _ _ h => congr_arg Prod.swap h

lemma entropyCost_forward :
    entropyCost f g = (unif X).CE (fun x => f (g x)) f :=
  (entropyCost_inv f g).symm

lemma entropyCost_equiv {Y : Type} [Alphabet Y] (e : Y ≃ X) :
    entropyCost (fun y => f (e y)) (e.trans (g.trans e.symm)) = entropyCost f g := by
  rw [entropyCost_eq, entropyCost_eq]
  simp only [symm_trans_apply, symm_symm, apply_symm_apply]
  rw [← shannon_equiv e (fun x => (f (g.symm x), f x)), shannon_equiv e f]

end

/-- RHS of (H2) before taking the limit. -/
def entropyGain [Digit] {X Z : Type} [Alphabet X]
    (k : ℝ) (f : X → Z) (g : Perm X) : ℝ :=
  2 * entropyCost f g / log k

section
variable [Digit] {X Z : Type} [Alphabet X] {k : ℝ}

lemma entropyGain_nonneg (hk : 1 ≤ k) (f : X → Z) (g : Perm X) :
    0 ≤ entropyGain k f g :=
  div_nonneg (mul_nonneg (by norm_num) (entropyCost_nonneg f g)) (log_nonneg hk)

lemma entropyGain_le (hk : 1 ≤ k) (f : X → Z) (g : Perm X) :
    entropyGain k f g ≤ 2 * width X / log k :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((entropyCost_le f g).trans (shannon_le_width f)) (by norm_num))
    (log_nonneg hk)

end

/-- Constant for error estimates, in terms of number d of matching wires
and integral bounds N on matrices. -/
def idealConst (d N : ℕ) : ℝ :=
  4 * √(d * (4 * (N : ℝ) * d + N + 8))

/-- Error **in signal units**, i.e. error relative to uSig at amplitude v. -/
def idealFrac (d N : ℕ) (k : ℝ) : ℝ :=
  idealConst d N / √(log k)

/-- Error **in cloud units**, maximum amplitude v. -/
def idealErr (d N : ℕ) (k : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  idealFrac d N k * uSig k n v

lemma idealConst_nonneg (d N : ℕ) : 0 ≤ idealConst d N := by
  unfold idealConst
  positivity

lemma idealConst_mono {d D n N : ℕ} (hd : d ≤ D) (hn : n ≤ N) :
    idealConst d n ≤ idealConst D N := by
  unfold idealConst
  gcongr

lemma idealFrac_nonneg (d N : ℕ) (k : ℝ) : 0 ≤ idealFrac d N k :=
  div_nonneg (idealConst_nonneg ..) (sqrt_nonneg _)

lemma idealFrac_mono {d D n N : ℕ} (hd : d ≤ D) (hn : n ≤ N) (k : ℝ) :
    idealFrac d n k ≤ idealFrac D N k :=
  div_le_div_of_nonneg_right (idealConst_mono hd hn) (sqrt_nonneg _)

/-- Uniform through repetitions and data at fixed k. -/
lemma tendsto_idealFrac (d N : ℕ) :
    Tendsto (idealFrac d N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_log_atTop)

lemma idealErr_nonneg {k v : ℝ} (hk : 1 < k) (hv : 0 ≤ v) (d N n : ℕ) :
    0 ≤ idealErr d N k n v :=
  mul_nonneg (idealFrac_nonneg ..) (mul_nonneg hv (uMac_pos hk _).le)

lemma idealErr_eq (d N : ℕ) (k : ℝ) (n : ℕ) (v : ℝ) :
    idealErr d N k n v = (v * idealFrac d N k) * uMac k n := by
  unfold idealErr uSig
  ring

lemma idealErr_mul (d N : ℕ) (k : ℝ) (n : ℕ) (t v : ℝ) :
    idealErr d N k n (t * v) = t * idealErr d N k n v := by
  rw [idealErr_eq, idealErr_eq]
  ring

section Paint

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- One permutation, or two perms on two equal sectors. Each one applied
sitewise; each satisfying hypothesis ok (e.g. block condition). -/
def Paint (F : ThermalInput) (n : ℕ) (S : Safe F.C.mood)
    (p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i))
    (ok : Perm (X × Y) → Prop) : Prop :=
  (∃ σ, ok σ ∧ ∀ i, p i = (pageBoth (pageLen F.B n) σ i).prodCongr (.refl _)) ∨
  (∃ σ : Bool → Perm (X × Y), (∀ b, ok (σ b)) ∧
    ∃ (D : F.ι → Type) (e : ∀ i, S i ≃ Bool × D i),
      ∀ i, p i = pagePanel (pageLen F.B n) (fun s => σ (e i s).1) i)

variable {F : ThermalInput} {n : ℕ} {S : Safe F.C.mood}
  {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
  {ok : Perm (X × Y) → Prop}

lemma Paint.mono {ok' : Perm (X × Y) → Prop}
    (h : Paint F n S p ok) (k : ∀ σ, ok σ → ok' σ) :
    Paint F n S p ok' := by
  rcases h with ⟨σ, hs, e⟩ | ⟨σ, hs, e⟩
  · exact .inl ⟨σ, k _ hs, e⟩
  · exact .inr ⟨σ, fun b => k _ (hs b), e⟩

/-- Common case when S i definally Bool × D i: provide D. -/
lemma paint_sector (n : ℕ) (D : Safe F.C.mood)
    (σ : Bool → Perm (X × Y)) (h : ∀ b, ok (σ b)) :
    Paint F n (Safe.const _ Bool ◇ D)
      (fun i => pageSector (pageLen F.B n) (D i) σ i) ok :=
  .inr ⟨σ, h, D, fun _ => .refl _, fun _ => pageSector_eq_panel ..⟩

end Paint

section Labels

variable [Digit] {I X Y A : Type} [Fintype I]

/-- The main observation of (H2). Upper digits in the chosen matching
wires; reads nothing of A. -/
def mainObs (K : Region) (m : X ≃ (I → Word K) × A) (c : ℤ)
    (x : X) : I → Word (K.high c) :=
  (K.chop I c (m x).1).2

/-- External digit layout. -/
abbrev cutExt (K : Region) (e : Y ≃ (I → Word K)) (c : ℤ) :=
  e.trans (K.chop I c)

end Labels

/-- Anchor at amplitude v, hot or cold. -/
def anchor [OperatorBounds] (F : ThermalInput) (X : Safe F.C.mood) (hot : Bool) (v : ℝ) :
    Hall F.C X :=
  cond hot (F.C.ghz X 0 (F.k * v)) (hallO F.C X)

lemma anchor_false [OperatorBounds] (F : ThermalInput) (X : Safe F.C.mood) (v : ℝ) :
    anchor F X false v = hallO F.C X := rfl

lemma anchor_true [OperatorBounds] (F : ThermalInput) (X : Safe F.C.mood) (v : ℝ) :
    anchor F X true v = F.C.ghz X 0 (F.k * v) := rfl

namespace Rect

/-- `tanDistance`, independently specified ideal operator
in the two occurrences. -/
def tanCross [OperatorBounds] {ι : Type} {C : PriceSystem ι} {M E S : Safe C.mood}
    (p q : ∀ i, Perm (ax M E S i)) (g : ∀ i, Perm (M i))
    (bm : Hall C M) (x xh xj : Hall C E) (s : Hall C S) : ℝ :=
  tangent (hallO C (page M E S))
    (output (.perm p) g bm x xh xj s false)
    (output (.perm q) g bm x xh xj s true)

end Rect

open scoped Alphabet

/-- Quantitative ideal experiment claims, at every k > 1.
No asymptotic restrictions, no fixed threshold,
sector modes allowed with independent signs. See `Paint`.

Assume cloud satisfying template theorem (`FlagTemplateLaws`). -/
class Ideals : Prop extends OperatorBounds where
  /-- Single external system. Ideal tangent displacement lower bound.
  For hot, use u=0. -/
  lowerShift [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I]
    [Alphabet X] [Alphabet Y] {F : ThermalInput} (hl : FlagTests.FlagTemplateLaws F.C)
    (hk : 1 < F.k)
    {K : Region} {m : X ≃ (I → Word K) × A} {e : Y ≃ (I → Word K)}
    {n : ℕ} {S : Safe F.C.mood}
    {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {N : ℕ} {hot : Bool}
    (hp : Paint F n S p (fun σ => Made hot K m e σ N))
    (c : ℤ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : hot = true → u = 0) :
    let x := F.stepRead n (cutExt K e c) u v
    let bm := anchor F (F.page n X) hot v
    let be := anchor F (F.page n Y) hot v
    √2 * dist be x ≤ Rect.tanShift p bm x (hallO F.C S)
        + idealErr (Nat.card I) N F.k n v

  /-- Two external systems. Ideal tangent rectangle lower bound. -/
  cross [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I]
    [Alphabet X] [Alphabet Y] {F : ThermalInput} (hl : FlagTests.FlagTemplateLaws F.C)
    (hk : 1 < F.k)
    {K : Region} {m : X ≃ (I → Word K) × A} {e : Y ≃ (I → Word K)}
    {n : ℕ} {S : Safe F.C.mood}
    {p q : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {N : ℕ}
    (hp : Paint F n S p (fun σ => Ready K m e σ N))
    (hq : Paint F n S q (fun σ => Ready K m e σ N))
    (c : ℤ) {v H J : ℝ} (hv : 0 ≤ v) (hH : 2 ≤ H) (hJ : 2 ≤ J) (g : Perm X) :
    let x := F.stepRead n (cutExt K e c) 0 v
    let xh := F.stepRead n (cutExt K e c) 0 (H * v)
    let xj := F.stepRead n (cutExt K e c) 0 (J * v)
    let a := dist (hallO F.C (F.page n Y)) x
    √((H ^ 2 + J ^ 2) * a ^ 2
        + entropyGain F.k (mainObs K m c) g * uSig F.k n v ^ 2) ≤
      Rect.tanCross p q (rowMap (pageLen F.B n) g)
        (hallO F.C (F.page n X)) x xh xj (hallO F.C S)
        + Rect.blur a (idealErr (Nat.card I) N F.k n v)

lemma Ideals.lowerDist [Ideals] [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I]
    [Alphabet X] [Alphabet Y] {F : ThermalInput} (hl : FlagTests.FlagTemplateLaws F.C)
    (hk : 1 < F.k)
    {K : Region} {m : X ≃ (I → Word K) × A} {e : Y ≃ (I → Word K)}
    {n : ℕ} {S : Safe F.C.mood}
    {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {N : ℕ}
    (hp : Paint F n S p (fun σ => Ready K m e σ N))
    (c : ℤ) {v H J : ℝ} (hv : 0 ≤ v) (hH : 2 ≤ H) (hJ : 2 ≤ J) (g : Perm X) :
    let x := F.stepRead n (cutExt K e c) 0 v
    let xh := F.stepRead n (cutExt K e c) 0 (H * v)
    let xj := F.stepRead n (cutExt K e c) 0 (J * v)
    let a := dist (hallO F.C (F.page n Y)) x
    √((H ^ 2 + J ^ 2) * a ^ 2
        + entropyGain F.k (mainObs K m c) g * uSig F.k n v ^ 2) ≤
      Rect.tanDistance p (rowMap (pageLen F.B n) g)
        (hallO F.C (F.page n X)) x xh xj (hallO F.C S)
        + Rect.blur a (idealErr (Nat.card I) N F.k n v) :=
  Ideals.cross hl hk hp hp c hv hH hJ g

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
