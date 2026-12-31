module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Pulse
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Trial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
import OAI.NumberTheory.Langlands.Panel.PanelRelabel

/-!
# From incidence to trial

Data to be produced by the arithmetic argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands SetTheory.Langlands

open Real Word Incidence Incidence.Packets Packets.Smooth Panel RankMotion
open scoped Ac

local notation "G" => AbsGal ℚ
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows G K)
variable {H M Z : Type} [Fintype H] [AddCommGroup M] [Finite Z] [AddCommGroup Z] {a b n k : ℕ}
variable {L₀ L : GField} {l : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {η μ T r A B d ε : ℝ}

abbrev Rod (n : ℕ) := R.ι → Word K n

def strike : Rod R n →+ Row R n where
  toFun θ :=
    { toFun y := θ ⬝ᵥ y ()
      map_zero' := by simp
      map_add' _ _ := dotProduct_add .. }
  map_zero' := by ext; exact zero_dotProduct _
  map_add' _ _ := by ext; exact add_dotProduct ..

def lift (p : Pins L) (i : p.I) : G :=
  (L.surjective_proj (p.label i)).choose

lemma proj_lift (p : Pins L) (i) : L.proj (lift p i) = p.label i :=
  (L.surjective_proj _).choose_spec

structure Plates {ι : Type} [Fintype ι] (f : G → ι → K) (L₀ : GField) (q : ℕ) where
  label : ι → L₀.G
  base : ι → ι → K
  approx : ApproxBasis base q
  nearby (i g) : L₀.proj g = label i → dist (f g) (base i) ≤ (((resChar K).val : ℝ) ^ (q+1))⁻¹

structure Press (L₀ : GField) (χ : G → H → K) (q : ℕ) where
  lc : Plates (fun g => Sum.elim (R.col g) (χ g)) L₀ q
  hc : Plates R.row L₀ q

structure Ticket (η T : ℝ) (a b n q k : ℕ) (r A B d ε : ℝ)
    (H M Z : Type) [Fintype H] : Prop where
  ha : a ≤ n
  hb : b ≤ n
  cross : ∃ C, 0 ≤ C ∧ Tile.Cross.{0} C ∧ r * (laneFee c R C a n + goodFee c 0) ≤ ε
  rate : r ≤ ε
  basis : r*q ≤ ε
  fee : |r * (a*bps K) - d| ≤ ε
  mark : Fintype.card (R.ι ⊕ H) * |r * (a*bps K) - d| ≤ ε
  cap : r * log (Nat.card (Total R H Z a n)) ≤ A
  budget : r * (width R b + (log (Nat.card Z) - log (Nat.card M))) ≤ B
  one : 1 ≤ k
  toll : r * (10 * log k) ≤ ε
  rapid : rapid T ≤ ε
  sharp : sharp η T ≤ ε

variable (K) in
structure Pen (a n : ℕ) (M Z : Type) [AddCommGroup M] [AddCommGroup Z] where
  eye : Expose Z M
  F : Word K n → Z
  τ : ℝ → Word K a → Z
  σ : ℝ → Word K a → Z

section Any
variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable (P : Packet l bad η μ T X)

def pin (i : Idx P.low) := lift (P.low i.1).toPins i.2

def offset (i : Idx P.low) := (P.low i.1).slope i.2 - P.c

/-- Near and far requirements on a pen. -/
structure Near (b k : ℕ) (χ : G → H → K) (p : Pen K a n M Z) : Prop where
  adds : FewAdd k p.F
  blind (s m) : p.eye.tap (p.τ s m) = 0
  passes (j : L₀.G) (h : (P.high j).I) : ∃ f : Z → U K H a, ∀ (i : Idx P.low) (q),
    Link bad T (P.low i.1).toPins (P.high j).toPins i.2 h q →
    CheapWord c (red n (R.coeff (lift (P.high j).toPins h * (pin P i)⁻¹))) 0 (((b:ℝ)-a)*log c.base) ∧
    Decodes k f (p.σ (offset P i)) (redVec a (χ (pin P i)))

structure Far (ha : a ≤ n) (k : ℕ) (ε : ℝ) (p : Pen K a n M Z) where
  start : FinLaw (Idx P.low → Rod R n)
  stop : FinLaw (Idx P.low → Rod R n)
  t : ℝ
  tiny : t ≤ ε
  close : Close t P.obs start stop
  before : ∀ s ∈ start.support, ∀ i, Delivered c R p.F (strike R (s i)) ha (pin P i)
    (p.τ (offset P i)) (p.τ (offset P i)) k
  after : ∀ s ∈ stop.support, ∀ i, Delivered c R p.F (strike R (s i)) ha (pin P i)
    (p.τ (offset P i)) (p.σ (offset P i)) k

end Any

omit [Fintype H] [Finite Z] in
lemma decodes_zero {k : ℕ} (hk : 1 ≤ k) (σ : Word K a → Z) :
    Decodes k 0 σ (0 : U K H a) := by
  constructor
  · exact (FewAdd.one (by simp)).weaken hk
  · simpa using (Few.const (0 : U K H a) (X:= Word K a)).weaken hk

variable {c R} {q : ℕ} {χ : G → H → K}
variable {N : Normal (Total R H Z a n) r} {P : Packet l bad η μ T N.X}

theorem trial [BookAPI] (tick : Ticket c R η T a b n q k r A B d ε H M Z)
    (plate : Press R L₀ χ q) (p : Pen K a n M Z)
    (sp : N.panel.Sparse) (near : Near c R P b k χ p)
    (far : Far c R P tick.ha k ε p) :
    Nonempty (Trial K (R.ι ⊕ H) R.ι d B A ε) := by
  let i₀ := plate.lc.label
  let j₀ := plate.hc.label
  let ll (i) : Rail N.X := ⟨_, (P.low (i₀ i)).lay⟩
  let hh (j) : Rail N.X := ⟨_, (P.high (j₀ j)).lay⟩
  let pinL (i) : (ll i).ι ↪ Idx P.low := ⟨fun x => ⟨i₀ i, x⟩, by intro x y e; simpa using e⟩
  let h (j) : (hh j).ι → G := lift (P.high (j₀ j)).toPins
  let g i x := pin P (pinL i x)
  let s i x := offset P (pinL i x)
  let dft i x := redVec a (χ (g i x))
  let span i j := P.pair (i₀ i) (j₀ j)
  choose f hf using near.passes
  have edge i j x y (hy : 0 < rk ((span i j).lay.split.block (x, y))) :=
    hf (j₀ j) y (pinL i x) _ ((span i j).link (x, y) hy)
  have rate : 0 ≤ N.panel.rate := N.panel.rate_nonneg
  let mov : Motion (Total R H Z a n) ε ll :=
    { ι := Idx P.low
      «G» := Rod R n
      σ := fun θ => pulse R p.F (strike R θ)
      v := P.obs
      μ := far.start
      ν := far.stop
      t := far.t
      small := far.tiny
      close := far.close
      slot := pinL
      rep i := P.represents _
      kick := fun i x θ => lamp c R p.F (strike R θ) tick.ha (g i x) (p.τ (s i x))
      shift := by intros; rw [map_add, lamp_add] }
  have bound i x θ σ δ (f : Z → U K H a)
      (hy : Decodes k f σ δ)
      (z : Delivered c R p.F (strike R θ) tick.ha (g i x) (p.τ (s i x)) σ k) :
      N.panel.rate * (((mov.kick i x θ).comap (turn R f)).toll
        ((low c R tick.ha (g i x) δ σ).prod ⊥)) ≤ ε :=
    (mul_le_mul_of_nonneg_left (toll_bound c R _ _ _ _ _ near.adds hy z) rate).trans
      (by rw [N.rate_eq]; exact tick.toll)
  have tie : N.panel.left.rate * q ≤ ε := by rw [rate_left, N.rate_eq]; exact tick.basis
  refine ⟨{
    Ω := Active R H Z a n
    Ξ := Word K n
    p := N.toBundle
    norm := N.len_X
    rate := N.rate_eq.trans_le tick.rate
    cap := by rw [N.rate_eq]; exact tick.cap
    sparse := sp
    low := ll
    high := hh
    cleanLow i := (P.defect_low _).trans tick.sharp
    cleanHigh j := (P.defect_high _).trans tick.rapid
    edge := fun i j =>
      ⟨_, (span i j).defect.trans tick.rapid, (span i j).left.mono tick.rapid,
        (span i j).right.mono tick.rapid⟩
    motion := mov
    x := fun i x => low c R tick.ha (g i x) 0 (p.τ (s i x))
    y := fun i x => low c R tick.ha (g i x) (dft i x) (p.σ (s i x))
    nearBefore := fun j => ⟨fun _ => turn R 0, fun _ h i x _ _ =>
      bound i x _ _ _ _ (decodes_zero tick.one _) (far.before _ h _)⟩
    nearAfter := fun j => ⟨fun y => turn R (f (j₀ j) y), fun _ h i x y hy =>
      bound i x _ _ _ _ (edge i j x y hy).2 (far.after _ h _)⟩
    feeBefore := by intros; rw [low_energy, N.rate_eq]; exact tick.fee
    feeAfter := by intros; rw [low_energy, N.rate_eq]; exact tick.fee
    u := fun j y => high c R tick.hb (h j y)
    z := watch R p.eye
    guard := fun i x => watch_le c R _ _ _ _ (near.blind _)
    cross := ?_
    aux := (auxiliary c R tick.hb).negPoint
    hole := hole c R p.eye tick.hb
    bounded := neg_bound _
    budget := by rw [budget, N.rate_eq]; exact tick.budget
    balance := fun _ => balance ..
    source := ⟨_, longStripe c R tick.hb, _, fun j y => R.row (h j y), tie,
      ⟨_, plate.hc.approx, fun j y => plate.hc.nearby j (h j y) ?_⟩,
      fun _ _ _ => long_add .., fun _ => long_offset ..⟩
    dest := (shortStripe R tick.ha).full
    mark := ?_
    target := ⟨_, shortStripe R tick.ha, _,
      fun i x => Sum.elim (R.col (g i x)) (χ (g i x)), tie,
      ⟨_, plate.lc.approx, fun i x => plate.lc.nearby i (g i x) ?_⟩, ?_, ?_⟩
  }⟩
  · intro i j x y hy X
    obtain ⟨C, hC, cr, fee⟩ := tick.cross
    refine le_trans ?_ (crossing c R _ _ _ _ _ hC cr tick.hb _ (sp.left X) (edge i j x y hy).1)
    rw [book_rate, rate_left, N.rate_eq, mul_assoc, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left fee ((len _).nonneg X)
  · rw [← GField.res_proj l]; dsimp only [h]; rw [proj_lift, P.label_high]
  · rw [mark, N.rate_eq, Nat.card_eq_fintype_card, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact tick.mark
  · rw [← GField.res_proj l]; dsimp only [g]; rw [pin, proj_lift, P.label_low]; rfl
  · intro i x Y
    have eq : redVec a (Sum.elim (R.col (g i x)) (χ (g i x))) = across R (g i x) (dft i x) := by
      funext u; cases u <;> rfl
    rw [eq]
    exact short_add ..
  · intro Y
    simp [StairSide.finish, StairSide.start, shortStripe]

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
