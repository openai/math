module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Spool
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Balance
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Capacity
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Delivery
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.TapeSignal
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Visibility

noncomputable section

open OAI.ArithmeticGeometry.Langlands OAI.LinearAlgebra.Langlands

/-!
# Comparing ranks from a seal

For a family of tests `y` (reading points) and their scaled barycenter,
we use three inequalities:
* upper bound on squared norm of barycenter by first rank × pitch;
* lower bound pairing with a reading for the second rank;
* nonpositive pairing of barycenter with prefix by seal and admission,
  using an opposition for the passive prefix.

The second rank must therefore be at least the first.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

namespace Rank

variable {T : Tube.{0}} {I : Type} [Fintype I]

theorem bary_seal (R P : Pt T) (y : I → Pt T)
    {m j : ℕ} {ρ : H} {z : Pt T}
    (hz : Bd z) (payment : ρ + R ⬝ R = m * (R ⬝ R))
    (cert : Near (z + P) (m • R)) (pr : P ⬝ R = R ⬝ R)
    (paid : ∀ i, j * ρ ≤ z ⬝ (y i + j • R))
    (fence : Fence T (Fin 0)) (eq : fence.p = R)
    (rs : fence.Sat R) (ys : ∀ i, fence.Sat (y i))
    (yr : ∀ i, y i ⬝ R = 0) :
    P ⬝ bary y ≤ 0 := by
  subst R
  let R := fence.p
  let k := Fintype.card I * j
  let b := bary y
  have bs := Fence.sat_bary ys
  have br : b ⬝ R = 0 :=
    (Fence.sat_bary_eq ys).trans (Finset.sum_eq_zero (fun i _ => yr i))
  have lo : k * ρ ≤ z ⬝ (b + k • R) := by
    rw [← (Fence.translate_bary ys rs j).pr' hz]
    have sum : (k : H) * ρ = ∑ _i : I, (j : H) * ρ := by simp [k, mul_assoc]
    rw [sum]
    exact (Finset.sum_le_sum (fun i _ => paid i)).trans (pr_bary ..)
  have key := add_pr z P (b + k • R)
  rw [cert.pr (bs.bd.add (rs.bd.smul _)), smul_pr, pr_comm R, bs.add_eq (rs.smul k),
    br, smul_pr] at key
  have high := pr_add P b (k • R)
  rw [pr_smul, pr] at high
  linear_combination lo + high + key - k * payment

theorem pr_diff (b x y : Pt T) :
    2 * (b ⬝ x - b ⬝ y) ≤
      b ⬝ b + (x ⬝ x + y ⬝ y - 2 * (x ⬝ y)) := by
  unfold pr
  rw [two_mul, two_mul]
  repeat' first | rw [← map_sub] | rw [← map_add]
  apply sn_mono
  intro i
  simp only [Pi.add_apply, Pi.sub_apply, pairing_self]
  generalize b.run i = u; generalize x.run i = v; generalize y.run i = w
  rw [pairing_comm u, pairing_comm u w]
  have h := (le_abs_self _).trans (abs_pairing_sub_le v w u)
  unfold pairing at *
  linear_combination 2 * h + sq_nonneg (dist u 0 - dist v w)

private theorem diff_bill (b x y : Pt T) (h : x ⬝ y = x ⬝ x)
    {n : ℕ} (hn : 0 < n) :
    2 * (b ⬝ (y + (n-1) • x) - n * (b ⬝ x)) ≤
      b ⬝ b + y ⬝ y - x ⬝ x := by
  rw [← pr_smul]
  apply (pr_diff ..).trans
  have e := add_pr y ((n-1) • x) (n • x)
  rw [smul_pr, pr_smul, pr_smul, pr_comm y x, h] at e
  rw [add_self_pr, smul_pr, pr_smul, pr_smul, pr_comm y x, h, smul_pr, pr_smul]
  rw [Nat.cast_sub hn, Nat.cast_one] at e ⊢
  linear_combination 2 * e

variable {P : Pad} {X : Atlas T P.paper} {J : I → Tags}
variable (D : ∀ i, X.Shape (J i))

def extension (X : Atlas T P.paper) (L M : Read P.paper oneTag) : H :=
  let x := X.root.ev (lit L)
  let y := X.root.ev (lit M)
  y ⬝ y - x ⬝ x

theorem upper
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [Nonempty I] (fr : Framed X)
    (y : I → Pt T) (hb : ∀ i, Bd (y i))
    {L M : Read P.paper oneTag} (h : L ≤ M)
    {line} (concert : Concert K .line (J := oneTag) (I := J) (fun _ _ _ => ())
      L M line)
    (plays : ∀ i, Near (y i + (X.sheet (D i)).ev (lit (fun n _ => L n ())))
      ((X.sheet (D i)).ev (lit (line i)))) :
    bary y ⬝ bary y ≤ extension X L M := by
  let a := X.root.ev (lit L)
  let b := bary y
  let n := Fintype.card I
  have sum : b ⬝ b + n * (b ⬝ a) ≤
      ∑ i, b ⬝ (X.sheet (D i)).ev (lit (line i)) := calc
    _ = ∑ i, (y i ⬝ b + b ⬝ a) := by simp [Finset.sum_add_distrib, n, b, bary_self]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      rw [← (plays i).pr' (bd_bary hb), pr_comm (y i),
        ((Atlas.toRoot (D i)).near (budget_lit L)).pr' (bd_bary hb)]
      exact pr_add ..)
  have up := fr (fun i => X.arrow_center (D i)) concert le_rfl le_rfl 0 0 (bd_bary hb)
  simp only [bill, zero_pt, add_zero, smul_pt_zero] at up
  have hi := diff_bill b (X.root.ev (lit L)) (X.root.ev (lit M))
    (X.root.lit_of_le h) (n := n) Fintype.card_pos
  have ineq : b ⬝ b + n * (b ⬝ X.root.ev (lit L)) ≤
      b ⬝ (X.root.ev (lit M) + (n - 1) • X.root.ev (lit L)) := sum.trans up
  dsimp only [extension]
  linear_combination hi + 2 * ineq

abbrev points (v : ∀ i, Read P.paper (J i)) : I → Pt T :=
  fun i => (X.sheet (D i)).ev (lit (v i))

theorem lower (v : ∀ i, Read P.paper (J i)) (e : H)
    (hb : ∀ i, Bd (points D v i)) (he : ∀ i, points D v i ⬝ points D v i = e)
    {L M : Read P.paper oneTag} (h : L ≤ M)
    (covers : ∀ i, v i ≤ (fun n _ => M n ()))
    (nonpos : X.root.ev (lit L) ⬝ bary (points D v) ≤ 0) :
    2 * (Fintype.card I * e) ≤
      bary (points D v) ⬝ bary (points D v) + (extension X L M) := by
  let b := bary (points D v)
  have lo : Fintype.card I * e ≤ b ⬝ X.root.ev (lit M) := calc
    _ = ∑ _i : I, e := by simp
    _ = ∑ i, points D v i ⬝ X.root.ev (lit M) := Finset.sum_congr rfl (fun i _ => by
      rw [((Atlas.toRoot (D i)).near (budget_lit M)).pr' (hb i), ← he i]
      exact ((X.sheet (D i)).lit_of_le (covers i)).symm)
    _ ≤ _ := bary_pr ..
  have hi := pr_diff b (X.root.ev (lit M)) (X.root.ev (lit L))
  rw [pr_comm (X.root.ev (lit M)) (X.root.ev (lit L)), X.root.lit_of_le h] at hi
  rw [pr_comm] at nonpos
  dsimp only [extension]
  linear_combination hi + 2 * lo + 2 * nonpos

private theorem opposite {R N : Kernel P}
    (hs : R ⊔ N = ⊤) (hi : R ⊓ N = ⊥) :
    Near (X.root.flag R + X.root.neg (blanket N)) 0 := by
  have sum : blanket (I := oneTag) R + blanket N = ⊤ := by
    rw [← blanket_sup, hs]
    exact funext fun _ => funext fun _ => Body.subgroup_top
  have meet0 : meet (blanket (I := oneTag) R) (blanket N) = 0 := by
    funext j i
    change (Body.subgroup (R j)).meet (Body.subgroup (N j)) = 0
    rw [Body.meet, Body.subgroup_add_self, Body.subgroup_add_self]
    change Body.subgroup ((R ⊓ N) j) = 0
    rw [hi]; exact Body.subgroup_bot
  obtain ⟨p, _, _, _, _, _, hr, hn⟩ := (Fee.flat R).adapt_pair
    (I := oneTag) (good_blanket R) le_rfl (good_blanket N)
  have step : Near (X.root.flag R + X.root.neg (blanket N))
      (X.root.neg (meet (blanket R) (blanket N)) + X.root.pos (blanket R + blanket N)) := by
    apply ((hr.pos _).add (hn.neg _)).compare
      (((hr.meet hn).neg _).add ((hr.add hn).pos _))
    rw [add_sub_assoc', sub_add_eq_add_sub, p.mark_union_add]
  rw [sum, meet0] at step
  simpa only [add_zero] using step.trans (X.root.neg_zero.add X.root.pos_top)

theorem nonpos
    (v : ∀ i, Read P.paper (J i))
    {L R N : Kernel P} (hl : L ≤ R)
    (modest : Modest P.paper)
    (hs : R ⊔ N = ⊤) (hi : R ⊓ N = ⊥)
    (active : ∀ i, v i ≤ signal N)
    (nonneg : ∀ i, 0 ≤ X.root.flag R ⬝ points D v i)
    {z : Pt T} {m : ℕ} {ρ : H} (hsz : Seal X.root L R z m ρ)
    {j : ℕ} (paid : ∀ i, j * ρ ≤ z ⬝ (points D v i + j • X.root.flag R)) :
    X.root.flag L ⬝ bary (points D v) ≤ 0 := by
  let F := Fence.opp _ _ (modest.flag R) (opposite (X := X) hs hi)
  have yr (i) : points D v i ⬝ F.back = 0 := by
    let Y := X.sheet (D i)
    have down : Near F.back (Y.neg (blanket N)) :=
      (Atlas.toRoot (D i)).near (budget_dark (signal N))
    have bd : Bd (points D v i) := Y.bd_ev modest (budget_lit _)
    rw [pr_comm, down.pr bd]
    change Y.ev (dark (signal N)) ⬝ Y.ev (lit (v i)) = 0
    rw [Y.dark_lit, pr_comm, Y.lit_of_le (active i), sub_self]
  have ys (i) : F.Sat (points D v i) := by
    refine ⟨(X.sheet (D i)).bd_ev modest (budget_lit _), ?_, fun k => Fin.elim0 k⟩
    rw [yr, add_zero, pr_comm]
    exact nonneg i
  have sat : F.Sat (X.root.flag R) := by
    refine ⟨modest.flag _, ?_, fun k => Fin.elim0 k⟩
    change 0 ≤ X.root.flag R ⬝ X.root.flag R + X.root.flag R ⬝ X.root.neg (blanket N)
    rw [X.root.flag_diag, X.root.flag_neg (modest.flag _) (good_blanket _)]
    linear_combination X.root.level_nonneg (blanket R + blanket N)
  refine bary_seal _ _ _ hsz.bd ?_ hsz.cert ?_ paid F rfl sat ys ?_
  · rw [X.root.flag_diag]; exact hsz.payment
  · rw [pr_comm, X.root.flag_of_le hl, X.root.flag_diag]
  · intro i
    change _ ⬝ F.p = 0
    simpa only [yr, add_zero] using (ys i).eq

end Rank

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-!
# Changing color

Viewed in one color, a peek point plus the opposite-color reading is
a line in this color (over that base). If it factors through some
coordinate quotient, the line is also there; this is our stripe for
the frame.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial}
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

variable (K L) in
/-- View in first color K: after reading the base L, we get K-words in
coordinates indexed by A. -/
structure Color (t : Tape S d) (A : Type) where
  length : ℕ → ℕ
  opposite : ℕ → ℕ
  tile (j) : Tile (t j).R (Word L (opposite j)) (Word K (length j))
  coords (j) : (S.ι → Word K (length j)) →+ (A → Word K (length j))
  surj (j) : Function.Surjective (coords j)

namespace Color

open Combinatorics.Langlands

private theorem stripe_mass {Ω B : Type} [Finite Ω] [Nonempty Ω]
    [Finite B] [Nonempty B] (s : Stripe Ω B) :
    s.full.part.mass - s.base.part.mass = Real.log (Nat.card B) := by
  have : Nonempty s.base.part.Label := ⟨s.base.part.label (Classical.arbitrary _)⟩
  rw [Partn.mass, Partn.count_eq (p := s.full.part) rfl s.equip.surjective,
    log_card_prod]
  exact add_sub_cancel_left _ _

variable {t : Tape S d} {A : Type} (C : Color K L t A)

abbrev W (j) := Word K (C.length j)

def pitch := d.cost fun j => Real.log (Nat.card (C.W j))

def base : Read t.paper oneTag := fun j _ => (C.tile j).pre (d.κ j) S.ι

abbrev raw (j) := (C.tile j).sufStripe (d.κ j) S.ι

theorem equip (j) : Equip (fun w : d.κ j → S.ι → C.W j => C.coords j ∘ w) :=
  .of_add (fun _ _ => funext fun _ => map_add ..) (fun y => by
    choose w hw using fun k => C.surj j (y k)
    exact ⟨w, funext hw⟩)

def stripe (j) : Stripe (t.paper.Ω j) (d.κ j → A → C.W j) :=
  (C.raw j).map (C.equip j)

def full : Read t.paper oneTag := fun j _ => (C.stripe j).full

lemma le : C.base ≤ C.full :=
  fun j _ _ _ h => ((C.stripe j).full_same _ _).mp h |>.1

variable {I : Tags} {T : Tube.{0}}

def peek (u : t.Rows I) : Read t.paper I :=
  fun j i => (C.tile j).peek (d.κ j) (u j i)

def line (u : t.Rows I) : Read t.paper I :=
  fun j i => (C.raw j).line ((C.tile j).tail ∘ u j i)

lemma diag {u : t.Rows I} (h : ∀ j i, PrimitiveVec (u j i))
    (X : Sheet T t.paper I) :
    X.ev (lit (C.peek u)) ⬝ X.ev (lit (C.peek u)) = C.pitch := by
  rw [X.lit_diag]
  change _ = sn (t.pad.rate * fun j => Real.log (Nat.card (C.W j)))
  rw [← t.pad.mass_count_mul, ← X.price_plain]
  exact congrArg _ (funext fun j => funext fun i =>
    ((C.tile j).peek_mass _ ((h j i).map _)).trans (log_card_fun ..))

lemma plays {u : t.Rows I} (h : ∀ j i, PrimitiveVec (u j i))
    (X : Sheet T t.paper I) :
    Near (X.ev (lit (C.peek u)) + X.ev (lit (fun j _ => C.base j ())))
      (X.ev (lit (C.line u))) :=
  X.near_add (budget_lit _) (budget_lit _) (budget_lit _) (fun j i m =>
    (C.tile j).peek_add_pre m.book ((h j i).map _))

variable [Fintype A]

lemma extension (X : Atlas T t.paper) :
    Rank.extension X C.base C.full = Fintype.card A * C.pitch := by
  dsimp only [Rank.extension]
  rw [X.root.lit_diag, X.root.lit_diag, ← map_sub, pitch, ← d.cost_nat_mul]
  change _ = sn (t.pad.rate * fun j => Fintype.card A * Real.log (Nat.card (C.W j)))
  rw [← t.pad.mass_count_mul, ← X.root.price_plain]
  apply congrArg
  funext j i
  change (C.stripe j).full.part.mass - (C.stripe j).base.part.mass =
    t.pad.count j * (Fintype.card A * Real.log (Nat.card (C.W j)))
  rw [stripe_mass, log_card_fun, log_card_fun, ← Nat.card_eq_fintype_card]
  rfl

def Factors (j) (u : (t j).W) (y : A → C.W j) :=
  ∀ w, ((C.tile j).tail ∘ u) ⬝ᵥ w = y ⬝ᵥ C.coords j w

lemma stripe_line {u : t.Rows I} {j i} {y}
    (h : C.Factors j (u j i) y) : (C.stripe j).line y = C.line u j i := by
  ext w z
  rw [line, Stripe.line_same, Stripe.line_same]
  simp only [h _]
  rfl

lemma covers {u : t.Rows I} (h : ∀ j i, PrimitiveVec (u j i))
    (fac : ∀ j i, ∃ y, C.Factors j (u j i) y) :
    C.peek u ≤ fun j _ => C.full j () := by
  intro j i
  obtain ⟨y, hy⟩ := fac j i
  have hp := (h j i).map (C.tile j).tail
  have h₁ : C.peek u j i ≤ C.line u j i := by
    unfold line raw
    rw [← (C.tile j).peek_joint _ hp]
    exact ((C.tile j).peek_indep (d.κ j) hp).le_joint_left
  apply h₁.trans
  rw [← C.stripe_line hy]
  intro w z hw
  obtain ⟨h₁, h₂⟩ := ((C.stripe j).full_same w z).mp hw
  exact ((C.stripe j).line_same _ _ _).mpr ⟨h₁, fun k => by rw [h₂]⟩

lemma concert {J : A → Tags} (u : ∀ i, t.Rows (J i)) (k : ℕ)
    (hk : ∀ j, k ≤ C.length j)
    (fac : ∀ j, ∃ f, ApproxBasis f k ∧
      ∀ i o, ∃ y, Fits k (f i) y ∧ C.Factors j (u i j o) y) :
    Concert K .line (fun _ _ _ => ()) C.base C.full (fun i => C.line (u i)) := by
  refine ⟨k, C.length, hk, fun j _ => ⟨C.stripe j, rfl, rfl, ?_⟩⟩
  obtain ⟨f, hf, h⟩ := fac j
  exact ⟨f, hf, fun i o _ =>
    (h i o).imp fun _ ⟨a,b⟩ => ⟨a, C.stripe_line b⟩⟩

variable {B : Type} [Fintype B]
    (C' : Color L K t B)
    {X : Atlas T t.paper} {J : A → Tags}

theorem compare (D : ∀ i, X.Shape (J i))
    (modest : Modest t.paper) (fr : Framed X)
    (u : ∀ i, t.Rows (J i))
    (h : ∀ i j o, PrimitiveVec (u i j o))
    (pos : 0 < C.pitch) (k : ℕ) (hk : ∀ j, k ≤ C.length j)
    (first : ∀ j, ∃ f, ApproxBasis f k ∧
      ∀ i o, ∃ y, Fits k (f i) y ∧ C.Factors j (u i j o) y)
    (second : ∀ i j o, ∃ y, C'.Factors j (u i j o) y)
    (matchup : ∀ i, Near ((X.sheet (D i)).ev (lit (C'.peek (u i))))
      ((X.sheet (D i)).ev (lit (C.peek (u i)))))
    (nonpos : X.root.ev (lit C'.base) ⬝ bary (Rank.points D (fun i => C'.peek (u i))) ≤ 0) :
    Fintype.card A ≤ Fintype.card B := by
  cases isEmpty_or_nonempty A
  · simp
  let y := Rank.points D (fun i => C'.peek (u i))
  have hb (i) : Bd (y i) := (X.sheet (D i)).bd_ev modest (budget_lit _)
  have he i : y i ⬝ y i = C'.pitch := C'.diag (h i) _
  have eq : C'.pitch = C.pitch := by
    let i : A := Classical.arbitrary _
    exact (he i).symm.trans (((matchup i).diag (hb i)).trans (C.diag (h i) _))
  have up := Rank.upper D fr y hb C.le (C.concert u k hk first)
    (fun i => ((matchup i).add .rfl).trans (C.plays (h i) _))
  have lo := Rank.lower D _ _ hb he C'.le
    (fun i => C'.covers (h i) (second i)) nonpos
  rw [C.extension] at up
  rw [C'.extension, eq] at lo
  have : (Fintype.card A : H) ≤ Fintype.card B := by
    apply le_of_mul_le_mul_right _ pos
    linear_combination lo + up
  exact_mod_cast this

end Color

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-!
# Paying with enlarged boxes

Pass to boxes for integer multiples of the active rows. With a
radius a little wider than the lifting size, these bodies are seen
by the same peek readings. Use payload admission to prove payment
on the peek points.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {t : Tape S d} {I : Tags}
variable {T : Tube.{0}}

namespace Tape

/-- Row crate, with an extra multiplier. -/
def bin (u : t.Rows I) (m : ℕ) (r : ℕ → ℝ) : Pack t.pad I :=
  fun j o => box (t j).red (r j) (m • rowDot (u j o))

lemma mem_bin (u : t.Rows I) (m : ℕ) {r} (hr : 0 ≤ r) (j o x) :
    x ∈ bin u m r j o ↔ InBox (t j).red (r j) (m • (u j o ⬝ᵥ x)) :=
  mem_box (hr j) x

lemma bin_soft (u : t.Rows I) (m : ℕ) {r} (hr : 0 ≤ r) :
    Soft (bin u m r) :=
  t.soft_box (fun j _ => hr j) _

lemma bin_full {u : t.Rows I} (active : ∀ j o, (t j).Active (u j o))
    (m : ℕ) {r} (hr : 0 ≤ r) : bin u m r + blanket t.base = ⊤ := by
  apply top_unique
  intro j o x _
  refine ⟨(t j).passive x, ?_, x - (t j).passive x, ?_, add_sub_cancel ..⟩
  · apply (mem_bin _ _ hr ..).mpr
    rw [(t j).passive_dot (active j o), smul_zero]
    exact InBox.zero _ (hr j)
  · apply t.inner_base
    change (t j).passive _ = 0
    rw [map_sub, Reel.passive_passive, sub_self]

end Tape

namespace Color

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {A : Type} (C : Color K L t A)

/-- Uniform radius conditions for the box to see the row in this color. -/
structure Sharp (c : Codec S.E L) (m : ℕ) (r : ℕ → ℝ) : Prop where
  aligned (j) : Aligned c (t j).red (C.tile j)
  min (j) : 2 * m * (c.C * c.base ^ C.opposite j) ≤ r j
  max : ∃ B : ℝ, 0 ≤ B ∧ ∀ j, r j ≤ B * Calls.slack (d.n j) * c.base ^ C.opposite j

variable {C}

theorem Sharp.hides {c : Codec S.E L} (g : Codec S.E K)
    {u : t.Rows I} (primitive : ∀ j o, PrimitiveVec (u j o))
    {m : ℕ} (hm : 0 < m) {r} (hr : 0 ≤ r) (h : C.Sharp c m r) :
    Hides (C.peek u) (Tape.bin u m r) := by
  obtain ⟨B, hB, hb⟩ := h.max
  apply t.hides_of_sharp hB m g.C
  intro j o
  apply (h.aligned j).hide_suffix g hm (h.min j) (hb j) (H := ⊤)
    (f := rowDot (u j o)) (fun x y _ => map_add ..) (fun x =>
      (Tape.mem_bin u m hr j o x).trans (and_iff_right trivial).symm)
  intro x y
  rw [peek, Tile.peek_part _ _ ((primitive j o).map _), Partn.same_ofFun, funext_iff]
  exact forall_congr' fun _ => (and_iff_right trivial).symm

theorem peek_active (C : Color K L t A)
    {u : t.Rows I} (primitive : ∀ j o, PrimitiveVec (u j o))
    (active : ∀ j o, (t j).Active (u j o))
    {N : Kernel t.pad} (hn : ∀ j w, w ∈ N j → (t j).passive w = w) :
    C.peek u ≤ signal N := by
  intro j o x y h
  change (C.peek u j o).part.same x y
  rw [peek, Tile.peek_part _ _ ((primitive j o).map _), Partn.same_ofFun]
  funext k
  rw [Tile.peeks, Tile.peeks]
  apply congrArg
  rw [← sub_eq_zero, ← dotProduct_sub]
  rw [← hn j _ ((signal_same N j o x y).mp h k)]
  exact (t j).passive_dot (active j o) _

theorem pitch_pos (C : Color K L t A) (c : Codec S.E K) (k : ℕ)
    (h : ∀ j, d.n j ≤ k * C.length j) : 0 < C.pitch := by
  by_contra! hh
  have hp : 0 < U.std (Jordan.pitch c) := by
    ultra with i
    exact Jordan.pitch_pos c
  suffices U.std (Jordan.pitch c) ≤ k * C.pitch from
    hp.not_ge (this.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh))
  rw [← d.cost_lin, pitch, ← d.cost_nat_mul]
  apply d.cost_mono
  intro j
  change _ ≤ (k : ℝ) * Real.log (Nat.card (Word K (C.length j)))
  rw [pitch_card c, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h j) (Jordan.pitch_pos c).le

end Color

variable {a : Run} {X : Late T t.pad a} {J : Type} [Fintype J]
variable {p : Program t a} {z : Pt T} {n : ℕ} {ρ : H}

abbrev Request.shape {P : Pad} (f : Request a J) (X : Late T P a) :=
  X.orbit f.base f.late

namespace Program.Won

theorem pay (h : p.Won X z n ρ) (mt : X.Matched)
    {f : Request a J} {B : Pack t.pad f.tag}
    (hb : Soft B) (inc : p.payload f ≤ B)
    (full : B + blanket t.base = ⊤)
    {v} (hv : Hides v B) :
    p.price J * ρ ≤
      z ⬝ ((f.sheet X).ev (lit v) + p.price J • X.root.flag t.base) := by
  have adm := (h.issued.payload f mt).larger (h.issued.funded_payload f)
    (show _ ≤ B ⊓ blanket t.base from
      le_inf ((t.vault_le _).trans inc) (t.vault_base _))
    ((hb.inf (soft_blanket _)).good) inf_le_right
  have key := (t.fee 0).test_inf (f.sheet X) hb full adm.pos
  have move := (Atlas.toRoot (f.shape X)).flag t.base
  have ed : (t.fee 0).due (f.sheet X) = (f.sheet X).flag t.base := by
    change _ + (0 : ℕ) • _ = _
    rw [zero_pt, add_zero]
    rfl
  rw [ed] at key
  have near := key.trans ((hv.pos _).add (move.symm.smul _))
  exact adm.bound.trans_eq (near.pr' h.proof.bd)

theorem compare (h : p.Won X z n ρ) (mt : X.Matched)
    (small : SmallScale t)
    {N : Kernel t.pad}
    (hs : t.base ⊔ N = ⊤) (hi : t.base ⊓ N = ⊥)
    (hn : ∀ j w, w ∈ N j → (t j).passive w = w)
    {A B : Type} [Fintype A] [Fintype B]
    (C : Color S.K S.L t A) (C' : Color S.L S.K t B)
    (eq : C'.base = signal t.pref)
    {m : ℕ} (hm : 0 < m) {r} (hr : 0 ≤ r)
    (sharp : C.Sharp S.d m r) (sharp' : C'.Sharp S.c m r)
    (f : A → Request a J)
    (u : ∀ i, t.Rows (f i).tag)
    (active : ∀ i j o, (t j).Active (u i j o))
    (primitive : ∀ i j o, PrimitiveVec (u i j o))
    (lifts : ∀ i j o x, x ∈ (p.calls j).feasible (t j).red (f i j) o →
      InBox (t j).red (r j) (m • (u i j o ⬝ᵥ x)))
    (pos : 0 < C.pitch) (hk : ∀ j, p.k ≤ C.length j)
    (first : ∀ j, ∃ g, ApproxBasis g p.k ∧
      ∀ i o, ∃ y, Fits p.k (g i) y ∧ C.Factors j (u i j o) y)
    (second : ∀ i j o, ∃ y, C'.Factors j (u i j o) y) :
    Fintype.card A ≤ Fintype.card B := by
  have inc i : p.payload (f i) ≤ Tape.bin (u i) m r := by
    intro j o x hx
    exact (Tape.mem_bin _ _ hr ..).mpr
      (lifts i j o x ((p.mem_payload (f i) j o x).mp hx))
  have hv i := sharp'.hides S.d (primitive i) hm hr
  let D i := (f i).shape X
  apply C.compare C' D small.modest X.framed u primitive pos p.k hk first second
  · intro i
    exact ((hv i).pos _).symm.trans ((sharp.hides S.c (primitive i) hm hr).pos _)
  rw [eq]
  have paid i := h.pay mt (Tape.bin_soft _ _ hr) (inc i)
    (Tape.bin_full (active i) _ hr) (hv i)
  refine Rank.nonpos D _ t.pref_base small.modest hs hi
    (fun i => C'.peek_active (primitive i) (active i) hn) ?_ h.proof paid
  intro i
  exact ((Atlas.toRoot (D i)).flag_pos_nonneg (small.modest.flag _)
    (Tape.bin_soft (u i) m hr).good).trans_eq
      (((hv i).pos _).pr' (small.modest.flag _))

end Program.Won

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-! Mixed rank comparison. The width comparison ensures both colors see one bin. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

namespace Mix

variable {S : Spindle} {d : Dial} (μ : ReelSeq S d)

def complement : Kernel μ.tape.pad :=
  fun j =>
    { carrier := {w | (μ.tape j).passive w = w ∧ ∀ i, (w i).2 = 0}
      zero_mem' := ⟨map_zero _, fun _ => rfl⟩
      add_mem' := fun {x y} hx hy =>
        ⟨by rw [map_add, hx.1, hy.1], fun i => by
          change (x i).2 + (y i).2 = 0
          rw [hx.2 i, hy.2 i, add_zero]⟩
      neg_mem' := fun {x} hx =>
        ⟨by rw [map_neg, hx.1], fun i => by
          change -(x i).2 = 0
          rw [hx.2 i, neg_zero]⟩ }

theorem joint : μ.tape.base ⊔ complement μ = ⊤ := by
  apply top_unique
  intro j x _
  let e := μ.tape j
  let first : e.W := fun i => ((x i).1, 0)
  let w := e.passive first
  have hw : e.passive w = w := e.passive_passive _
  have h : e.pref w = e.pref (e.passive x) := rfl
  apply AddSubgroup.mem_sup.mpr
  refine ⟨x - w, ?_, w, ⟨hw, fun i => mul_zero ((e.pass i).2)⟩, sub_add_cancel ..⟩
  change e.pref (e.passive _) = 0
  rw [map_sub, hw, map_sub, h, sub_self]

theorem disjoint : μ.tape.base ⊓ complement μ = ⊥ := by
  apply bot_unique
  intro j w hw
  have h : (μ.tape j).pref w = 0 := by
    rw [← hw.2.1]
    exact hw.1
  exact AddSubgroup.mem_bot.mpr (funext fun i => Prod.ext (congrFun h i) (hw.2.2 i))

variable {μ} {a : Run} {p : Program μ.tape a} {m : ℕ}
variable {A B J : Type} [Fintype A] [Fintype B] (s : Survey μ p m A B J)

namespace Survey

abbrev left : Color S.K S.L μ.tape A where
  length := μ.t
  opposite := μ.s
  tile j := Tile.pairRev S.c S.d (μ.t j) (μ.s j)
  coords j := (s j).coords.toAddMonoidHom
  surj j := (s j).surjective

abbrev right : Color S.L S.K μ.tape B where
  length := μ.s
  opposite := μ.t
  tile j := (μ.tape j).hi
  coords j := (s j).coords'.toAddMonoidHom
  surj j := (s j).surjective'

lemma wide (bal : Balanced μ) :
    ∃ r, 0 ≤ r ∧ (∀ j, S.c.base ^ μ.t j * Calls.slack (d.n j) ≤ r j) ∧
      s.left.Sharp S.d m r ∧ s.right.Sharp S.c m r := by
  let f j := S.c.base ^ μ.t j
  let g j := S.d.base ^ μ.s j
  let M := max 1 (max (2 * m * S.c.C) (2 * m * S.d.C))
  let r j := M * Calls.slack (d.n j) * max (f j) (g j)
  have h₁ : 1 ≤ M := le_max_left ..
  have hp : 0 ≤ M := zero_le_one.trans h₁
  have sl j := zero_le_one.trans (slack_one (d.n j))
  have big j : M ≤ M * Calls.slack (d.n j) := le_mul_of_one_le_right hp (slack_one _)
  have nn j := hp.trans (big j)
  have hf j : 0 ≤ f j := pow_nonneg S.c.base_pos.le _
  have hg j : 0 ≤ g j := pow_nonneg S.d.base_pos.le _
  let k : ℝ := max 1 μ.C
  have hk : 0 ≤ k := le_trans zero_le_one (le_max_left ..)
  have max j x (hx : max (f j) (g j) ≤ k * x) :
      r j ≤ M * k * Calls.slack (d.n j) * x := by
    unfold r
    rw [mul_right_comm M k, mul_assoc _ k]
    exact mul_le_mul_of_nonneg_left hx (nn j)
  refine ⟨r, fun j => mul_nonneg (nn j) (le_max_of_le_left (hf j)), ?_,
    ⟨fun _ => Mix.reverse .., ?_, M*k, mul_nonneg hp hk, ?_⟩,
    ⟨fun _ => Mix.aligned .., ?_, M*k, mul_nonneg hp hk, ?_⟩⟩
  · intro j
    rw [mul_comm]
    exact mul_le_mul (le_mul_of_one_le_left (sl j) h₁) (le_max_left ..) (hf j) (nn j)
  · intro j
    rw [← mul_assoc]
    exact mul_le_mul ((le_max_of_le_right (le_max_right ..)).trans (big j)) (le_max_right ..)
      (hg j) (nn j)
  · exact fun j => max j (g j) (max_le
      ((bal.2.1 j).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hg j)))
      (le_mul_of_one_le_left (hg j) (le_max_left ..)))
  · intro j
    rw [← mul_assoc]
    exact mul_le_mul ((le_max_of_le_right (le_max_left ..)).trans (big j)) (le_max_left ..)
      (hf j) (nn j)
  · exact fun j => max j (f j) (max_le
      (le_mul_of_one_le_left (hf j) (le_max_left ..))
      ((bal.2.2 j).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hf j))))

end Survey

public theorem rankWin : RankWin := by
  intro S d μ bal a p T X mt z n ρ win m hm A B J _ _ _ s
  obtain ⟨r, hr, big, hl, hr'⟩ := s.wide bal
  refine win.compare mt μ.small (joint μ) (disjoint μ) (fun _ _ hw => hw.1)
    s.left s.right ?_ hm hr hl hr' (fun i j => (s j).fam i) (fun i j => (s j).row i)
    (fun i j => (s j).active i) (fun i j => (s j).primitive i) ?_
    (s.left.pitch_pos S.c μ.C bal.1) (fun j => (p.ok j).low_depth)
    (fun j => (s j).first) (fun i j => (s j).second i)
  · exact funext fun j => funext fun o => (μ.tape.signal_pref j o).symm
  · intro i j o x hx
    rw [nsmul_eq_mul]
    exact ((s j).lifts i o x hx).mono (big j)

end Mix

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
