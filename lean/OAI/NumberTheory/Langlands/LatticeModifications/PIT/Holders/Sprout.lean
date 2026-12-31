module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Weed

/-!
# First growth criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Pillar Supply
open scoped Ac

namespace Holders

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {s : Station I} {U : UFrame I} {x y w : Qty}

theorem white_plus (hx : s.F.White x) (hw : StepWidth s w) : s.F.White (x+w) where
  supports := hx.supports.add hw.1
  nonneg j := add_nonneg (hx.nonneg j) (hw.2 j)
  positive r hr := by
    obtain ⟨k,hk⟩ := hx.positive r hr
    exact ⟨k, add_pos_of_pos_of_nonneg hk (hw.2 _)⟩

theorem white_plus_n (hx : s.F.White x) (hw : StepWidth s w) (n : ℕ) :
    s.F.White (x+n • w) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    exact white_plus ih hw

theorem sal_top : Panel.Sal U (⊤ : h.Panel) :=
  .of_forall fun i _ => (h i).shelf.top _

theorem sal_bot : Panel.Sal U (⊥ : h.Panel) :=
  .of_forall fun i _ => (h i).shelf.bot _

variable {P Q R : h.Panel}

theorem Panel.Sal.inf (a : P.Sal U) (b : Q.Sal U) : (P ⊓ Q).Sal U :=
  (a.and b).mono fun i hi _ => (h i).shelf.inf (hi.1 _) (hi.2 _)

theorem Panel.Sal.sup (a : P.Sal U) (b : Q.Sal U) : (P ⊔ Q).Sal U :=
  (a.and b).mono fun i hi _ => (h i).shelf.sup (hi.1 _) (hi.2 _)

set_option backward.isDefEq.respectTransparency.types false in
@[refl]
theorem Below.refl : h.Below s x P P := fun _ _ _ => .refl _

set_option backward.isDefEq.respectTransparency.types false in
theorem Below.trans (a : h.Below s x P Q) (b : h.Below s x Q R) : h.Below s x P R :=
  fun _ _ h => (a _ _ h).trans (b _ _ h)

set_option backward.isDefEq.respectTransparency.types false in
theorem below_top : h.Below s x P ⊤ :=
  fun _ _ _ => Cash.light_of_le (.of_forall fun _ => le_top)

theorem Below.upTo {ε : ℝ} (a : h.Below s x P Q) (he : 0 < ε) : h.UpTo s x P Q ε :=
  fun _ _ m => Tendsto.eventually (a _ _ m) (ge_mem_nhds he)

/-- Flexible limit rule. -/
theorem Weeds.of_approx (a : ∀ δ > 0, ∃ R S, Panel.Sal s.U R ∧ Panel.Sal s.U S ∧
    h.UpTo s x P R δ ∧ h.UpTo s y S Q δ ∧ h.Weeds s x y R S) : h.Weeds s x y P Q := by
  let : Nonempty h.Panel := ⟨P⟩
  choose! R S b using a
  refine .limit R S (fun δ d => ?_) (fun δ d => ?_) (fun δ d => ?_) <;> specialize b δ d <;> tauto

theorem Weeds.of_top (a : h.Below s y ⊤ Q) : h.Weeds s x y P Q :=
  .mono ⊤ ⊤ sal_top sal_top below_top a .top

variable {ray : ℚ → h.Panel} {β : ℚ}

/-- Geometric bootstrap. -/
theorem Sprout.iter (z : h.Sprout s ray β) (n : ℕ) {r : ℚ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (hx : s.F.White x) (hy : s.F.White y) : h.Weeds s x y (ray r) (ray (r - r*β^n)) := by
  induction n generalizing r x y with
  | zero => rw [pow_zero, mul_one, sub_self]; exact .of_top (z.zero y hy)
  | succ n ih =>
    rcases r0.eq_or_lt with rfl|rpos
    · rw [zero_mul, sub_self]; exact .of_top (z.zero y hy)
    have b0 := z.nonneg
    have b1 := z.lt_one.le
    have rb := mul_nonneg r0 b0
    have rb' := mul_le_of_le_one_right r0 b1
    have a := mul_nonneg rb (pow_nonneg b0 n)
    have a' := mul_le_of_le_one_right rb (pow_le_one₀ b0 b1 (n := n))
    obtain ⟨k,m,w,hw,ps⟩ := z.step _ _ rpos r1 a a' x y hx hy
    rw [pow_succ', ← mul_assoc]
    refine .peel k m _ _ _ _ (z.sal _ r0 r1) ?_ ?_ ?_ hw ps ?_
    · exact z.sal _ (sub_nonneg.mpr (a'.trans rb')) ((sub_le_self _ a).trans r1)
    · exact z.sal _ rb (rb'.trans r1)
    · exact z.sal _ (sub_nonneg.mpr a') ((sub_le_self _ a).trans (rb'.trans r1))
    · exact ih rb (rb'.trans r1) (white_plus_n hx hw _) (white_plus_n hy hw _)

theorem Sprout.weeds (z : h.Sprout s ray β) (hx : s.F.White x) (hy : s.F.White y) :
    h.Weeds s x y (ray 1) (ray 1) := by
  apply Weeds.of_approx
  intro δ d
  obtain ⟨n,cn⟩ := z.close y hy δ d
  refine ⟨ray 1, ray (1-β^n), z.sal _ zero_le_one le_rfl, z.sal _ ?_ ?_,
    Below.refl.upTo d, cn, ?_⟩
  · exact sub_nonneg.mpr (pow_le_one₀ z.nonneg z.lt_one.le)
  · exact sub_le_self _ (pow_nonneg z.nonneg _)
  · simpa only [one_mul] using z.iter n zero_le_one le_rfl hx hy

section
variable (h)

set_option backward.isDefEq.respectTransparency.types false in
structure DetectsOne (c : Cash U) {X Y : Battery M}
    (a : h.Cuts X) (f : ∀ i, Mor (X i) (Y i)) (b : h.Cuts Y) : Prop where
  thick : h.Thick c a
  target : h.Thick c b
  pull (t : ℝ) (ht : 0 ≤ t) :
    c.Light (fun i => (h i).c.comap (f i) (h.push t b i)) (h.push t a)

variable (s)

def PullOne (x : Qty) (P Q : h.Panel) {Y : I → Tokens} {E : Battery M} (f : StepOp Y E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m Y →
    h.DetectsOne (h.cash s m) (P.withWr A E)
      (fun i => f.act i (A i) (A i ∪ Y i)) (Q.withWr (fun i => A i ∪ Y i) E)

def RaisesOne (x y : Qty) (P Q R S : h.Panel) (Y : I → Tokens) : Prop :=
  ∃ (E : Battery M) (f : StepOp Y E), RankOne M s.U E ∧ h.Pay s x P R f ∧ h.PullOne s y Q S f

end

variable {S R' S' : h.Panel}

theorem detects_one {X : Battery M} {Y : Fin 1 → Battery M} {c : Cash U}
    {a : h.Cuts X} {f : ∀ j i, Mor (X i) (Y j i)} {b : ∀ j, h.Cuts (Y j)}
    (d : h.DetectsOne c a (f 0) (b 0)) : h.Detects c Y a f b :=
  ⟨d.thick, Fin.forall_fin_one.mpr d.target, fun t ht => by simpa using d.pull t ht⟩

theorem raises_one {Y : Fin 1 → I → Tokens} (d : h.RaisesOne s x y P Q R S (Y 0)) :
    h.Raises s x y P Q R S Y := by
  obtain ⟨E,f,hr,hp,hl⟩ := d
  let g : ∀ j, StepOp (Y j) E := Fin.cases f (fun i => i.elim0)
  refine ⟨E,g,hr,Fin.forall_fin_one.mpr hp,?_⟩
  intro A m ha fit
  have : full Y = Y 0 := by ext; simp [full]
  rw [this] at fit
  exact detects_one (hl _ _ ha fit)

theorem peeling_one {n} (d : ∀ Y, Block s w (n := n+1) Y →
    h.RaisesOne s x y P Q R S (full Y) ∧
    ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), RankOne M s.U E ∧
      h.Generates s x R' R f ∧ ∀ j, h.Pay s (y + n • w) S' S (f j)) :
    h.Peeling s x y P Q R S R' S' w 1 n :=
  fun _ hY _ => ⟨raises_one (d _ (hY 0)).1, fun j => (d _ (hY j)).2⟩

theorem Weeds.of_raise (hw : StepWidth s w) (r : R.Sal s.U) (t : S.Sal s.U)
    (d : ∀ Y, Steps s w Y → h.RaisesOne s x y P Q R S Y)
    (ih : h.Weeds s (x+w) (y+w) R S) : h.Weeds s x y P Q :=
  .raise 1 R S r t hw (fun _ hY => raises_one (d _ (hY.steps 0))) ih

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
