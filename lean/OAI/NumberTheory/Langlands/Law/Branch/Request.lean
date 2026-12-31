module

public import OAI.NumberTheory.Langlands.Law.Branch.Layout
public import OAI.InformationTheory.Langlands.KraftBook.Book
import OAI.NumberTheory.Langlands.Law.Branch.Fit
import OAI.NumberTheory.Langlands.NFlag.Variance

/-! # Seed requests ensuring balance and low operator loss -/

public section

namespace OAI.NumberTheory.Langlands.Law.Branch

open InformationTheory.Langlands

open Layout Script NFlag

variable {α I Y V : Type} [Fintype α] [Fintype I] [Fintype Y] [Fintype V]
  [Nonempty Y] [Nonempty V]

/-- Balance requests. Group shuffles by level (unary); operator labels,
reset (at one reference position), moves of this group (fixed length codes).
Here `Y` indexes addresses and also groups; `I` indexes slots in each group. -/
theorem balance_book {a l r : ℕ} (rp : 1 ≤ r) (B : ℕ)
    (ca : Fintype.card α = 2 ^ a)
    (ci : Fintype.card I = r ^ 2)
    (cy : Fintype.card Y ≤ 2 ^ r)
    (b : Blocks I l) (ε : α) (μ : α → α → Option α) :
    let D := B * (a + 5)
    ∃ b₀ : KraftBook (Request α (Y × I) (Y × V)),
    ∀ (A : Ac.{0}) [Abel A] [Measured A] [Tensor A] [TensorMeasured A] [QLinear A]
      {P X : A} {m : ℕ} (F : NFlag m (Sb (copies (Tape α (Y × I) (Y × V)) P))),
      b₀.All (fun M t => F.MatLoss M (B * (t + 1))) →
    ∀ (x : Y → Chip A ε), (∀ y, 0 < len A (x y).obj) →
      (∀ y, (x y).HasTable μ) →
    ∀ (L : Layout I x P X), 0 < len A X →
      let p := fun y => L.leafSlots V y b.start
      (∀ u, Loss (bipro.map (fun y => (p y).insert ((x y).op u)))
        (L.out F) (L.out F) D) ∧
      ∀ o y, ((L.out F).head o y).Balanced (p y) (18 * D) := by
  classical
  intro D
  have cr : Fintype.card (Option α) ≤ 2 ^ (a + 1) := by
    rw [Fintype.card_option, ca, pow_succ]
    have : 0 < 2 ^ a := by positivity
    omega
  let y₀ : Y := Classical.ofNonempty
  refine ⟨.pair
    (.pair (.table a ca.le fun u =>
              .one (control (fun z => (z.1,b.start)) (fun w => μ w u)))
      (.table (a+1) cr fun u => .one (reset ε _ (y₀,b.start) u)))
    (.pair
      (.unary fun j : Fin l =>
        .pair (.one (shuffle α Y _ (b.step j))) (.one (shuffle α Y _ (b.step j).symm)))
      (.table r cy fun y => .one (moveGroup α I _ (Equiv.swap y₀ y)))), ?_⟩
  intro A _ _ _ _ _ P X m F h x pos mul L xp p
  constructor
  · exact fun u => L.loss F μ b.start u mul
      (Loss.mono (h.left.left.table u).one (Nat.mul_le_mul_left _ (by omega)))
  have shift : RequestsShift F b D := by
    intro j hj
    have e : B * (1 + (1 + (j+1 + (1+0))) + 1) ≤ D * (j+1) := by
      unfold D
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by rw [add_mul]; omega)
    have t := h.right.left.unary ⟨j,hj⟩
    exact ⟨Loss.mono t.left.one e, Loss.mono t.right.one e⟩
  intro o y
  let : DecidableEq Y := fun a b => Classical.propDecidable (a = b)
  let τ := Equiv.swap y₀ y
  have w : F.MatLoss (moveGroup α I _ τ) (D*r) :=
    Loss.mono (h.right.right.table y).one (by
      unfold D
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by rw [add_mul]; omega))
  have pair := L.cloud F o y b D r shift y₀ (fun u =>
    Loss.mono (h.left.right.table u).one (Nat.mul_le_mul_left _ (by omega)))
    τ w (by simpa [τ])
  -- Apply at the moved group.
  have t := pair.balanced ci (pos _)
    (by rw [len_copies]; exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) xp) flock_exists
  rw [show τ y₀ = y from Equiv.swap_apply_left ..] at t
  exact t

/-- Supply a book's losses through evaluation and the switching RMS
through both evaluation and heads (up to a controlled error). -/
theorem switch_book [DecidableEq (Y × I)] {n w : ℕ} (B : ℕ)
    (cw : Fintype.card (Y × I → α) ≤ 2 ^ w)
    (cy : Fintype.card Y ≤ 2 ^ n)
    (ε : α)
    (f : KraftBook (Matrix (Y × V) (Y × V) ℚ)) :
    ∃ b₀ : KraftBook (Request α (Y × I) (Y × V)),
    ∀ (A : Ac.{0}) [Abel A] [Measured A] [Tensor A] [TensorMeasured A] [QLinear A]
      {P X : A} {m : ℕ} (F : NFlag m (Sb (copies (Tape α (Y × I) (Y × V)) P))),
      b₀.All (fun M t => F.MatLoss M (B * (t + 1))) →
    ∀ (x : Y → Chip A ε) (L : Layout I x P X), 0 < len A X →
      ∃ G : NFlag m (Sb (copies (Y × V) X)),
        G.group (Equiv.refl _) = L.out F ∧
        f.All (fun M t => G.MatLoss M (B * 2 * (t + 1))) ∧
        ∀ o y, F.switchRms ≤
          ((L.out F).head o y).switchRms + 6 * (B * (2*(w+n)+3) : ℕ) := by
  let W := Y × I → α
  let K := Y × V
  let block := blockMat (Equiv.prodComm W K) (Equiv.prodComm W K)
  refine ⟨.pair (f.map block) (.pair
    (.table w cw fun a => .table w cw fun b => .one (units K a b))
    (.table n cy fun a => .table n cy fun b => .one (block (units V a b)))), ?_⟩
  intro A _ _ _ _ _ P X m F h x L xp
  let F' := F.inflate (L.seed.array _)
  let G := F'.feed L.script.feed
  refine ⟨G, rfl, fun j =>
    Loss.mono (((h.left.map j).inflate L.seed).feed L.script.feed)
      (by rw [mul_assoc]; gcongr; omega), ?_⟩
  let D := B * (2*(w+n)+3)
  intro o y
  have one : F'.switchRms ≤ G.switchRms + 4 * D :=
    F'.feed_switch _ (fun a b =>
      Loss.mono (((h.right.left.table a).table b).one.inflate L.seed)
        (Nat.mul_le_mul_left _ (by omega))) (L.free F).allWords
  have two : G.switchRms ≤ ((L.out F).head o y).switchRms + 2 * D :=
    G.head_switch o y fun a b =>
      Loss.mono ((((h.right.right.table a).table b).one.inflate L.seed).feed _)
        (Nat.mul_le_mul_left _ (by omega))
  rw [← inflate_switch F L.seed xp]
  change F'.switchRms ≤ _ + 6 * D
  linarith only [one,two]

end OAI.NumberTheory.Langlands.Law.Branch
