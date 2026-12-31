module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Reindex

/-!
# Toggle decomposition

For the dynamic powering argument. A toggle has two versions: one
cheap in finite cost, one cheap in archimedean cost. Their difference
is a multiple of a given tensor u. We get such toggles from any
modular approximation to a bounded tensor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {K : Type} [Field K]

/-- One-sided cost; false selects the finite side. -/
def Side (a : Bool) : K → ℝ → Prop :=
  if a then Arch else Denom

theorem Bits.side {x : K} {b : ℝ} (h : Bits x b) (a : Bool) : Side a x b := by
  cases a
  · exact h.denom
  · exact h.arch

namespace Side

variable {a : Bool} {x y : K} {b d : ℝ}

theorem error (h : Side a x b) : Error x b := by
  cases a
  · exact Denom.error h
  · exact Arch.error h

theorem mono [CharZero K] (h : Side a x b) (le : b ≤ d) : Side a x d := by
  cases a
  · exact Denom.mono h le
  · exact Arch.mono h le

theorem mul [CharZero K] (h : Side a x b) (k : Side a y d) : Side a (x*y) (b+d) := by
  cases a
  · exact Denom.mul h k
  · exact Arch.mul h k

theorem prod_const [CharZero K] {n : ℕ} {f : Fin n → K} (h : ∀ i, Side a (f i) b) :
    Side a (∏ᶠ i, f i) (b*n) := by
  rw [mul_comm, ← congrArg (Nat.cast (R := ℝ)) (Nat.card_fin n)]
  cases a
  · exact Denom.finprod_const h
  · exact Arch.finprod_const h

/-- Any scalar splits into bounded-cost terms on the two sides. -/
theorem split (K : Type) [Field K] [NumberField K] :
    ∃ C, 0 ≤ C ∧ ∀ x : K, ∃ z : Bool → K, x = ∑ a, z a ∧ ∀ a, Side a (z a) C := by
  obtain ⟨C, hC, h⟩ := exists_split K
  refine ⟨C, hC, fun x => ?_⟩
  obtain ⟨y, hy, ha⟩ := h x
  refine ⟨fun a => if a then x-y else y, by simp, ?_⟩
  rintro (_|_)
  · exact hy.mono hC
  · exact ha

end Side

variable {α : Type} {t u : α → K} {L B : ℝ}

/-- Both versions of a toggle, as a family p. -/
structure Toggle (u : α → K) (L B : ℝ) (p : Bool → α → K) : Prop where
  side (a i) : Side a (p a i) (-L)
  prop (a b) : ∃ z : K, p a - p b = z • u
  bits (a b i) : Bits (p a i - p b i) B

namespace Toggle

variable [CharZero K]

private theorem make {p : Bool → α → K} {z : K} {B R : ℝ}
    (hu : ∀ i, Bits (u i) B)
    (fin : ∀ i, Denom (p false i) (-L))
    (inf : ∀ i, Arch (p true i) (-L))
    (hz : Bits z R) (eq : p true - p false = z • u) :
    Toggle u L (R+B) p := by
  have step (a b) : ∃ w : K, Bits w R ∧ p a - p b = w • u := by
    cases a <;> cases b
    · exact ⟨0, .zero, by simp⟩
    · exact ⟨-z, hz.neg, by rw [neg_smul, ← eq, neg_sub]⟩
    · exact ⟨z, hz, eq⟩
    · exact ⟨0, .zero, by simp⟩
  choose w hw he using step
  refine ⟨?_, fun a b => ⟨_, he a b⟩, fun a b i => ?_⟩
  · rintro (_|_)
    · exact fin
    · exact inf
  · rw [← Pi.sub_apply, he]
    exact (hw a b).mul (hu i)

/-- Split the demand as a linear combination of two toggles, using
the finite-side versions. -/
theorem decompose (hL : 1 ≤ L)
    (ht : ∀ i, Bits (t i) (L-1)) (hu : ∀ i, Bits (u i) B)
    (err : ∀ i, Error (t i - u i) (-4*L)) :
    ∃ (p : Bool → Bool → α → K) (z : Bool → K),
      (∀ j, Toggle u L (3*L+B) (p j)) ∧ t = ∑ j, z j • p j false := by
  unfold Error at err
  choose f hf hg using err
  let g (i) := t i - u i - f i
  change ∀ i, Arch (g i) _ at hg
  let l : ℤ := ⌈2*L⌉
  have lo : 2*L ≤ l := Int.le_ceil _
  have hi : (l : ℝ) < 2*L+1 := Int.ceil_lt_add_one _
  let x := (2 : K)^l
  let y := (2 : K)^(-l)
  have xy : x*y = 1 := by
    dsimp [x, y]; rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have ax : Arch x l := arch_two_zpow _
  have dx : Denom x (-(l : ℝ)) := denom_two_zpow _
  have ay : Arch y (-(l : ℝ)) := by simpa [y] using arch_two_zpow (K := K) (-l)
  have dy : Denom y l := by simpa [y] using denom_two_zpow (K := K) (-l)
  have bx : Bits x (3*L) := ⟨dx.mono (by linarith), ax.mono (by linarith)⟩
  have by' : Bits y (3*L) := ⟨dy.mono (by linarith), ay.mono (by linarith)⟩

  let p (a : Bool) (i : α) := y * (if a then t i - g i else f i)
  let q (a : Bool) (i : α) := x * (if a then g i else t i - f i)
  have hp : Toggle u L (3*L+B) p := by
    apply make hu _ _ by'
    · funext i; simp [p, g]; ring
    · intro i
      exact (dy.mul (hf i)).mono (by linarith)
    · intro i
      exact (ay.mul ((ht i).arch.sub ((hg i).mono (by linarith)))).mono (by linarith)
  have hq : Toggle u L (3*L+B) q := by
    apply make hu _ _ bx.neg
    · funext i; simp [q, g]; ring
    · intro i
      exact (dx.mul ((ht i).denom.sub ((hf i).mono (by linarith)))).mono (by linarith)
    · intro i
      exact (ax.mul (hg i)).mono (by linarith)
  refine ⟨fun b => if b then q else p, fun b => if b then y else x, ?_, ?_⟩
  · rintro (_|_)
    · exact hp
    · exact hq
  · have yx : y*x = 1 := by rw [mul_comm, xy]
    funext i
    simp [p, q, ← mul_assoc, xy, yx]

end Toggle
end OAI.NumberTheory.Langlands.Tensor.Modular
