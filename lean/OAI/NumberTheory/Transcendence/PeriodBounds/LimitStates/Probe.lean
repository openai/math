module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Finite capped-probe inequality

For a probe z with caps [l,u], consider quasilinear pairing of (z−cold) with (x−y):
this is bounded above by (u−l) D(x,y). No bounds required on x and y!
Consequently, differences of squared distances to such probes are insensitive
to changing representative in macroscopic order, **even at unbounded distances**.

Proof: consider label registers (X,Y) with state x ⊠ y. Pass to two frames with
labels (X,X−Y) and (Y,X−Y), giving states p and q. Distance squared from
q to (z+s,hot), where s=u−l, is known exactly (central shift; for unshifted,
i.e. (z,cold), use lower cap on z). On the other hand bound it above by
ray inequality shifting z, then switch frames as (z,hot) is preserved by
transition shear (upper cap on z); finally bound via ray inequality shifting
cold and again exact unshifted distance.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

variable [Digit]

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet unitInterval

variable {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X] [Reading]
variable {z : A X} {l u : ℝ}

/-- Pairing against a capped probe controlled by D. -/
theorem Caps.pairing_le (hz : Caps l u z) (x y : A X) :
    dist y z ^ 2 + dist x (A.anchor X l) ^ 2 ≤
      dist x z ^ 2 + dist y (A.anchor X l) ^ 2 + 2 * (u-l) * D x y := by
  let p := OAI.NumberTheory.Transcendence.Schanuel.Circuit.run (byKey Equiv.subLeft) (x ⊠ y)
  let q := OAI.NumberTheory.Transcendence.Schanuel.Circuit.run (shear id) (y ⊠ x)
  let gate : X ◇ X ⇝ X ◇ X := swapG ⨟ shear id ⨟ swapG
  have g : OAI.NumberTheory.Transcendence.Schanuel.Circuit.run gate p = q := by
    have e : byKey (@Equiv.subLeft X _) ⨟ gate = swapG ⨟ shear id := by
      apply Equiv.ext
      rintro ⟨a,b⟩
      change (a - (a-b),a-b) = (b,a-b)
      simp
    rw [← run_seq, e, run_seq, run_swap]
  have dq : dist q (z ⊠ A.anchor X u) = dist p (z ⊠ A.anchor X u) := by
    have fix : OAI.NumberTheory.Transcendence.Schanuel.Circuit.run gate (z ⊠ A.anchor X u) = z ⊠ A.anchor X u := by
      rw [run_seq, run_swap, run_seq, hz.upper id, run_swap]
    rw [← dist_run gate p, fix, g]
  have pc :
      dist p (z ⊠ A.anchor X l)^2 = dist x z ^ 2 + dist y (A.anchor X l) ^ 2 := by
    have fix : OAI.NumberTheory.Transcendence.Schanuel.Circuit.run (byKey Equiv.subLeft) (z ⊠ A.anchor X l) = z ⊠ A.anchor X l := by
      have gate' : byKey (@Equiv.subLeft X _) = (shear id ⨟ idG ⨷ Equiv.neg X : X ◇ X ⇝ X ◇ X) := by
        apply Equiv.ext
        rintro ⟨a,b⟩
        change (a, a - b) = (a, -(b - a))
        simp
      rw [gate', run_seq, hz.lower, run_par, run_id, A.run_anchor]
    rw [← fix, dist_run, sq_pack]
  have qc :
      dist q (z ⊠ A.anchor X l)^2 = dist y z ^ 2 + dist x (A.anchor X l) ^ 2 := by
    have fix : OAI.NumberTheory.Transcendence.Schanuel.Circuit.run (shear id) (z ⊠ A.anchor X l) = _ := hz.lower _
    rw [← fix, dist_run, sq_pack]
  have qx : entropy q Prod.fst = - A.length y := by
    rw [entropy_run, ← entropy_id y]
    exact entropy_pack_left y x id
  have py : entropy p Prod.snd = D x y - A.length x := by
    rw [D, defect, add_sub_cancel_right, entropy_run, ← run_swap y x, entropy_run]
    rfl
  have lq : A.length q = A.length y + A.length x := by simp [q]
  have hs := sub_nonneg.mpr hz.ordered
  have up : A.shift (A.anchor X l) (u-l) = A.anchor X u := by simp
  have h := dist_shift_right p z (A.anchor X l) hs
  rw [up, pc, py] at h
  have k := dist_shift_left q z (A.anchor X u) hs
  rw [dq, qx, ← up, ← A.shift_pack, dist_comm q, A.dist_shift_sq, length_pack, lq,
    width_prod, dist_comm _ q, qc, up] at k
  linear_combination h + k

theorem Caps.sq_dist_le (hz : Caps l u z) (x : A X) {y : A X} (hy : Caps l u y) :
    dist y z ^ 2 + dist x y ^ 2 ≤
      dist x z ^ 2 + 2 * (u-l) * (D x y + D y x) := by
  have h := hy.pairing_le y x
  rw [dist_self] at h
  linear_combination h + hz.pairing_le x y

theorem Caps.dist_via_D (hz : Caps l u z) {x : A X} (hx : Caps l u x) :
    dist x z ^ 2 ≤ (u-l) * (D x z + D z x) := by
  have h := hx.sq_dist_le x hz
  rw [dist_self, dist_comm z] at h
  linear_combination h / 2
