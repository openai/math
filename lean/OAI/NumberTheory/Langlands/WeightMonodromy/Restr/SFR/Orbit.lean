module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Layer
import OAI.NumberTheory.Langlands.StepProfile.Fold
import OAI.NumberTheory.Langlands.Band.Pieces

/-!
Pull masks back to a covering label set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {G Y : Type}

/-- Uniform label pullback. -/
structure Orbit (q : G → Y) : Prop where
  surj : Function.Surjective q
  mean (f : Y → ℝ) :
    (∑' g, f (q g)) / Nat.card G = (∑' y, f y) / Nat.card Y

namespace Orbit

theorem action [Group G] [MulAction G Y] [Finite G] [Finite Y]
    (trans : ∀ a b : Y, ∃ g : G, g • a = b) (a : Y) :
    Orbit (fun g : G => g • a) where
  surj := trans a
  mean f := by
    let := Fintype.ofFinite G
    let := Fintype.ofFinite Y
    let : Nonempty Y := ⟨a⟩
    have same (y : Y) : ∑ g : G, f (g • y) = ∑ g : G, f (g • a) := by
      obtain ⟨k, rfl⟩ := trans a y
      simp only [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulRight k) (fun g => f (g • a))
    have flip (g : G) : ∑ y : Y, f (g • y) = ∑ y, f y :=
      Equiv.sum_comp (MulAction.toPerm g) f
    have gn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have yn : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, tsum_fintype, tsum_fintype,
      div_eq_div_iff gn yn, mul_comm _ (_ : ℝ), mul_comm (∑ y, f y)]
    simpa [same, flip] using Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun y (g : G) => f (g • y))

variable {q : G → Y} (hq : Orbit q)
include hq

private theorem slopes (J : Band Y) : (J.comap q).slopes = J.slopes := by
  ext
  rw [Band.mem_slopes, Band.mem_slopes]
  symm; exact hq.surj.exists

theorem left (J : Band Y) : (J.comap q).left = J.left := by
  unfold Band.left; rw [hq.slopes]

theorem right (J : Band Y) : (J.comap q).right = J.right := by
  unfold Band.right; rw [hq.slopes]

theorem mass_eq (w) (J : Band Y) : mass w (J.comap q) = mass w J := by
  rw [mass, mass, Band.mass_fiber, Band.mass_fiber, ← hq.mean]
  rfl

theorem cost_eq (w) (J : Band Y) : cost w (J.comap q) = cost w J := by
  rw [cost, cost, Band.cost_fiber, Band.cost_fiber, ← hq.mean]
  rfl

end Orbit

theorem Narrow.comap {J : Band Y} {S M} (h : Narrow J S M) (q : G → Y) :
    Narrow (J.comap q) S M :=
  ⟨h.radius, h.one, h.pieces.comap q, Band.comap_mono h.support⟩

variable {A : Type}

structure Site.Match (s : Site A G) (t : Site A Y) (q : G → Y) : Prop where
  n : s.n = t.n
  addr : s.addr = t.addr
  L : s.L = t.L
  frob (g) : q (s.frob g) = t.frob (q g)


namespace Site.Match

variable {q : G → Y} {s : Site A G} {t : Site A Y} (m : s.Match t q)
  {J K : Band Y}
include m

theorem fits (hq : Orbit q) (h : t.Fits J) : s.Fits (J.comap q) := by
  rw [Fits, Band.span, m.L, hq.left, hq.right]
  exact h

theorem ν (hq : Orbit q) (J : Band Y) : s.ν (J.comap q) = t.ν J := by
  rw [Site.ν, hq.left, m.L, Site.ν]

private theorem power (n : ℕ) (g) :
    q ((s.frob ^ n) g) = (t.frob ^ n) (q g) :=
  Function.Semiconj.iterate_right m.frob n g

private theorem back (n : ℕ) (g) :
    q ((s.frob ^ n).symm g) = (t.frob ^ n).symm (q g) := by
  apply (t.frob ^ n).injective
  rw [← m.power n, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem pair (h : t.Pair J K) : s.Pair (J.comap q) (K.comap q) := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, hb, ?_⟩
  ext
  simp only [Band.mem_comap, Band.mem_shift, m.L, m.back]

theorem sheet {ι : Type} [Fintype ι] {J : ι → Band Y} (h : t.Sheet J) :
    s.Sheet (fun i => (J i).comap q) := by
  have eq (n : ℤ) (g) : q ((s.frob⁻¹ ^ n) g) = (t.frob⁻¹ ^ n) (q g) := by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, inv_pow, inv_pow]
      exact m.back k g
    | negSucc k =>
      rw [zpow_negSucc, zpow_negSucc, inv_pow, inv_pow, inv_inv, inv_inv]
      exact m.power _ g
  obtain ⟨u, hu, fold⟩ := h
  refine ⟨fun g => u (q g), fun g => hu _, fun x g => ?_⟩
  simpa only [StepProfile.fold, Band.profile_comap, StepProfile.comap_apply, eq, m.L]
    using fold x (q g)

end Site.Match
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
