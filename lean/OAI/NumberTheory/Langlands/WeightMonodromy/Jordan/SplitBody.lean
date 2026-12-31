module

public import OAI.NumberTheory.Langlands.Body
public import OAI.SetTheory.Langlands.Few
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Body complement

This supplies the complement property for the body lattice in the Jordan
proof (cf. FS:precision:lattice).

The ambient finite abelian group is assumed to admit a low-carry section
to a lattice. We lift there and use a circle character: the cost of avoiding
a finite forbidden set adds logarithmically. No dependence on the ambient
log-size, which can be very large in the application.

To pick the character, one can think of adding independent random
contributions, one per forbidden vector; we'll do a direct counting proof.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Combinatorics.Langlands SetTheory.Langlands
open Function
open scoped Pointwise

/-- A coloring of assignments of `I` variables with colors in `I`.
There are two assignments of the same color, differing only there. -/
private theorem line {I X : Type*} [Finite I] [Finite X] [Nonempty X]
    (f : (I → X) → I) (h : Nat.card I < Nat.card X) :
    ∃ r s : I → X, f r = f s ∧ r (f r) ≠ s (f r) ∧ ∀ j, j ≠ f r → r j = s j := by
  classical
  let g : (I → X) × X → (I → X) × I :=
    fun (r, x) => (update r (f r) x, f r)
  have : ¬Injective g := by
    intro hg
    have h' := Nat.card_le_card_of_injective g hg
    rw [Nat.card_prod, Nat.card_prod] at h'
    exact (Nat.mul_lt_mul_of_pos_left h Nat.card_pos).not_ge h'
  rw [Injective] at this
  push Not at this
  obtain ⟨⟨r, x⟩, ⟨s, y⟩, eqn, ne⟩ := this
  change (_, _) = (_, _) at eqn
  obtain ⟨upd, same⟩ := Prod.mk.inj eqn
  rw [← same] at upd
  have xy : x = y := by simpa using congrFun upd (f r)
  have off (j) (hj : j ≠ f r) : r j = s j := by simpa [hj] using congrFun upd j
  refine ⟨r, s, same, fun e => ne (Prod.ext ?_ xy), off⟩
  exact funext fun j => (eq_or_ne j (f r)).elim (fun h => h.symm ▸ e) (off j)

variable {L : Type*} [AddCommGroup L] [Module.Free ℤ L]

private theorem point (x : L) (hx : x ≠ 0) (p y : ℝ) :
    ∃ f : L →+ AddCircle p, f x = ↑y := by
  let b := Module.Free.chooseBasis ℤ L
  obtain ⟨i, hi⟩ : ∃ i, b.coord i x ≠ 0 := by
    by_contra! hc
    apply hx
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext hc
  let g : L →+ ℝ :=
    { toFun := fun z => y / (b.coord i x) * (b.coord i z)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  have : g x = y := div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hi)
  refine ⟨(QuotientAddGroup.mk' _).comp g, ?_⟩
  change (↑(g x) : AddCircle p) = _
  rw [this]

/-- Character separating a forbidden list from zero. -/
private theorem separate {N : ℕ} {I : Type*} [Finite I] (x : I → L)
    (hx : ∀ i, x i ≠ 0) (h : Nat.card I < N) :
    ∃ χ : L →+ AddCircle (↑(32 * N : ℕ) : ℝ), ∀ i, 4 < ‖χ (x i)‖ := by
  let p : ℝ := ↑(32 * N : ℕ)
  choose f hf using fun i (r : Fin N) => point (x i) (hx i) p (12 * r.val)
  let := Fintype.ofFinite I
  have hN : 0 < N := Nat.zero_le _ |>.trans_lt h
  let χ (r : I → Fin N) : L →+ AddCircle p := ∑ j, f j (r j)
  by_contra! hc
  choose bad small using fun r => hc (χ r)
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨r, s, eqn, ne, off⟩ := line bad (by simpa using h)
  let i := bad r
  change i = _ at eqn
  have he : χ r - χ s = f i (r i) - f i (s i) := by
    simp only [χ, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      fun j _ jne => by rw [off j jne, sub_self]
  have bound : ‖(χ r - χ s) (x i)‖ ≤ 4 + 4 :=
    (norm_sub_le ..).trans (add_le_add (small r) (eqn.symm ▸ small s))
  rw [he, AddMonoidHom.sub_apply, hf, hf, ← AddCircle.coe_sub] at bound
  have hp : 0 < p := by unfold p; positivity
  rw [(AddCircle.norm_coe_eq_abs_iff _ hp.ne').mpr] at bound
  · change r i ≠ s i at ne
    have b : |(12 : ℤ) * (r i).val - 12 * (s i).val| ≤ 4 + 4 := by exact_mod_cast bound
    have := abs_le.mp b
    omega
  · rw [abs_of_pos hp]
    unfold p
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    have b : |(12 : ℤ) * (r i).val - 12 * (s i).val| * 2 ≤ 32 * N := by
      rw [abs_eq_max_neg]
      omega
    exact_mod_cast b

private theorem bins {p : ℕ} (hp : 0 < p) :
    ∃ bin : AddCircle (p : ℝ) → Fin p, ∀ x y, bin x = bin y → ‖x - y‖ ≤ 1 := by
  have : Fact (0 < (p : ℝ)) := ⟨by positivity⟩
  let r := AddCircle.equivIco (p : ℝ) 0
  refine ⟨fun x => ⟨⌊(r x).val⌋₊,
    (Nat.floor_lt (r x).property.1).mpr (by simpa using (r x).property.2)⟩, ?_⟩
  intro x y eqn
  have b : |(r x).val - (r y).val| ≤ 1 := by
    have B z := And.intro (Nat.floor_le (r z).property.1) (Nat.lt_floor_add_one (r z).val)
    have bx := B x
    rw [show ⌊(r x).val⌋₊ = ⌊(r y).val⌋₊ from congrArg Fin.val eqn] at bx
    exact abs_le.mpr ⟨by linarith [B y], by linarith [B y]⟩
  have : (↑((r x).val - (r y).val) : AddCircle (p : ℝ)) = x - y := by
    simp only [r, AddCircle.coe_sub, AddCircle.coe_equivIco]
  rw [← this]
  exact (QuotientAddGroup.norm_mk_le_norm ..).trans b

variable {W : Type*} [AddCommGroup W]

private theorem size₂ {X Y Z : Type*} {S : Set X} {T : Set Y} {m n : ℕ}
    (f : X → Y → Z) (h : S.encard ≤ m) (k : T.encard ≤ n) :
    (Set.image2 f S T).encard ≤ ↑(m * n) := by
  have : Set.image2 f S T ⊆ uncurry f '' (S ×ˢ T) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le ..).trans ?_)
  rw [Set.encard_prod, Nat.cast_mul]
  exact mul_le_mul' h k

private theorem color [Finite W] (D : Body W) {I : Type*} [Finite I] (f : W → I) :
    ∃ B ≤ D + D,
      Nat.card D ≤ Nat.card I * Nat.card B ∧
      ∀ x ∈ B, ∃ y z, f y = f z ∧ x = y - z := by
  classical
  let B : Body W :=
    { carrier := {x | ∃ y z : D, f y = f z ∧ x = y.1 - z.1}
      zero_mem' := by
        let a : D := ⟨0, D.zero_mem⟩
        exact ⟨a, a, rfl, (sub_self _).symm⟩
      neg_mem' := by
        rintro _ ⟨y, z, e, rfl⟩
        exact ⟨z, y, e.symm, neg_sub ..⟩ }
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro _ ⟨y, z, _, rfl⟩
    exact Body.sub_mem y.property z.property
  · let r := invFun (fun x : D => f x)
    let g : D → I × B := fun x =>
      (f x, ⟨x.1 - (r (f x)).1, x, r (f x),
        (invFun_eq (f := fun x : D => f x) (Set.mem_range_self x)).symm, rfl⟩)
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective g ?_
    intro x y h
    have same : f x = f y := congrArg Prod.fst h
    have : x.1 - (r (f x)).1 = y.1 - (r (f y)).1 := congrArg (fun p => p.2.val) h
    rw [same] at this
    exact Subtype.ext (sub_left_inj.mp this)
  · rintro _ ⟨y, z, e, rfl⟩
    exact ⟨y, z, e, rfl⟩

variable [Finite W]

private theorem split_aux (π : L →+ W) (s : W → L) (sec : RightInverse s π)
    {m : ℕ} (hm : 0 < m) (h : FewAdd m s) (X D : Body W) :
    ∃ B ≤ D + D, X ⊓ ((B+B)+(B+B)) ≤ (0 : Body W) ∧
      Nat.card D ≤ 64 * m^7 * Nat.card X * Nat.card B := by
  let C := Set.range fun x : W × W => s (x.1 + x.2) - s x.1 - s x.2
  let next (T : Set L) := T + T - C
  let F := ((s '' X) + next (next C)) \ {0}
  let n := Nat.card X * m^7
  have hn : 0 < n := Nat.mul_pos Nat.card_pos (pow_pos hm _)
  have cost : F.encard ≤ n := by
    have recur {r : ℕ} {T} (ht : (T : Set L).encard ≤ r) :
        (next T).encard ≤ ↑(r*r*m) :=
      size₂ _ (size₂ _ ht ht) h
    refine (Set.encard_le_encard Set.sdiff_subset).trans (size₂ _ ?_ ?_)
    · refine (Set.encard_image_le ..).trans ?_
      exact Set.encard_le_coe_iff_finite_ncard_le.mpr
        ⟨Set.toFinite _, le_of_eq (Nat.card_coe_set_eq _).symm⟩
    · rw [show m^7 = m*m*m * (m*m*m) * m by ring]
      exact recur (recur h)
  obtain ⟨fin, card⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp cost
  have := fin.fintype
  have : Nat.card F < 2*n := by rw [Nat.card_coe_set_eq]; omega
  obtain ⟨χ, hχ⟩ := separate (fun x : F => x.val) (fun x => x.property.2) this
  obtain ⟨f, hf⟩ := bins (show 0 < 32*(2*n) by positivity)
  obtain ⟨B, hB, size, same⟩ := color D (fun x => f (χ (s x)))
  rw [Nat.card_fin] at size
  refine ⟨B, hB, ?_, size.trans (le_of_eq ?_)⟩
  swap
  · unfold n
    ring
  -- Track lifts from same-color differences to their fourfold sums.
  let Lifts (A : Body W) (E : Set L) (r : ℝ) := ∀ x ∈ A, ∃ z,
    π z = x ∧ z - s x ∈ E ∧ ‖χ z‖ ≤ r
  have start : Lifts B C 1 := by
    intro x hx
    obtain ⟨y, z, e, rfl⟩ := same x hx
    refine ⟨s y - s z, ?_, ⟨(y-z, z), ?_⟩, ?_⟩
    · rw [map_sub, sec, sec]
    · dsimp only
      rw [sub_add_cancel, sub_right_comm]
    · rw [map_sub]
      exact hf _ _ e
  have step {A E r} (h : Lifts A E r) : Lifts (A+A) (next E) (r+r) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨u, hu, eu, nu⟩ := h _ hx
    obtain ⟨v, hv, ev, nv⟩ := h _ hy
    refine ⟨u+v, by rw [map_add, hu, hv], ?_, ?_⟩
    · refine ⟨_, Set.add_mem_add eu ev, _, ⟨(x, y), rfl⟩, ?_⟩
      dsimp only
      abel
    · rw [map_add]
      exact (norm_add_le ..).trans (add_le_add nu nv)
  rintro x ⟨hx, h4⟩
  obtain ⟨z, hz, ez, nz⟩ := step (step start) x h4
  have zero : z = 0 := by
    by_contra ne
    have mem : z ∈ F := ⟨⟨_, ⟨x, hx, rfl⟩, _, ez, add_sub_cancel ..⟩, ne⟩
    exact (hχ ⟨_, mem⟩).not_ge (nz.trans (by norm_num))
  rw [zero, map_zero] at hz
  exact hz.symm

/-- Cost of the complement property. Use with `A` contained (at least
approximately) in `D`. Note the stronger disjointness, giving
direct additivity of volumes even with `B+B`; in particular the error
of `B` will be controlled too. -/
@[expose] public def SplitCost (W : Type*) [AddCommGroup W] (c : ℝ) : Prop :=
  ∀ A D : Body W, ∃ B ≤ D + D, A.meet (B+B) = 0 ∧
    D.vol ≤ c + (A+A).vol + B.vol

/-- Body complement via low-carry lift. -/
public theorem splitCost_of_section
    (π : L →+ W) (s : W → L) (sec : RightInverse s π)
    {m : ℕ} (hm : 0 < m) (h : FewAdd m s) :
    SplitCost W (Real.log (↑(64 * m^7 : ℕ))) := by
  intro A D
  obtain ⟨B, hB, disj, card⟩ := split_aux π s sec hm h (A+A) D
  refine ⟨B, hB, le_antisymm disj (Body.nonneg _), ?_⟩
  have vol (X : Body W) : X.vol = Real.log (Nat.card X) := by
    simp [Body.vol, logSize, ← Nat.card_coe_set_eq]
  rw [vol, vol, vol]
  exact ((log_nat_mono card).trans (log_nat_mul_le ..)).trans
    (add_le_add (log_nat_mul_le ..) le_rfl)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
