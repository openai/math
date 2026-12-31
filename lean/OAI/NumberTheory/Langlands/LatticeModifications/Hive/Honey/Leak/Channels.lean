module

public import OAI.NumberTheory.Langlands.LatticeModifications.StringStep
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge

/-!
# The two inclusions in split coordinates

Across a single growth jump the columns B grow into A. But with
an operator T deep in the component undergoing change, we have also
T A contained in B. This file provides general transport of these two
inclusions through the representation packing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak

open Matrix FieldSetup Fr

variable {p : Nat.Primes}

local notation "sc" => GeneralLinearGroup.scalar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}

section

open Coil

variable {r : Type} [Fintype r] [DecidableEq r] {d : ℝ}
  {T A B A' B' : Fr p r}

def Gap (d : ℝ) (T A B : Fr p r) : Prop :=
  SubAt d B A ∧ SubAt d (T * A) B

lemma Gap.left (g : Gap d T A B) {U} (c : Commute T U) :
    Gap d T (U*A) (U*B) := by
  rw [Gap, c.left_comm]
  exact ⟨g.1.left _, g.2.left _⟩

lemma Gap.both (g : Gap d T A B) (ga : Mate d A A') (gb : Mate d B B') :
    Gap d T A' B' :=
  ⟨gb.2.trans (g.1.trans ga.1), (ga.2.left _).trans (g.2.trans gb.1)⟩

lemma Gap.turn {k : ℤ} (g : Gap (d / (p : ℝ)^k) T A B) :
    Gap d (twist p k T) (twist p k A) (twist p k B) := by
  have ne : (p : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rwa [Gap, ← map_mul, ← mul_div_cancel₀ d (zpow_ne_zero k ne), twist_subAt, twist_subAt]

lemma gap_self (A : Fr p r) {c : (FrameC p)ˣ} (hc : IsInt d c.val) :
    Gap d (sc _ c) A A :=
  ⟨.refl _, (duo_self hc A).1⟩

lemma gap_one : Gap d 1 A B ↔ Mate d A B := by simp [Gap, Mate, and_comm]

end

variable [HaveBridge]

variable {d : ℝ} {x y : S.Rows (FrameC p) × S.Rows (FrameC p)} {T : Fr p S.Main}

def Split (l : S.Scope p) (T : Fr p S.Main) (c : S.Emb → (FrameC p)ˣ) : Prop :=
  (l.Bf * T * l.Bf⁻¹).val = diagonal (fun i => (c (S.idxEmb i.2.2)).val)

omit [HaveBridge] in
lemma split_one (l : S.Scope p) : Split l 1 1 := by simp [Split]

private lemma sub_channel {c} (h : Split l T c)
    (hxy : ∀ b e, SubAt d (sc _ (c e) * S.select b x e) (S.select b y e)) :
    SubAt d (T * l.combine x) (l.combine y) := by
  let U := l.Bf * T * l.Bf⁻¹
  have comm (z) : S.splitW z * U = U * S.splitW z := by
    ext i j
    rw [Units.val_mul, Units.val_mul U, h, mul_diagonal, diagonal_mul, splitW_apply]
    split
    · rename_i eq
      rw [eq.2, mul_comm]
    · rw [zero_mul, mul_zero]
  have e : (l.combine y)⁻¹ * (T * l.combine x) =
      l.Bf⁻¹ * (U * S.splitW (y⁻¹ * x)) * l.Bf := by
    rw [map_mul, ← mul_assoc U, ← comm, map_inv]
    change (l.Bf⁻¹ * S.splitW y * l.Bf⁻¹⁻¹)⁻¹ *
      (T * (l.Bf⁻¹ * S.splitW x * l.Bf⁻¹⁻¹)) = _
    simp [U, mul_assoc]
  rw [SubAt, e, Units.val_mul, Units.val_mul]
  refine ((l.bridge.intInv d).mul ?_).mul (l.bridge.int d)
  intro i j
  rw [Units.val_mul, h, diagonal_mul, splitW_apply]
  split
  · rw [map_mul, map_inv]
    exact (scale_subAt.mp (hxy i.1 (S.idxEmb i.2.2))) i.2.1 j.2.1
  · rw [mul_zero]; exact isInt_zero

lemma channel {c} (h : Split l T c)
    (hxy : ∀ b e, Gap d (sc _ (c e)) (S.select b x e) (S.select b y e)) :
    Gap d T (l.combine x) (l.combine y) := by
  refine ⟨?_, sub_channel h (fun b e => (hxy b e).2)⟩
  rw [← one_mul (l.combine y)]
  exact sub_channel (split_one l) (fun b e => by simpa using (hxy b e).1)

open Cursor Coil Scope.Plate

variable {a : S.QuakeShape} {s : Bool} {X : l.Plate a s}

private lemma boundary (hx : X.Realized) (k : ℤ) :
    Mate d (X.mainAt (k,0,0)) (X.mainAt (k+1, Fin.last _, Fin.last _)) := by
  rw [mainAt, mainAt, twist_add, l.bridge.twist_combine 1, zpow_one, ← gap_one,
    ← map_one (twist (ι := S.Main) p k)]
  refine (channel (split_one l) ?_).turn
  intro b e
  rw [Pi.one_apply, map_one, gap_one]
  cases b
  · exact hx.start _ e
  · exact ⟨contragredient_subAt (hx.start _ e).2, contragredient_subAt (hx.start _ e).1⟩
  · exact .refl _
  · exact .refl _

/-- Align columns from any two cursor readings (assuming there's a leg). -/
lemma align (hx : X.Realized) (i : (a.profile s).Leg) {dial v z w}
    (hz : Read (a.arr s) p dial v z) (hw : Read (a.arr s) p dial v w) :
    Mate d (X.mainAt z) (X.mainAt w) := by
  wlog h : z.1 ≤ w.1 generalizing z w
  · exact (this hw hz (le_of_not_ge h)).symm
  obtain ⟨k,u,U⟩ := z
  obtain ⟨m,w,W⟩ := w
  change k ≤ m at h
  obtain ⟨az,bz⟩ := hz
  obtain ⟨aw,bw⟩ := hw
  dsimp only at az bz aw bw
  obtain rfl | lt := h.eq_or_lt
  · rw [az.uniq aw, bz.uniq bw]
    exact .refl _
  obtain ⟨rfl,rfl⟩ := az.eq_zero_last aw lt
  obtain ⟨rfl,rfl⟩ := bz.eq_zero_last bw lt
  have : m = k + 1 := by
    specialize az i
    specialize aw i
    omega
  subst m
  exact boundary hx k

section Edge

omit [HaveBridge]

open MGL

variable {n : ℕ} {E : Type} {q : Step n E}
  {f g : Fr p (Fin n)} {z c : (FrameC p)ˣ} {e : E}
  {m n' : Gauge n E (FrameC p)}

lemma Gap.dual (h : Gap d (sc _ c) f g) :
    Gap d (sc _ c) (contragredient g) (contragredient f) := by
  refine ⟨contragredient_subAt h.1, ?_⟩
  rw [scale_subAt, ← map_inv, ← map_mul, contragredient_apply, _root_.mul_inv_rev, inv_inv]
  exact fun i j => scale_subAt.mp h.2 j i

/-- Step on adapted coordinates: changed embedding accepts coefficients divisible by
the tag, others accept all integral coefficients. -/
lemma down
    (h : q.Modifies z (Coset.mk (AinfC p) m) (Coset.mk (AinfC p) n'))
    (hd : q.down = true) (hz : IsInt d z.val) (hc : IsInt d c.val)
    (he : e = q.factor → IsInt d (c/z).val) :
    Gap d (sc _ c) (m e) (n' e) := by
  classical
  obtain ⟨u,h₁,h₂⟩ := h
  refine Gap.both ?_ (Coset.mk_eq_mate h₁ ..) (Coset.mk_eq_mate h₂ ..)
  rw [Pi.mul_apply]
  have hh : Gap d (sc _ c) 1 (q.diag z e) := by
    constructor
    · rw [SubAt, inv_one, one_mul]
      change IntM d (Gauge.matrix (q.diag z) e)
      rw [Step.matrix_diag, ite_eq_left hd]
      intro i j
      rw [diagonal_apply]
      split_ifs
      exacts [hz, isInt_one, isInt_zero]
    · rw [scale_subAt, mul_one, ← Pi.inv_apply, ← Step.diag_rev]
      change IntM d (_ • Gauge.matrix (q.rev.diag z) e)
      rw [Step.matrix_diag, ite_eq_right (by simp [hd])]
      intro i j
      rw [Matrix.smul_apply, smul_eq_mul, diagonal_apply]
      split_ifs with _ hi
      · exact he hi.1
      · rwa [mul_one]
      · rw [mul_zero]; exact isInt_zero
  simpa using hh.left (GeneralLinearGroup.scalar_commute c (u e))

lemma up
    (h : q.Modifies z (Coset.mk (AinfC p) m) (Coset.mk (AinfC p) n'))
    (hd : q.down = false) (hz : IsInt d z.val) (hc : IsInt d c.val)
    (he : e = q.factor → IsInt d (c/z).val) :
    Gap d (sc _ c) (n' e) (m e) := by
  obtain ⟨u,h₁,h₂⟩ := h
  refine down (q := q.rev) ⟨_,h₂,?_⟩ (by simp [hd]) hz hc he
  rwa [Step.diag_rev, mul_inv_cancel_right]

end Edge

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak
