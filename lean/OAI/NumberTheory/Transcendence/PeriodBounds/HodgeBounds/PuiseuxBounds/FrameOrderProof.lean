module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrder

/-!
# Size of the frame group

Over a nonempty lower-level word, invertibility of a matrix depends
only on the lower part. So the higher parts give a chart on the fiber.
Credits also: the simple total cardinal estimate below adapts
`card_GL` in the odd zeta formalization (short, avoiding a large import).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Matrix Function

local notation "p" => Digit.val

section
variable [Digit] (I : Type) [Fintype I] [DecidableEq I] {n m : ℕ}

private theorem reflect_unit (pos : 0 < m) (h : m ≤ n) (x : DigitRing n)
    (hx : IsUnit (DigitRing.low h x)) : IsUnit x := by
  rw [DigitRing.low_apply, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff pos] at hx
  rwa [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (pos.trans_le h)]

private theorem dip_chart (pos : 0 < m) (h : m ≤ n) :
    Bijective fun g : Dip I n =>
      (Dip.drop I h g, fun i j => DigitRing.cut m (n - m) (g.val i j)) := by
  let e := DigitRing.chart m (n - m) (Nat.add_sub_of_le h).symm
  constructor
  · intro g g' eq
    refine Units.ext (Matrix.ext (fun i j => e.injective ?_))
    exact Prod.ext (congrArg (fun t => t.1.val i j) eq) (congrArg (fun t => t.2 i j) eq)
  · rintro ⟨g, y⟩
    let a : Matrix I I (DigitRing n) := of fun i j => e.symm (g.val i j, y i j)
    have ha : (DigitRing.low h).mapMatrix a = g.val :=
      Matrix.ext fun i j => congrArg Prod.fst (e.apply_symm_apply _)
    have u : IsUnit a := by
      rw [Matrix.isUnit_iff_isUnit_det]
      apply reflect_unit pos h
      rw [RingHom.map_det, ha, ← Matrix.isUnit_iff_isUnit_det]
      exact g.isUnit
    exact ⟨u.unit, Prod.ext (Units.ext ha) (funext fun i => funext fun j =>
      congrArg Prod.snd (e.apply_symm_apply _))⟩

private theorem dip_surj (h : m ≤ n) : Surjective (Dip.drop I h) := by
  intro g
  rcases m.eq_zero_or_pos with rfl | pos
  · have : Subsingleton (DigitRing 0) := by unfold DigitRing; rw [pow_zero]; infer_instance
    exact ⟨1, Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)⟩
  obtain ⟨u, e⟩ := (dip_chart I pos h).2 (g, 0)
  exact ⟨u, congrArg Prod.fst e⟩

omit [DecidableEq I] in
private theorem dip_dim (k : ℕ) :
    Nat.card (I → I → DigitRing k) = p ^ (k * Fintype.card I ^ 2) := by
  simp only [Nat.card_fun, DigitRing, Nat.card_zmod, ← pow_mul, sq, ← Nat.card_eq_fintype_card,
    Nat.mul_assoc]

private theorem dip_ratio (pos : 0 < m) (h : m ≤ n) :
    Nat.card (Dip I n) = Nat.card (Dip I m) * p ^ ((n - m) * Fintype.card I ^ 2) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (dip_chart I pos h)), Nat.card_prod, dip_dim]

private theorem dip_ker (pos : 0 < m) (h : m ≤ n) :
    Nat.card (Dip.drop I h).ker = p ^ ((n - m) * Fintype.card I ^ 2) := by
  have key := Subgroup.card_mul_index (Dip.drop I h).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (dip_surj I h), Subgroup.card_top,
      mul_comm, dip_ratio I pos h] at key
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos key

private theorem dip_card (n : ℕ) :
    Nat.card (Dip I n) ≤ p ^ (n * Fintype.card I ^ 2) := by
  rw [← dip_dim]
  change _ ≤ Nat.card (Matrix I I (DigitRing n))
  exact Nat.card_le_card_of_injective Units.val (fun _ _ => Units.ext)

end

public theorem DipFacts.of_prerequisites : DipFacts where
  card := dip_card
  surj := dip_surj
  ratio := dip_ratio
  ker := dip_ker
  sub := by
    intro _ i _ _ _ _ pos h H hk
    rw [← dip_ker i pos h]
    exact Subgroup.card_dvd_of_le hk
  group := by intro _ i _ _ _ _ pos h; exact IsPGroup.of_card (dip_ker i pos h)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
