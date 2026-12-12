module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.PIMath
public import OAI.NumberTheory.Transcendence.Eff.Galois
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-!
# Oracle operations from elimination

Besides vanishing ideals via graph projection, deduce equality testing and
algorithms for fractions.
-/

namespace OAI.NumberTheory.Transcendence.Effective

namespace PIMath

open MvPolynomial

variable [EnumQbar]

local macro "TUP " ι:ident ppSpace x:ident ", " t:term : term =>
  `(ALL ($ι:ident : Type) [Fintype $ι] [ERep $ι] ($x:ident : $ι → ℂ),
      finData $ι ⟶ₑ $t)

lemma coord : Can (TUP ι x, INPUT i, inPI x (x i)) := by
  eff_intro ι _ _ x _ i
  eff_use (X i, 1)
  · eff
  · simp

lemma alg : Can (TUP ι x, INPUT z : qbar, inPI x z) := by
  eff_intro ι _ _ x _ z
  eff_use (C z, 1)
  · eff
  · simp

lemma add : Can (TUP ι x, ALL a b, inPI x a ⟶ₑ inPI x b ⟶ₑ inPI x (a + b)) := by
  eff_intro ι _ _ x _ a b ha hb
  eff_obtain p hp := ha
  eff_obtain q hq := hb
  eff_use (p.1 * q.2 + p.2 * q.1, p.2 * q.2)
  · eff
  · simp only [map_add, map_mul]
    rw [hp.2, hq.2, div_add_div _ _ hp.1 hq.1]
    exact ⟨mul_ne_zero hp.1 hq.1, rfl⟩

lemma neg : Can (TUP ι x, ALL a, inPI x a ⟶ₑ inPI x (-a)) := by
  eff_intro ι _ _ x _ a ha
  eff_obtain p hp := ha
  eff_use (-p.1, p.2)
  · eff
  · simp [hp.1, hp.2, neg_div]

lemma mul : Can (TUP ι x, ALL a b, inPI x a ⟶ₑ inPI x b ⟶ₑ inPI x (a * b)) := by
  eff_intro ι _ _ x _ a b ha hb
  eff_obtain p hp := ha
  eff_obtain q hq := hb
  eff_use (p.1 * q.1, p.2 * q.2)
  · eff
  · simp only [map_mul]
    rw [hp.2, hq.2, div_mul_div_comm]
    exact ⟨mul_ne_zero hp.1 hq.1, rfl⟩

lemma eval : Can (TUP ι x, PIOracle x ⟶ₑ TUP κ y,
    (INPUT j, inPI x (y j)) ⟶ₑ INPUT p : Poly κ, inPI x (aeval y p)) := by
  eff_intro ι _ _ x _ _ κ _ _ y _ _
  eff_apply Mv.can_induction qbar κ (fun p => inPI x (aeval y p))
  · rw [map_zero]
    eff_apply alg _ x (0 : qbar) <;> eff
  · eff_intro z
    rw [aeval_C]
    eff_apply alg _ x z <;> eff
  · eff_intro p q _ _
    rw [map_add]
    eff_apply add <;> eff
  · eff_intro p i _
    rw [map_mul, aeval_X]
    eff_apply mul <;> eff

variable [Eliminate]

lemma oracle : Can (TUP ι x, PIOracle x ⟶ₑ TUP κ y,
    (INPUT j, inPI x (y j)) ⟶ₑ ALL K, coeffData K ⟶ₑ oracleK K y) := by
  eff_intro ι _ _ x _ h κ _ _ y hk g K hK
  eff_obtain l hl := h
  eff_obtain m hm := hk eff_snd
  eff_obtain k hk' := hK
  have hle : K ≤ qbar := hk' ▸ coeffField_le k
  eff_obtain p hp : FIND p, Graph p x y
  · eff_apply can_choose_find κ (fun _ => Poly ι × Poly ι)
      (fun j pq => aeval x pq.2 ≠ 0 ∧ y j = aeval x pq.1 / aeval x pq.2)
    · eff
    · eff_apply g
  rw [oracleK, ← elimination hl hp hm hle]
  eff_apply Eliminate.can K κ (Index ι κ) (equations l p m) right
  all_goals eff (unfoldVal := equations) (unfoldVal := right) (unfoldVal := aux)

lemma indep : Can (TUP ι x, PIOracle x ⟶ₑ TUP κ y,
    (INPUT j, inPI x (y j)) ⟶ₑ ALL K, coeffData K ⟶ₑ getE (AlgebraicIndependent K y)) := by
  eff_intro ι _ _ x _ _ κ _ _ y _ _ K _
  eff_obtain l hl : oracleK K y
  · eff_apply oracle _ x <;> eff
  rw [algebraicIndependent_iff_injective_aeval, RingHom.injective_iff_ker_eq_bot,
    ← periodIdeal, ← hl, Ideal.span_eq_bot]
  eff_change getE (∀ p ∈ l, p = 0)
  eff

omit [EnumQbar] [Eliminate] in
lemma nonempty_iff (s : Set (Empty → ℂ)) :
    s.Nonempty ↔ vanIdeal qbar s = ⊥ := by
  constructor
  · rintro ⟨x,hx⟩
    apply bot_unique
    intro p hp
    obtain ⟨a,rfl⟩ := (isEmptyAlgEquiv ..).symm.surjective p
    have h := (mem_vanIdeal.mp hp) x hx
    rw [isEmptyAlgEquiv_symm_apply, aeval_C] at h
    have : a = 0 := (algebraMap _ ℂ).injective (h.trans (map_zero _).symm)
    simp [this]
  · intro h
    by_contra h'
    have : (1 : Poly Empty) ∈ vanIdeal qbar s :=
      mem_vanIdeal.mpr fun x hx => (h' ⟨x,hx⟩).elim
    rw [h] at this
    exact one_ne_zero this

lemma decide_nonempty : Can (ALL (ι : Type) [Fintype ι] [ERep ι], finData ι ⟶ₑ
    INPUT l : List (Poly ι),
      getE (Set.Nonempty {x : ι → ℂ | ∀ p ∈ l, aeval x p = 0})) := by
  eff_intro ι _ _ _ l
  eff_obtain m hm := Eliminate.can qbar Empty ι l Empty.elim
  · eff
  · eff
  · eff
  · eff
  · eff
  rw [← Set.image_nonempty (f := fun x => x ∘ Empty.elim), nonempty_iff,
    ← hm, Ideal.span_eq_bot]
  eff_change getE (∀ p ∈ m, p = 0)
  eff

omit [EnumQbar] [Eliminate] in
lemma nonempty_inverse {ι} (x : ι → ℂ) (p : Poly ι) (l : List (Poly ι))
    (hl : Ideal.span {a | a ∈ l} = periodIdeal qbar x) :
    Set.Nonempty {y : ι ⊕ Unit → ℂ |
      ∀ q ∈ (X (.inr ()) * rename Sum.inl p - 1) :: l.map (rename Sum.inl), aeval y q = 0}
      ↔ aeval x p ≠ 0 := by
  simp only [Set.Nonempty, Set.mem_ofPred_eq, List.forall_mem_cons, List.forall_mem_map,
    map_sub, map_mul, map_one, aeval_X, aeval_rename, sub_eq_zero]
  constructor
  · rintro ⟨y,hy,hl'⟩ h
    have le : periodIdeal qbar x ≤ periodIdeal qbar (y ∘ Sum.inl) :=
      hl ▸ Ideal.span_le.mpr hl'
    have : aeval (y ∘ Sum.inl) p = 0 := le h
    rw [this,mul_zero] at hy
    exact zero_ne_one hy
  · intro h
    exact ⟨Sum.elim x (fun _ => (aeval x p)⁻¹), inv_mul_cancel₀ h, fun q hq =>
      show q ∈ periodIdeal qbar x from hl ▸ Ideal.subset_span hq⟩

lemma zero_test : Can (TUP ι x, PIOracle x ⟶ₑ
    ALL a, inPI x a ⟶ₑ getE (a = 0)) := by
  eff_intro ι _ _ x _ h a ha
  eff_obtain l hl := h
  eff_obtain p hp := ha
  rw [hp.2, div_eq_iff hp.1, zero_mul,
    ← not_ne_iff, ← nonempty_inverse x p.1 l hl]
  eff_apply eff_not
  eff_apply decide_nonempty <;> eff

lemma eq : Can (TUP ι x, PIOracle x ⟶ₑ
    ALL a b, inPI x a ⟶ₑ inPI x b ⟶ₑ getE (a = b)) := by
  eff_intro ι _ _ x _ _ a b _ _
  rw [← sub_eq_zero, sub_eq_add_neg]
  eff_apply zero_test _ x <;> eff [add, neg]

lemma inv : Can (TUP ι x, PIOracle x ⟶ₑ
    ALL a, inPI x a ⟶ₑ inPI x a⁻¹) := by
  eff_intro ι _ _ x _ _ a ha
  eff_cases h : a = 0
  · eff_apply zero_test _ x <;> eff
  · rw [h,inv_zero]
    eff_apply alg _ x (0 : qbar) <;> eff
  eff_obtain p hp := ha
  eff_use (p.2, p.1)
  · eff
  · rw [hp.2,inv_div]
    exact ⟨fun he => h (by rw [hp.2,he,zero_div]), rfl⟩

end PIMath

public theorem PIAPI.assemblyStep [EnumQbar] [Eliminate] : PIAPI :=
  ⟨PIMath.coord, PIMath.alg, PIMath.add, PIMath.neg, PIMath.mul, PIMath.inv, PIMath.eq,
    PIMath.eval, PIMath.oracle, PIMath.indep⟩

end OAI.NumberTheory.Transcendence.Effective
