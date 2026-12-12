module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffPi
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic

/-! # Semialgebraic arithmetic, effective descriptions

Tasks like `saAdd` mirror the classes like `SAAdd`.
Use `eff_unbox` to unfold them (`esa_eff` knows how to use them without).

For finite sums and products use an effective finite index set,
so e.g. `univ` will want the finset operations library.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

section

variable (Y : Type) [SACode Y]

def saAdd [Zero Y] [Add Y] := boxE[esaC (0 : Y) ∧ₑ esa (fun z : Y × Y => z.1 + z.2)]
def saMul [One Y] [Mul Y] := boxE[esaC (1 : Y) ∧ₑ esa (fun z : Y × Y => z.1 * z.2)]
def saNeg [Neg Y] := boxE[esa (fun y : Y => -y)]
def saInv [Inv Y] := boxE[esa (fun y : Y => y⁻¹)]

def saRing [Zero Y] [Add Y] [One Y] [Mul Y] [Neg Y] :=
  saAdd Y ∧ₑ saMul Y ∧ₑ saNeg Y

def saDist [Dist Y] := boxE[esa (fun z : Y × Y => dist z.1 z.2)]

end

def saSMul (R Y : Type) [SACode R] [SACode Y] [SMul R Y] :=
  boxE[esa (fun z : R × Y => z.1 • z.2)]

variable [ESABase]

namespace esa

/-! ## General operations -/


@[effect 950] theorem zero :
    Can (ECODE X Y, ALL [Zero Y] [Add Y], saAdd Y ⟶ₑ
      esa (fun _ : X => (0 : Y))) := by
  eff_intro X _ Y _ _ _ h
  eff_unbox at h
  esa_eff

@[effect 950] theorem one :
    Can (ECODE X Y, ALL [One Y] [Mul Y], saMul Y ⟶ₑ
      esa (fun _ : X => (1 : Y))) := by
  eff_intro X _ Y _ _ _ h
  eff_unbox at h
  esa_eff

@[effect 950] theorem add :
    Can (ECODE X Y, ALL [Zero Y] [Add Y], saAdd Y ⟶ₑ
      SAINPUT f g : X → Y, esa (fun x => f x + g x)) := by
  eff_intro X _ Y _ _ _ h
  eff_unbox at h
  esa_eff

@[effect 950] theorem mul :
    Can (ECODE X Y, ALL [One Y] [Mul Y], saMul Y ⟶ₑ
      SAINPUT f g : X → Y, esa (fun x => f x * g x)) := by
  eff_intro X _ Y _ _ _ h
  eff_unbox at h
  esa_eff

@[effect 950] theorem neg :
    Can (ECODE X Y, ALL [Neg Y], saNeg Y ⟶ₑ
      SAINPUT f : X → Y, esa (fun x => - f x)) := by
  eff_intro X _ Y _ _ h
  eff_unbox at h
  esa_eff

@[effect 950] theorem inv :
    Can (ECODE X Y, ALL [Inv Y], saInv Y ⟶ₑ
      SAINPUT f : X → Y, esa (fun x => (f x)⁻¹)) := by
  eff_intro X _ Y _ _ h
  eff_unbox at h
  esa_eff

@[effect 950] protected theorem dist :
    Can (ECODE X Y, ALL [Dist Y], saDist Y ⟶ₑ
      SAINPUT f g : X → Y, esa (fun x => dist (f x) (g x))) := by
  eff_intro X _ Y _ _ h
  eff_unbox at h
  esa_eff

@[effect 950] theorem smul :
    Can (ECODE X R Y, ALL [SMul R Y], saSMul R Y ⟶ₑ
      SAINPUT f : X → R, SAINPUT g : X → Y, esa (fun x => f x • g x)) := by
  eff_intro X _ R _ Y _ _ h
  eff_unbox at h
  esa_eff

@[effect] theorem sub :
    Can (ECODE X Y, ALL [SubNegMonoid Y],
      saAdd Y ⟶ₑ saNeg Y ⟶ₑ SAINPUT f g : X → Y,
      esa (fun x => f x - g x)) := by
  simp only [sub_eq_add_neg]
  esa_eff

@[effect] theorem div :
    Can (ECODE X Y, ALL [DivInvMonoid Y],
      saMul Y ⟶ₑ saInv Y ⟶ₑ SAINPUT f g : X → Y,
      esa (fun x => f x / g x)) := by
  simp only [div_eq_mul_inv]
  esa_eff

@[effect] theorem pow :
    Can (ECODE X Y, ALL [Monoid Y],
      saMul Y ⟶ₑ SAINPUT f : X → Y, INPUT n : ℕ,
      esa (fun x => f x ^ n)) := by
  eff_intro X _ Y _ _ _ f _
  eff_apply can_nat_induction
  · simp only [pow_zero]
    esa_eff
  · eff_intro n _
    simp only [pow_succ]
    esa_eff

@[effect] theorem nsmul :
    Can (ECODE X Y, ALL [AddMonoid Y],
      saAdd Y ⟶ₑ SAINPUT f : X → Y, INPUT n : ℕ,
      esa (fun x => n • f x)) := by
  eff_intro X _ Y _ _ _ f _
  eff_apply can_nat_induction
  · simp only [zero_smul]
    esa_eff
  · eff_intro n _
    simp only [succ_nsmul]
    esa_eff

omit [ESABase] in
private theorem intCases :
    Can (ALL A : ℤ → ETask,
      (INPUT n : ℕ, A n) ⟶ₑ (INPUT n, A (Int.negSucc n)) ⟶ₑ
      INPUT i, A i) := by
  eff_intro A pos neg (i,h)
  eff_change getE i.toNat ∧ₑ getE (-i).toNat at h
  eff_cases e : (-i).toNat = 0
  · eff
  · rw [show i = (i.toNat : ℤ) by omega]
    eff_apply pos
    eff
  · rw [show i = Int.negSucc ((-i).toNat - 1) by omega]
    eff_apply neg
    eff

@[effect] theorem zpow :
    Can (ECODE X Y, ALL [DivInvMonoid Y],
      saMul Y ⟶ₑ saInv Y ⟶ₑ SAINPUT f : X → Y, INPUT n : ℤ,
      esa (fun x => f x ^ n)) := by
  eff_intro X _ Y _ _ _ _ f _
  eff_apply intCases
  · simp only [zpow_natCast]
    esa_eff
  · simp only [zpow_negSucc]
    esa_eff

@[effect] theorem zsmul :
    Can (ECODE X Y, ALL [SubNegMonoid Y],
      saAdd Y ⟶ₑ saNeg Y ⟶ₑ SAINPUT f : X → Y, INPUT n : ℤ,
      esa (fun x => n • f x)) := by
  eff_intro X _ Y _ _ _ _ f _
  eff_apply intCases
  · simp only [natCast_zsmul]
    esa_eff
  · simp only [negSucc_zsmul]
    esa_eff

@[effect] theorem natCast :
    Can (ECODE X Y, ALL [NonAssocSemiring Y],
      saAdd Y ⟶ₑ saMul Y ⟶ₑ INPUT n : ℕ, esa (fun _ : X => (n : Y))) := by
  eff_intro X _ Y _ _ _ _ n
  esa_via fun _ => n • (1 : Y)
  · esa_eff
  · simp

@[effect 900] theorem ofNat :
    Can (ECODE X Y, ALL [NonAssocSemiring Y],
      saAdd Y ⟶ₑ saMul Y ⟶ₑ INPUT n : ℕ, ALL [n.AtLeastTwo],
      esa (fun _ : X => (OfNat.ofNat n : Y))) := by
  eff_intro X _ Y _ _ _ _ n _
  eff_change esa (fun _ : X => (n : Y))
  esa_eff

@[effect] theorem intCast :
    Can (ECODE X Y, ALL [NonAssocRing Y],
      saRing Y ⟶ₑ INPUT n : ℤ, esa (fun _ : X => (n : Y))) := by
  eff_intro X _ Y _ _ _ n
  esa_via fun _ => n • (1 : Y)
  · esa_eff
  · simp

@[effect] theorem ratCast :
    Can (ECODE X Y, ALL [DivisionRing Y],
      saRing Y ⟶ₑ saInv Y ⟶ₑ INPUT q : ℚ, esa (fun _ : X => (q : Y))) := by
  eff_intro X _ Y _ _ _ _ (q,h)
  eff_change getE q.num ∧ₑ getE q.den at h
  rw [Rat.cast_def]
  esa_eff

@[effect] protected theorem norm :
    Can (ECODE X Y, ALL [SeminormedAddGroup Y],
      saDist Y ⟶ₑ saAdd Y ⟶ₑ SAINPUT f : X → Y, esa (fun x => ‖f x‖)) := by
  eff_intro X _ Y _ _ _ _ f _
  esa_via fun x => dist (f x) 0
  · esa_eff
  · simp

universe u

@[effect] theorem list_sum :
    Can (ECODE X Y, ALL [AddMonoid Y] (ι : Type u) [ERep ι],
      saAdd Y ⟶ₑ ALL f : X → ι → Y, INPUT l : List ι,
      (INPUT i : ι, ALL _ : i ∈ l, esa (fun x => f x i)) ⟶ₑ
      esa (fun x => (l.map (f x)).sum)) := by
  eff_intro X _ Y _ _ ι _ _ f
  eff_list_induction i l ih
  · simp only [List.map_nil, List.sum_nil]
    esa_eff
  eff_intro a
  simp only [List.map_cons, List.sum_cons]
  eff_have := a i (List.mem_cons_self ..)
  · eff
  eff_have := ih
  · eff_intro j hj
    eff_apply a j (List.mem_cons_of_mem _ hj)
    eff
  esa_eff

@[effect] theorem finset_sum :
    Can (ECODE X Y, ALL [AddCommMonoid Y] (ι : Type u) [ERep ι],
      saAdd Y ⟶ₑ ALL f : X → ι → Y, INPUT s : Finset ι,
      (INPUT i : ι, ALL _ : i ∈ s, esa (fun x => f x i)) ⟶ₑ
      esa (fun x => ∑ i ∈ s, f x i)) := by
  eff_intro X _ Y _ _ ι _ _ f (s,h) a
  obtain ⟨m,nd⟩ := s
  eff_obtain l hl := h
  change (l : Multiset ι) = m at hl
  subst m
  eff_apply list_sum X Y ι f l
  · eff
  · eff
  · eff_apply a eff_stop

@[effect] theorem list_prod :
    Can (ECODE X Y, ALL [Monoid Y] (ι : Type u) [ERep ι],
      saMul Y ⟶ₑ ALL f : X → ι → Y, INPUT l : List ι,
      (INPUT i : ι, ALL _ : i ∈ l, esa (fun x => f x i)) ⟶ₑ
      esa (fun x => (l.map (f x)).prod)) := by
  eff_intro X _ Y _ _ ι _ _ f
  eff_list_induction i l ih
  · simp only [List.map_nil, List.prod_nil]
    esa_eff
  eff_intro a
  simp only [List.map_cons, List.prod_cons]
  eff_have := a i (List.mem_cons_self ..)
  · eff
  eff_have := ih
  · eff_intro j hj
    eff_apply a j (List.mem_cons_of_mem _ hj)
    eff
  esa_eff

@[effect] theorem finset_prod :
    Can (ECODE X Y, ALL [CommMonoid Y] (ι : Type u) [ERep ι],
      saMul Y ⟶ₑ ALL f : X → ι → Y, INPUT s : Finset ι,
      (INPUT i : ι, ALL _ : i ∈ s, esa (fun x => f x i)) ⟶ₑ
      esa (fun x => ∏ i ∈ s, f x i)) := by
  eff_intro X _ Y _ _ ι _ _ f (s,h) a
  obtain ⟨m,nd⟩ := s
  eff_obtain l hl := h
  change (l : Multiset ι) = m at hl
  subst m
  eff_apply list_prod X Y ι f l
  · eff
  · eff
  · eff_apply a eff_stop

end esa

/-! ## Negative or inverse via graph -/

theorem saNeg.of_add :
    Can (ECODE Y, ALL [AddGroup Y],
      saQuant Y ⟶ₑ saEq Y ⟶ₑ saAdd Y ⟶ₑ saNeg Y) := by
  eff_intro Y _ _ _ _ _
  eff_unbox
  eff_apply esa.of_graph
  · eff
  esa_via fun z => z.1 + z.2 = 0
  · esa_eff
  · simp only [neg_eq_iff_add_eq_zero]

theorem saInv.of_ring :
    Can (ECODE Y, ALL [DivisionRing Y],
      saQuant Y ⟶ₑ saEq Y ⟶ₑ saAdd Y ⟶ₑ saMul Y ⟶ₑ saInv Y) := by
  eff_intro Y _ _ _ _ _ _
  eff_unbox
  eff_apply esa.of_graph
  · eff
  esa_via fun z => (z.1 = 0 ∧ z.2 = 0) ∨ z.1 * z.2 = 1
  · esa_eff
  · ext ⟨x,y⟩
    dsimp only
    constructor
    · rintro (⟨h,k⟩|h)
      · simp [h,k]
      · exact inv_eq_of_mul_eq_one_right h
    · intro e
      rcases eq_or_ne x 0 with rfl|h
      · simp [← e]
      · simp [← e,h]

omit [ESABase] in
@[effect 800] theorem saSMul.self :
    Can (ECODE Y, ALL [One Y] [Mul Y], saMul Y ⟶ₑ saSMul Y Y) := by
  eff_intro Y _ _ _ h
  eff_unbox at h
  eff_apply h eff_snd

/-! ## Real numbers -/

@[effect] theorem saAdd.real : Can (saAdd ℝ) := by
  eff_unbox
  esa_eff

@[effect] theorem saMul.real : Can (saMul ℝ) := by
  eff_unbox
  esa_eff

@[effect] theorem saNeg.real : Can (saNeg ℝ) := by
  eff [of_add]

@[effect] theorem saInv.real : Can (saInv ℝ) := by
  eff [of_ring]

namespace esa

@[effect] protected theorem min :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => min (f x) (g x))) := by
  simp only [min_def]
  esa_eff

@[effect] protected theorem max :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => max (f x) (g x))) := by
  simp only [max_def]
  esa_eff

@[effect] protected theorem abs :
    Can (ECODE X, SAINPUT f : X → ℝ, esa (fun x => |f x|)) := by
  eff_intro X _ f _
  eff_change esa (fun x => max (f x) (-f x))
  esa_eff

@[effect] theorem sqrt : Can (esa Real.sqrt) := by
  eff_apply real_graph
  esa_via fun z => (0 ≤ z.2 ∧ z.1 = z.2^2) ∨ (z.1 ≤ 0 ∧ z.2 = 0)
  · esa_eff
  · ext ⟨x,y⟩
    dsimp only
    constructor
    · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
      · exact Real.sqrt_sq h
      · exact Real.sqrt_eq_zero_of_nonpos h
    · rintro rfl
      rcases le_total 0 x with h|h
      · exact .inl ⟨Real.sqrt_nonneg _, (Real.sq_sqrt h).symm⟩
      · exact .inr ⟨h, Real.sqrt_eq_zero_of_nonpos h⟩

theorem of_sublevel :
    Can (ECODE X, ALL f : X → ℝ,
      esa (fun z : X × ℝ => f z.1 ≤ z.2) ⟶ₑ esa f) := by
  eff_intro X _ f _
  eff_apply real_graph
  esa_via fun z => ∀ t, f z.1 ≤ t ↔ z.2 ≤ t
  · esa_eff
  · ext z
    exact ⟨fun h => le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl),
      fun e => by rw [e]; simp⟩

end esa

@[effect] theorem saDist.real : Can (saDist ℝ) := by
  eff_unbox
  simp only [Real.dist_eq]
  esa_eff

/-! ## Complex numbers -/

omit [ESABase] in
theorem esa.of_re_im :
    Can (ECODE X, ALL f : X → ℂ,
      esa (fun x => (f x).re) ⟶ₑ esa (fun x => (f x).im) ⟶ₑ esa f) := by
  eff_intro X _ f _ _
  eff_change esa (fun x => Complex.mk (f x).re (f x).im)
  eff

@[effect] theorem saAdd.complex : Can (saAdd ℂ) := by
  eff_unbox
  eff_split
  · eff_apply esa.of_re_im <;> simp <;> esa_eff
  · eff_apply esa.of_re_im <;> simp only [Complex.add_re, Complex.add_im] <;> esa_eff

@[effect] theorem saMul.complex : Can (saMul ℂ) := by
  eff_unbox
  eff_split
  · eff_apply esa.of_re_im <;> simp <;> esa_eff
  · eff_apply esa.of_re_im <;> simp only [Complex.mul_re, Complex.mul_im] <;> esa_eff

@[effect] theorem saNeg.complex : Can (saNeg ℂ) := by
  eff [of_add]

@[effect] theorem saInv.complex : Can (saInv ℂ) := by
  eff [of_ring]

@[effect] theorem saSMul.real_complex : Can (saSMul ℝ ℂ) := by
  eff_unbox
  simp only [Complex.real_smul]
  esa_eff

@[effect] theorem esa.complex_I : Can (esaC Complex.I) := by
  eff_apply of_re_im <;> simp <;> esa_eff

open scoped ComplexConjugate in
@[effect] theorem esa.conj :
    Can (ECODE X, SAINPUT f : X → ℂ, esa (fun x => conj (f x))) := by
  eff_intro X _ f _
  eff_apply of_re_im <;> simp <;> esa_eff

@[effect] theorem esa.normSq :
    Can (ECODE X, SAINPUT f : X → ℂ, esa (fun x => Complex.normSq (f x))) := by
  simp only [Complex.normSq_apply]
  esa_eff

@[effect] theorem saDist.complex : Can (saDist ℂ) := by
  eff_unbox
  simp only [dist_eq_norm, Complex.norm_def]
  esa_eff

/-! ## Products -/

omit [ESABase] in
theorem esa.of_fst_snd :
    Can (ECODE X Y Z, ALL f : X → Y × Z,
      esa (fun x => (f x).1) ⟶ₑ esa (fun x => (f x).2) ⟶ₑ esa f) := by
  eff_intro X _ Y _ Z _ f _ _
  eff_change esa (fun x => ((f x).1, (f x).2))
  eff

@[effect] theorem saAdd.prod :
    Can (ECODE X Y, ALL [Zero X] [Add X] [Zero Y] [Add Y],
      saAdd X ⟶ₑ saAdd Y ⟶ₑ saAdd (X × Y)) := by
  eff_intro X _ Y _ _ _ _ _ _ _
  eff_unbox
  eff_split <;> eff_apply esa.of_fst_snd <;> simp <;> esa_eff

@[effect] theorem saMul.prod :
    Can (ECODE X Y, ALL [One X] [Mul X] [One Y] [Mul Y],
      saMul X ⟶ₑ saMul Y ⟶ₑ saMul (X × Y)) := by
  eff_intro X _ Y _ _ _ _ _ _ _
  eff_unbox
  eff_split <;> eff_apply esa.of_fst_snd <;> simp <;> esa_eff

@[effect] theorem saNeg.prod :
    Can (ECODE X Y, ALL [Neg X] [Neg Y],
      saNeg X ⟶ₑ saNeg Y ⟶ₑ saNeg (X × Y)) := by
  eff_intro X _ Y _ _ _ _ _
  eff_unbox
  eff_apply esa.of_fst_snd <;> simp <;> esa_eff

@[effect] theorem saInv.prod :
    Can (ECODE X Y, ALL [Inv X] [Inv Y],
      saInv X ⟶ₑ saInv Y ⟶ₑ saInv (X × Y)) := by
  eff_intro X _ Y _ _ _ _ _
  eff_unbox
  eff_apply esa.of_fst_snd <;> simp <;> esa_eff

@[effect] theorem saSMul.prod :
    Can (ECODE R X Y, ALL [SMul R X] [SMul R Y],
      saSMul R X ⟶ₑ saSMul R Y ⟶ₑ saSMul R (X × Y)) := by
  eff_intro R _ X _ Y _ _ _ _ _
  eff_unbox
  eff_apply esa.of_fst_snd <;> simp <;> esa_eff

@[effect] theorem saDist.prod :
    Can (ECODE X Y, ALL [PseudoMetricSpace X] [PseudoMetricSpace Y],
      saDist X ⟶ₑ saDist Y ⟶ₑ saDist (X × Y)) := by
  eff_intro X _ Y _ _ _ _ _
  eff_unbox
  simp only [Prod.dist_eq]
  esa_eff

@[effect] theorem saAdd.pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type)
      [∀ i, SACode (X i)] [∀ i, Zero (X i)] [∀ i, Add (X i)],
      (INPUT i, saAdd (X i)) ⟶ₑ saAdd (∀ i, X i)) := by
  eff_intro ι _ X _ _ _ _
  eff_unbox
  eff_split <;> eff_apply esa.pi <;> simp <;> esa_eff

@[effect] theorem saMul.pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type)
      [∀ i, SACode (X i)] [∀ i, One (X i)] [∀ i, Mul (X i)],
      (INPUT i, saMul (X i)) ⟶ₑ saMul (∀ i, X i)) := by
  eff_intro ι _ X _ _ _ _
  eff_unbox
  eff_split <;> eff_apply esa.pi <;> simp <;> esa_eff

@[effect] theorem saNeg.pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type)
      [∀ i, SACode (X i)] [∀ i, Neg (X i)],
      (INPUT i, saNeg (X i)) ⟶ₑ saNeg (∀ i, X i)) := by
  eff_intro ι _ X _ _ _
  eff_unbox
  eff_apply esa.pi
  simp
  esa_eff

@[effect] theorem saInv.pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type)
      [∀ i, SACode (X i)] [∀ i, Inv (X i)],
      (INPUT i, saInv (X i)) ⟶ₑ saInv (∀ i, X i)) := by
  eff_intro ι _ X _ _ _
  eff_unbox
  eff_apply esa.pi
  simp
  esa_eff

@[effect] theorem saSMul.pi :
    Can (ECODE R, ALL (ι : Type) [ERep ι] (X : ι → Type)
      [∀ i, SACode (X i)] [∀ i, SMul R (X i)],
      (INPUT i, saSMul R (X i)) ⟶ₑ saSMul R (∀ i, X i)) := by
  eff_intro R _ ι _ X _ _ _
  eff_unbox
  eff_apply esa.pi
  simp
  esa_eff

@[effect] theorem saDist.pi :
    Can (ALL (ι : Type) [ERep ι] [Fintype ι] (X : ι → Type)
      [∀ i, SACode (X i)] [∀ i, PseudoMetricSpace (X i)],
      listAll ι ⟶ₑ (INPUT i, saDist (X i)) ⟶ₑ saDist (∀ i, X i)) := by
  eff_intro ι _ _ X _ _ _ _
  eff_unbox
  eff_apply esa.of_sublevel
  esa_via fun z => 0 ≤ z.2 ∧ ∀ i, dist (z.1.1 i) (z.1.2 i) ≤ z.2
  · esa_eff
  · ext z
    exact ⟨fun h => (dist_pi_le_iff h.1).mpr h.2,
      fun h => ⟨dist_nonneg.trans h, (dist_pi_le_iff (dist_nonneg.trans h)).mp h⟩⟩

@[effect] theorem esa.single :
    Can (ECODE X, ALL (ι : Type) [ERep ι] [DecidableEq ι] (Y : ι → Type)
      [∀ i, SACode (Y i)] [∀ i, Zero (Y i)] [∀ i, Add (Y i)],
      decEqE ι ⟶ₑ (INPUT i, saAdd (Y i)) ⟶ₑ
      INPUT i : ι, SAINPUT f : X → Y i,
      esa (fun x => (Pi.single i (f x) : ∀ j, Y j))) := by
  unfold Pi.single
  esa_eff

@[effect] theorem saDist.subtype :
    Can (ECODE X, ALL [PseudoMetricSpace X],
      saDist X ⟶ₑ ALL p : X → Prop, saDist (Subtype p)) := by
  eff_intro X _ _ _ p
  eff_unbox
  eff_change esa (fun z : Subtype p × Subtype p => dist z.1.val z.2.val)
  esa_eff

/-! ## Sets, miscellaneous -/

namespace esa

/-- Fallback if matching the general conditional fails due to synthesizing a
non-matching decidability instance. -/
@[effect 800] theorem cond_classical :
    Can (ECODE X Y, SAINPUT p : X → Prop, SAINPUT f g : X → Y,
      esa (fun x => @ite _ (p x) (Classical.propDecidable _) (f x) (g x))) := by
  eff_intro X _ Y _ p _ f _ g _
  eff_apply cond X Y p f g (@ := fun _ => Classical.propDecidable _)
  all_goals eff

@[effect 800] theorem dif_classical :
    Can (ECODE X Y, SAINPUT p : X → Prop,
      ALL (f : ∀ x, p x → Y) (g : ∀ x, ¬ p x → Y),
      esa (fun z : Subtype p => f z.val z.property) ⟶ₑ
      esa (fun z : {x // ¬ p x} => g z.val z.property) ⟶ₑ
      esa (fun x => @dite _ (p x) (Classical.propDecidable _) (f x) (g x))) := by
  eff_intro X _ Y _ p _ f g _ _
  eff_apply dif X Y p f g (@ := fun _ => Classical.propDecidable _)
  all_goals eff

@[effect] theorem indicator :
    Can (ECODE X Y, ALL [Zero Y] [Add Y], saAdd Y ⟶ₑ
      ALL (Z : Type) (s : X → Set Z) (f : X → Z → Y) (g : X → Z),
        esa (fun x => g x ∈ s x) ⟶ₑ esa (fun x => f x (g x)) ⟶ₑ
        esa (fun x => (s x).indicator (f x) (g x))) := by
  unfold Set.indicator
  esa_eff

@[effect] theorem mem_ball :
    Can (ECODE X Y, ALL [PseudoMetricSpace Y], saDist Y ⟶ₑ
      SAINPUT f c : X → Y, SAINPUT r : X → ℝ,
      esa (fun x => f x ∈ Metric.ball (c x) (r x))) := by
  simp only [Metric.mem_ball]
  esa_eff

@[effect] theorem mem_closedBall :
    Can (ECODE X Y, ALL [PseudoMetricSpace Y], saDist Y ⟶ₑ
      SAINPUT f c : X → Y, SAINPUT r : X → ℝ,
      esa (fun x => f x ∈ Metric.closedBall (c x) (r x))) := by
  simp only [Metric.mem_closedBall]
  esa_eff

@[effect] theorem mem_sphere :
    Can (ECODE X Y, ALL [PseudoMetricSpace Y], saDist Y ⟶ₑ
      SAINPUT f c : X → Y, SAINPUT r : X → ℝ,
      esa (fun x => f x ∈ Metric.sphere (c x) (r x))) := by
  simp only [Metric.mem_sphere]
  esa_eff

@[effect] theorem mem_Icc :
    Can (ECODE X, SAINPUT f a b : X → ℝ,
      esa (fun x => f x ∈ Set.Icc (a x) (b x))) := by
  simp only [Set.mem_Icc]
  esa_eff

@[effect] theorem mem_Ioc :
    Can (ECODE X, SAINPUT f a b : X → ℝ,
      esa (fun x => f x ∈ Set.Ioc (a x) (b x))) := by
  simp only [Set.mem_Ioc]
  esa_eff

@[effect] theorem mem_Ico :
    Can (ECODE X, SAINPUT f a b : X → ℝ,
      esa (fun x => f x ∈ Set.Ico (a x) (b x))) := by
  simp only [Set.mem_Ico]
  esa_eff

@[effect] theorem mem_Ioo :
    Can (ECODE X, SAINPUT f a b : X → ℝ,
      esa (fun x => f x ∈ Set.Ioo (a x) (b x))) := by
  simp only [Set.mem_Ioo]
  esa_eff

@[effect] theorem mem_Ici :
    Can (ECODE X, SAINPUT f a : X → ℝ,
      esa (fun x => f x ∈ Set.Ici (a x))) := by
  simp only [Set.mem_Ici]
  esa_eff

@[effect] theorem mem_Ioi :
    Can (ECODE X, SAINPUT f a : X → ℝ,
      esa (fun x => f x ∈ Set.Ioi (a x))) := by
  simp only [Set.mem_Ioi]
  esa_eff

@[effect] theorem mem_Iic :
    Can (ECODE X, SAINPUT f a : X → ℝ,
      esa (fun x => f x ∈ Set.Iic (a x))) := by
  simp only [Set.mem_Iic]
  esa_eff

@[effect] theorem mem_Iio :
    Can (ECODE X, SAINPUT f a : X → ℝ,
      esa (fun x => f x ∈ Set.Iio (a x))) := by
  simp only [Set.mem_Iio]
  esa_eff

universe v

@[effect] theorem finset_sup :
    Can (ECODE X, ALL (ι : Type v) [ERep ι], INPUT s : Finset ι,
      ALL (h : s.Nonempty) (f : X → ι → ℝ),
      (INPUT i : ι, ALL _ : i ∈ s, esa (fun x => f x i)) ⟶ₑ
      esa (fun x => s.sup' h (f x))) := by
  eff_intro X _ ι _ s h f _
  eff_apply of_sublevel
  simp only [Finset.sup'_le_iff]
  esa_eff

@[effect] theorem finset_inf :
    Can (ECODE X, ALL (ι : Type v) [ERep ι], INPUT s : Finset ι,
      ALL (h : s.Nonempty) (f : X → ι → ℝ),
      (INPUT i : ι, ALL _ : i ∈ s, esa (fun x => f x i)) ⟶ₑ
      esa (fun x => s.inf' h (f x))) := by
  eff_intro X _ ι _ s h f _
  eff_apply of_sublevel
  simp only [Finset.inf'_le_iff]
  esa_eff

end esa

end OAI.NumberTheory.Transcendence.Effective
