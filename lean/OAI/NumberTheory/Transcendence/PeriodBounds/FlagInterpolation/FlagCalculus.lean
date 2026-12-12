module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
public import OAI.NumberTheory.PadicHodge.HodgeNumber
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# FlagInterpolation: elementary tape calculus

See `DigitBand`. Some similar lemmas exist e.g. on the complex tapes in `OAI.NumberTheory.Transcendence.MumfordTate.Spec`
(see in particular their `push`; adaptations here).
Height theory via `OAI.NumberTheory.PadicHodge`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open Matrix Module

variable {R I J L : Type*} [Field R]
variable {F F' : Tape R I} {G G' : Tape R J} {H : Tape R L}
variable {M : Matrix J I R} {p : ℤ} {x : I → R}
variable {N : ℕ}

section Maps

variable [Fintype I]

lemma le_pull : F ≤ pull M G ↔ Maps F G M :=
  ⟨fun h p _ hx => h p hx, fun h _ _ hx => h hx⟩

lemma push_le : push M F ≤ G ↔ Maps F G M := by
  constructor
  · intro h p x hx; exact h p ⟨x,hx,rfl⟩
  · rintro h p _ ⟨x,hx,rfl⟩; exact h hx

lemma push_gc (M : Matrix J I R) : GaloisConnection (push M) (pull M) :=
  fun _ _ => push_le.trans le_pull.symm

lemma Maps.to_push : Maps F (push M F) M := push_le.mp le_rfl

lemma Maps.of_pull : Maps (pull M G) G M := le_pull.mp le_rfl

lemma Maps.mono (h : Maps F G M) (hf : F' ≤ F) (hg : G ≤ G') : Maps F' G' M :=
  fun p _ hx => hg p (h (hf p hx))

lemma Maps.mul [Fintype J] {A : Matrix L J R} (ha : Maps G H A) (hm : Maps F G M) :
    Maps F H (A * M) := fun _ _ hx => by rw [← mulVec_mulVec]; exact ha (hm hx)

lemma maps_one_iff [DecidableEq I] : Maps F F' 1 ↔ F ≤ F' := by
  simp only [Maps, one_mulVec]
  exact ⟨fun h _ _ hx => h hx, fun h p _ hx => h p hx⟩

lemma Maps.one [DecidableEq I] : Maps F F 1 := maps_one_iff.mpr le_rfl

lemma Maps.zero : Maps F G 0 := by simp [Maps]

lemma Maps.add {M' : Matrix J I R} (h : Maps F G M) (h' : Maps F G M') :
    Maps F G (M + M') :=
  fun p _ hx => by rw [add_mulVec]; exact (G p).add_mem (h hx) (h' hx)

lemma Maps.smul (h : Maps F G M) (a : R) : Maps F G (a • M) :=
  fun p _ hx => by rw [smul_mulVec]; exact (G p).smul_mem _ (h hx)

lemma Maps.inf (h : Maps F G M) (h' : Maps F' G' M) : Maps (F ⊓ F') (G ⊓ G') M :=
  fun _ _ hx => ⟨h hx.1, h' hx.2⟩

lemma Maps.sup (h : Maps F G M) (h' : Maps F' G' M) : Maps (F ⊔ F') (G ⊔ G') M :=
  le_pull.mp (sup_le
    (le_pull.mpr (h.mono le_rfl le_sup_left)) (le_pull.mpr (h'.mono le_rfl le_sup_right)))

@[simp] lemma push_one [DecidableEq I] (F : Tape R I) : push 1 F = F := by
  funext p
  simp [push, mulVecLin_one]

@[simp] lemma pull_one [DecidableEq I] (F : Tape R I) : pull 1 F = F := by
  funext p
  simp [pull, mulVecLin_one]

lemma push_mul [Fintype J] (A : Matrix L J R) (M : Matrix J I R) (F : Tape R I) :
    push (A * M) F = push A (push M F) := by
  funext p
  simp only [push, mulVecLin_mul, Submodule.map_comp]

lemma pull_mul [Fintype J] (A : Matrix L J R) (M : Matrix J I R) (H : Tape R L) :
    pull (A * M) H = pull M (pull A H) := by
  funext p
  simp only [pull, mulVecLin_mul, Submodule.comap_comp]

lemma push_sup : push M (F ⊔ F') = push M F ⊔ push M F' :=
  (push_gc M).l_sup

end Maps

section Units

variable [Fintype I] [DecidableEq I] {A : Matrix I I R}

lemma matL (h : IsUnit A) : A⁻¹ * A = 1 :=
  nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp h)

lemma matR (h : IsUnit A) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h)

lemma push_inf (h : IsUnit A) : push A (F ⊓ F') = push A F ⊓ push A F' :=
  funext fun _ => Submodule.map_inf A.mulVecLin (mulVec_injective_of_isUnit h)

lemma push_left (h : IsUnit A) (F : Tape R I) : push A⁻¹ (push A F) = F := by
  rw [← push_mul, matL h, push_one]

lemma push_right (h : IsUnit A) (F : Tape R I) : push A (push A⁻¹ F) = F := by
  rw [← push_mul, matR h, push_one]

lemma push_eq_iff (h : IsUnit A) :
    push A F = F' ↔ Maps F F' A ∧ Maps F' F A⁻¹ := by
  rw [← push_le, ← push_le]
  constructor
  · rintro rfl; rw [push_left h]; exact ⟨le_rfl,le_rfl⟩
  · rintro ⟨h₁,h₂⟩
    exact le_antisymm h₁ (by simpa only [push_right h] using (push_gc A).monotone_l h₂)

end Units

/-! ### Bounds -/

lemma Fits.finite (h : Fits N F) : OAI.NumberTheory.PadicHodge.FiniteFiltration F :=
  ⟨h.anti, ⟨_,h.hi⟩, ⟨_,h.lo⟩⟩

lemma Fits.top (h : Fits N F) (hp : p ≤ -(N:ℤ)) : F p = ⊤ :=
  h.finite.le_low h.lo hp

lemma Fits.bot (h : Fits N F) (hp : (N:ℤ) < p) : F p = ⊥ :=
  h.finite.high_le h.hi (by omega)

lemma Fits.mono (h : Fits N F) {N' : ℕ} (hle : N ≤ N') : Fits N' F :=
  ⟨h.anti, h.top (by omega), h.bot (by omega)⟩

lemma Fits.inf (h : Fits N F) (h' : Fits N F') : Fits N (F ⊓ F') :=
  ⟨h.anti.inf h'.anti, by simp [h.lo,h'.lo], by simp [h.hi]⟩

lemma Fits.sup (h : Fits N F) (h' : Fits N F') : Fits N (F ⊔ F') :=
  ⟨h.anti.sup h'.anti, by simp [h.lo], by simp [h.hi,h'.hi]⟩

lemma Fits.image [Fintype I] (h : Fits N F) (hm : Function.Surjective M.mulVec) :
    Fits N (push M F) where
  anti := fun _ _ hp => Submodule.map_mono (h.anti hp)
  lo := by
    rw [push, h.lo, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hm
  hi := by simp [push, h.hi]

lemma Fits.preimage [Fintype I] (h : Fits N G) (hm : Function.Injective M.mulVec) :
    Fits N (pull M G) where
  anti := fun _ _ hp => Submodule.comap_mono (h.anti hp)
  lo := by simp [pull, h.lo]
  hi := by
    rw [pull, h.hi]
    exact LinearMap.ker_eq_bot.mpr hm

lemma Fits.push [Fintype I] [DecidableEq I] {A : Matrix I I R}
    (h : Fits N F) (ha : IsUnit A) : Fits N (push A F) :=
  h.image (mulVec_surjective_iff_isUnit.mpr ha)

/-! ### Coordinate tapes -/

variable {d d' : I → ℤ} {e : J → ℤ}

lemma mem_std : x ∈ std d p ↔ ∀ i, d i < p → x i = 0 := by
  simp [std]

lemma single_std [DecidableEq I] {i : I} :
    Pi.single i (1:R) ∈ std d p ↔ p ≤ d i := by
  rw [mem_std]
  constructor
  · intro h
    by_contra! he
    simpa using h i he
  · intro hp j hj
    have : j ≠ i := by rintro rfl; exact hj.not_ge hp
    simp [this]

lemma anti_std : Antitone (std (R := R) d) :=
  fun _ _ hp _ hx => mem_std.mpr fun i hi => mem_std.mp hx i (hi.trans_le hp)

lemma mono_std : Monotone (std (R := R) (I := I)) :=
  fun _ _ hd _ _ hx => mem_std.mpr fun i hi => mem_std.mp hx i ((hd i).trans_lt hi)

lemma std_top : std (R := R) d p = ⊤ ↔ ∀ i, p ≤ d i := by
  classical
  constructor
  · intro h i; rw [← single_std (R := R), h]; trivial
  · intro h; exact top_unique fun _ _ => mem_std.mpr fun i hi => (hi.not_ge (h i)).elim

lemma std_bot : std (R := R) d p = ⊥ ↔ ∀ i, d i < p := by
  classical
  constructor
  · intro h i
    by_contra! he
    rw [← single_std (R := R), h, Submodule.mem_bot] at he
    simpa using congrFun he i
  · intro h; exact bot_unique fun _ hx => (Submodule.mem_bot _).mpr <|
      funext fun i => mem_std.mp hx i (h i)

lemma InScale.fits (h : InScale N d) : Fits N (std (R := R) d) :=
  ⟨anti_std, std_top.mpr fun i => (h i).1, std_bot.mpr fun i => by have := (h i).2; omega⟩

lemma fits_std : Fits N (std (R := R) d) ↔ InScale N d :=
  ⟨fun h i => ⟨std_top.mp h.lo i, by have := std_bot.mp h.hi i; omega⟩, InScale.fits⟩

lemma inScale_some [Finite I] (d : I → ℤ) : ∃ N, InScale N d := by
  obtain ⟨N,h⟩ := (Set.finite_range fun i => (d i).natAbs).bddAbove
  exact ⟨N,fun i => by have : (d i).natAbs ≤ N := h (Set.mem_range_self i); omega⟩

lemma finite_std [Finite I] : OAI.NumberTheory.PadicHodge.FiniteFiltration (std (R := R) d) := by
  obtain ⟨_,hd⟩ := inScale_some d
  exact hd.fits.finite

lemma Maps.col [Fintype I] (h : Maps (std d) G M) (i : I) : M.col i ∈ G (d i) := by
  classical
  rw [← mulVec_single_one]; exact h (single_std.mpr le_rfl)

lemma maps_std_left [Fintype I] (anti : Antitone G) :
    Maps (std d) G M ↔ ∀ i, M.col i ∈ G (d i) := by
  refine ⟨Maps.col, ?_⟩
  intro h p x hx
  rw [Matrix.mulVec_eq_sum]
  apply Submodule.sum_mem; intro i _
  rw [op_smul_eq_smul]
  rcases lt_or_ge (d i) p with hi | hi
  · rw [mem_std.mp hx i hi, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (anti hi (h i))

lemma maps_std [Fintype I] : Maps (std d) (std e) M ↔ ShiftGE e d 0 M := by
  rw [maps_std_left anti_std]
  exact ⟨fun h j i hji => mem_std.mp (h i) j (by omega),
    fun h i => mem_std.mpr fun j hji => h (by omega)⟩

lemma std_inf : std (R := R) (d ⊓ d') = std d ⊓ std d' := by
  refine le_antisymm (le_inf (mono_std inf_le_left) (mono_std inf_le_right)) ?_
  rintro p x ⟨hx,hx'⟩
  exact mem_std.mpr fun i hi => (min_lt_iff.mp hi).elim (mem_std.mp hx i) (mem_std.mp hx' i)

lemma std_sup [Fintype I] : std (R := R) (d ⊔ d') = std d ⊔ std d' := by
  classical
  refine le_antisymm ?_ (sup_le (mono_std le_sup_left) (mono_std le_sup_right))
  rw [← maps_one_iff, maps_std_left (anti_std.sup anti_std)]
  intro i
  rw [← mulVec_single_one, one_mulVec, Pi.sup_apply]
  rcases le_total (d i) (d' i) with h|h
  · exact (le_sup_right : std (R := R) d' ≤ std d ⊔ std d') _ (single_std.mpr (sup_le h le_rfl))
  · exact (le_sup_left : std (R := R) d ≤ std d ⊔ std d') _ (single_std.mpr (sup_le le_rfl h))

/-! ### Frames -/

namespace Shows

variable [Fintype I] [DecidableEq I] {A A' : Matrix I I R}

lemma mk_iff (ha : IsUnit A) :
    Shows F d A ↔ Maps (std d) F A ∧ Maps F (std d) A⁻¹ := by
  rw [← push_eq_iff ha]
  exact ⟨Shows.eq, fun h => ⟨ha,h⟩⟩

lemma maps (h : Shows F d A) : Maps (std d) F A := ((mk_iff h.unit).mp h).1

lemma back (h : Shows F d A) : Maps F (std d) A⁻¹ := ((mk_iff h.unit).mp h).2

lemma column (h : Shows F d A) (i) : A.col i ∈ F (d i) := h.maps.col i

lemma mem (h : Shows F d A) : x ∈ F p ↔ ∀ i, d i < p → (A⁻¹ *ᵥ x) i = 0 := by
  rw [← mem_std]
  refine ⟨fun hx => h.back hx, fun hx => ?_⟩
  simpa only [mulVec_mulVec, matR h.unit, one_mulVec] using h.maps hx

lemma maps_iff [Fintype J] [DecidableEq J] {B : Matrix J J R}
    (h : Shows F d A) (g : Shows G e B) :
    Maps F G M ↔ ShiftGE e d 0 (B⁻¹ * M * A) := by
  rw [← maps_std]
  refine ⟨fun t => (g.back.mul t).mul h.maps, fun t => ?_⟩
  have := g.maps.mul (t.mul h.back)
  rwa [Matrix.mul_assoc _ A, matR h.unit, Matrix.mul_one,
    ← Matrix.mul_assoc, matR g.unit, Matrix.one_mul] at this

lemma fits_iff (h : Shows F d A) : Fits N F ↔ InScale N d := by
  rw [← fits_std (R := R), ← h.eq]
  refine ⟨fun hf => ?_, fun hf => hf.push h.unit⟩
  simpa only [push_left h.unit] using hf.push (isUnit_nonsing_inv_iff.mpr h.unit)

lemma finite (h : Shows F d A) : OAI.NumberTheory.PadicHodge.FiniteFiltration F := by
  obtain ⟨_,hd⟩ := inScale_some d
  exact (h.fits_iff.mpr hd).finite

lemma one : Shows (std (R := R) d) d 1 := ⟨isUnit_one, push_one _⟩

lemma inf (h : Shows F d A) (h' : Shows F' d' A) :
    Shows (F ⊓ F') (d ⊓ d') A :=
  ⟨h.unit, by rw [std_inf, push_inf h.unit, h.eq, h'.eq]⟩

lemma sup (h : Shows F d A) (h' : Shows F' d' A) :
    Shows (F ⊔ F') (d ⊔ d') A :=
  ⟨h.unit, by rw [std_sup, push_sup, h.eq, h'.eq]⟩

lemma push (h : Shows F d A) (h' : IsUnit A') : Shows (push A' F) d (A' * A) :=
  ⟨h'.mul h.unit, by rw [push_mul, h.eq]⟩

end Shows

/-! ### Basis interpretation and height

For complex tapes compare also `Groups.Hodge.Growth` weightedBasisFil (e.g. its membership
theorem); here a direct general-field version. Compare `CurvePeriods.Geometry` basisMat_unit.
-/

section

variable [Fintype I] [DecidableEq I] {A : Matrix I I R}

variable {b : Basis I R (I → R)}

lemma shows_basis_iff (anti : Antitone F) (hb : A.col = b) :
    Shows F d A ↔ OAI.NumberTheory.PadicHodge.Adapted F b d := by
  have unit : IsUnit A :=
    linearIndependent_cols_iff_isUnit.mp (hb.symm ▸ b.linearIndependent)
  have rep (x : I → R) : (b.repr x : I → R) = A⁻¹ *ᵥ x := by
    apply mulVec_injective_of_isUnit unit
    rw [mulVec_mulVec, matR unit, one_mulVec, Matrix.mulVec_eq_sum]
    change ∑ i, _ • A.col i = _
    simp_rw [op_smul_eq_smul, hb]
    exact b.sum_repr _
  rw [Shows.mk_iff unit, maps_std_left anti, hb]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,fun p x hx i hi => ?_⟩
    rw [rep]
    exact mem_std.mp (h hx) i hi
  · intro h
    refine ⟨h.mem, ?_⟩
    intro p x hx
    rw [← rep, mem_std]
    exact h.coord p x hx

lemma Shows.basis (h : Shows F d A) :
    ∃ b : Basis I R (I → R), A.col = b ∧ OAI.NumberTheory.PadicHodge.Adapted F b d := by
  have hb := (coe_basisOfPiSpaceOfLinearIndependent
    (linearIndependent_cols_iff_isUnit.mpr h.unit)).symm
  exact ⟨_,hb,(shows_basis_iff h.finite.anti hb).mp h⟩

lemma Shows.ht (h : Shows F d A) : ht F = ∑ i, d i := by
  obtain ⟨_,_,ad⟩ := h.basis
  exact ad.number h.finite

lemma exists_shows (h : OAI.NumberTheory.PadicHodge.FiniteFiltration F) :
    ∃ d A, Shows F d A := by
  obtain ⟨b,d,ad⟩ := h.adapted (Pi.basisFun R I)
  exact ⟨_, of fun i j => b j i, (shows_basis_iff (b := b) h.anti rfl).mpr ad⟩

lemma Shows.span (h : Shows F d A) (p : ℤ) :
    F p = Submodule.span R (Set.range fun i : {i // p ≤ d i} => A.col i) := by
  obtain ⟨b,hb,ad⟩ := h.basis
  rw [hb]
  exact ad.span h.finite _

lemma shows_span_iff (ha : IsUnit A) :
    Shows F d A ↔ ∀ p,
      F p = Submodule.span R (Set.range fun i : {i // p ≤ d i} => A.col i) :=
  ⟨Shows.span, fun h => ⟨ha, funext fun p =>
    (Shows.span ⟨ha,rfl⟩ p).trans (h p).symm⟩⟩

lemma ht_push (ha : IsUnit A) (h : OAI.NumberTheory.PadicHodge.FiniteFiltration F) :
    ht (push A F) = ht F := by
  obtain ⟨_,_,s⟩ := exists_shows h
  rw [(s.push ha).ht,s.ht]

end

lemma Fits.ht_cuts (h : Fits N F) :
    ht F = (-(N:ℤ)) * Module.finrank R (I → R) +
      ∑ p ∈ Finset.Ico (-(N:ℤ)) (N+1), (Module.finrank R (F (p+1)) : ℤ) := by
  simpa only [ht, OAI.NumberTheory.PadicHodge.hdim_top, top_inf_eq] using! h.finite.formula h.lo h.hi (by omega) ⊤

lemma Fits.ht_pos (h : Fits N F) (h0 : F 0 = ⊤) :
    ht F = ∑ p ∈ Finset.Icc 1 (N:ℤ), (Module.finrank R (F p) : ℤ) := by
  unfold ht
  rw [h.finite.formula h0 h.hi (by omega), zero_mul, zero_add]
  simp only [top_inf_eq, add_comm _ (1:ℤ)]
  rw [Finset.sum_Ico_add (fun p => OAI.NumberTheory.PadicHodge.hdim (F p)), zero_add]
  exact (Finset.sum_subset (by intro p; simp; omega) (by
    intro p hp hn
    have : p = (N:ℤ)+1 := by
      rw [Finset.mem_Ico] at hp
      rw [Finset.mem_Icc] at hn
      omega
    rw [this,h.hi]
    exact OAI.NumberTheory.PadicHodge.hdim_bot)).symm

/-! ### Direct sums -/

section

variable {z : I ⊕ J → R} {V : Submodule R (I → R)} {W : Submodule R (J → R)}

lemma mem_pairSpace : z ∈ pairSpace V W ↔ z ∘ Sum.inl ∈ V ∧ z ∘ Sum.inr ∈ W :=
  Iff.rfl

lemma mem_pairTape : z ∈ pairTape F G p ↔ z ∘ Sum.inl ∈ F p ∧ z ∘ Sum.inr ∈ G p :=
  mem_pairSpace

lemma std_pair : std (R := R) (Sum.elim d e) = pairTape (std d) (std e) := by
  ext p z
  rw [mem_pairTape, mem_std, mem_std, mem_std, Sum.forall]
  rfl

lemma pair_mono (hf : F ≤ F') (hg : G ≤ G') : pairTape F G ≤ pairTape F' G' :=
  fun p _ h => ⟨hf p h.1,hg p h.2⟩

lemma Fits.pair (hf : Fits N F) (hg : Fits N G) : Fits N (pairTape F G) where
  anti := fun _ _ hp _ h => ⟨hf.anti hp h.1,hg.anti hp h.2⟩
  lo := top_unique fun _ _ => by rw [mem_pairTape, hf.lo, hg.lo]; exact ⟨trivial,trivial⟩
  hi := by
    apply bot_unique; intro z hz
    rw [mem_pairTape,hf.hi,hg.hi,Submodule.mem_bot,Submodule.mem_bot] at hz
    rw [Submodule.mem_bot]; funext i
    cases i with
    | inl i => exact congrFun hz.1 i
    | inr i => exact congrFun hz.2 i

variable [Fintype I] [Fintype J]
variable {P : Type*} {K : Tape R P} {A : Matrix L I R} {B : Matrix P J R}

lemma Maps.fromBlocks {C : Matrix P I R} {D : Matrix L J R}
    (ha : Maps F H A) (hd : Maps G H D) (hc : Maps F K C) (hb : Maps G K B) :
    Maps (pairTape F G) (pairTape H K) (fromBlocks A D C B) := by
  intro p z hz
  rw [fromBlocks_mulVec,mem_pairTape]
  exact ⟨(H p).add_mem (ha hz.1) (hd hz.2),(K p).add_mem (hc hz.1) (hb hz.2)⟩

lemma push_pair : push (fromBlocks A 0 0 B) (pairTape F G) =
    pairTape (push A F) (push B G) := by
  apply le_antisymm
  · rw [push_le]
    exact Maps.to_push.fromBlocks Maps.zero Maps.zero Maps.to_push
  · intro p z hz
    obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := mem_pairTape.mp hz
    refine ⟨Sum.elim x y,⟨hx,hy⟩,?_⟩
    rw [mulVecLin_apply, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    funext i
    cases i with
    | inl i => exact congrFun ex i
    | inr i => exact congrFun ey i

variable [DecidableEq I] [DecidableEq J]

lemma Shows.pair {a : Matrix I I R} {b : Matrix J J R}
    (h : Shows F d a) (g : Shows G e b) :
    Shows (pairTape F G) (Sum.elim d e) (fromBlocks a 0 0 b) where
  unit := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂]
    exact ((a.isUnit_iff_isUnit_det).mp h.unit).mul ((b.isUnit_iff_isUnit_det).mp g.unit)
  eq := by rw [std_pair, push_pair, h.eq, g.eq]

omit [DecidableEq I] [DecidableEq J] in
lemma ht_pair (hf : OAI.NumberTheory.PadicHodge.FiniteFiltration F) (hg : OAI.NumberTheory.PadicHodge.FiniteFiltration G) :
    ht (pairTape F G) = ht F + ht G := by
  classical
  obtain ⟨_,_,s⟩ := exists_shows hf
  obtain ⟨_,_,t⟩ := exists_shows hg
  rw [(s.pair t).ht,s.ht,t.ht,Fintype.sum_sum_type]
  rfl

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
