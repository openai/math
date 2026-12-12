module

public import OAI.NumberTheory.Transcendence.Eff.Relations
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.Eff.IdealMembershipSpec

public import Mathlib.RingTheory.Etale.Basic

/-!
# Algorithmic polynomial rings

* `Relations.syzOver_mvPoly`: compute syzygies, unit ideal test, elimination
  of variables, for polynomial rings in finite variables over any
  Noetherian base ring supporting ring operations, `linRel` and `unitTest`
  (e.g., a field with field operations and equality test).
* Hence general elimination (`contract_mvPoly`), membership in ideals
  (including many variables; `mem_mvPoly`, `MvIdealDec.assemblyStep`).
* Separately (`EffFormal`): semidecide formal smoothness, formal
  unramifiedness and formal étaleness of presented algebras, over any
  base supporting `enumRing` (no equality decision needed).

Recall ideals are represented by finite lists of generators.
Open (or open scoped) `OAI.NumberTheory.Transcendence.Effective.Relations` for
`eff` rules for membership, intersections, contractions etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

namespace Relations

open MvPolynomial

/-- Inputs to adjoin finitely many variables. -/
scoped macro "MSYZ " R:ident σ:ident ", " b:term : term =>
  `(SYZ $R, ALL ($σ:ident : Type*) [ERep $σ], finData $σ ⟶ₑ $b)

/-- Effective syzygies on S and elimination to R. -/
def syzOver (R S : Type*) [CommRing R] [CommRing S] [ERep R] [ERep S] [Algebra R S] : ETask :=
  linRel S S ∧ₑ unitTest S ∧ₑ contract (algebraMap R S)

theorem syzOver_self :
    Can (RELS R, linRel R R ⟶ₑ unitTest R ⟶ₑ syzOver R R) := by
  unfold syzOver
  simp only [Algebra.algebraMap_self]
  eff

theorem syzOver_equiv :
    Can (RELS R, RELS S, RELS T, ALL [Algebra R S] [Algebra R T],
      INPUT _ : S ≃ₐ[R] T, syzOver R S ⟶ₑ syzOver R T) := by
  eff_intro' R S T e +h
  eff_split
  · eff_apply linRel_equiv S T e.toRingEquiv <;> eff
  eff_split
  · eff_apply unitTest_equiv S T e.toRingEquiv <;> eff
  rw [← e.toAlgHom.comp_algebraMap]
  eff_change contract ((e.toRingEquiv : S →+* T).comp (algebraMap R S))
  eff

open scoped Polynomial in
theorem syzOver_poly :
    Can (RELS R, RELS S, ALL [Algebra R S] [IsNoetherianRing S],
      ringOps S ⟶ₑ syzOver R S ⟶ₑ syzOver R S[X]) := by
  eff_intro' R S +_ +_
  unfold syzOver
  rw [IsScalarTower.algebraMap_eq R S S[X],
    Polynomial.algebraMap_eq]
  eff

theorem syzOver_fin :
    Can (SYZ R, INPUT n, syzOver R (MvPolynomial (Fin n) R)) := by
  eff_intro' R
  eff_apply can_nat_induction
  · eff_apply syzOver_equiv R R _ (isEmptyAlgEquiv R (Fin 0)).symm
    · eff
    · eff [syzOver_self]
  eff_intro n ih
  eff_apply syzOver_equiv R _ _ (MvPolynomial.finSuccEquiv R n).symm
  · eff
  · eff_apply syzOver_poly <;> eff

/-- Effective syzygies, unit test and elimination. -/
@[effect] theorem syzOver_mvPoly :
    Can (MSYZ R σ, syzOver R (MvPolynomial σ R)) := by
  eff_intro' R σ
  eff_obtain n e := can_equiv_fin σ
  · eff
  eff_apply syzOver_equiv R _ _ (renameEquiv R e)
  · eff
  · eff [syzOver_fin]

/-- Elimination for a split surjection *out* of a polynomial ring:
use the splitting to write generators of the kernel. -/
theorem contract_out_split :
    Can (RELS R, RELS S, ALL [Algebra R S] (σ : Type*) [ERep σ],
      ringOps R ⟶ₑ listAll σ ⟶ₑ
      INPUT (f : MvPolynomial σ R →ₐ[R] S) (s : S →ₐ[R] MvPolynomial σ R),
      ALL _ : f.comp s = AlgHom.id R S, contract f.toRingHom) := by
  eff_intro' R S σ f s e
  have h (x : S) : f (s x) = x := DFunLike.congr_fun e x
  eff_apply contract_surjective _ S _ (fun x => ⟨_, h x⟩)
  · eff_intro x
    eff_use s x
    · eff
    · exact h x
  let I := Ideal.span (Set.range fun i => X i - s (f (X i)))
  eff_via I
  · eff
  · apply le_antisymm
    · rw [show I = Ideal.span _ from rfl, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change f (_ - _) = 0
      rw [map_sub, h, sub_self]
    · let q := Ideal.Quotient.mkₐ R I
      have eq : q = q.comp (s.comp f) := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [AlgHom.comp_apply, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
      intro x hx
      change f x = 0 at hx
      refine Ideal.Quotient.eq_zero_iff_mem.mp (show q x = 0 from ?_)
      rw [eq, AlgHom.comp_apply, AlgHom.comp_apply, hx, map_zero, map_zero]

theorem contract_rotate :
    Can (RELS R, RELS A, RELS B, RELS D,
      ALL [Algebra R A] [Algebra R B] [Algebra R D],
      INPUT e : B ≃ₐ[R] D,
      ALL (f : A →ₐ[R] B) (g : A →ₐ[R] D) (_ : e.toAlgHom.comp f = g),
      contract g.toRingHom ⟶ₑ contract f.toRingHom) := by
  eff_intro' R A B D e f g h +_
  have eq : f = e.symm.toAlgHom.comp g := by
    rw [← h]
    exact DFunLike.ext _ _ fun x => (e.symm_apply_apply _).symm
  rw [eq]
  eff_change contract ((e.symm.toRingEquiv : D →+* B).comp g.toRingHom)
  eff

theorem contract_inr :
    Can (MSYZ R σ, ALL [Finite σ] (τ : Type*) [ERep τ], finData τ ⟶ₑ
      contract (rename (R := R) (Sum.inr : σ → τ ⊕ σ)).toRingHom) := by
  eff_intro' R σ τ +_
  let S := MvPolynomial σ R
  let T := MvPolynomial τ S
  eff_apply contract_rotate R S _ T (sumAlgEquiv R τ σ) _
    (IsScalarTower.toAlgHom R S T) (sumAlgEquiv_comp_rename_inr R τ σ)
  · eff
  · eff_change contract (algebraMap S T)
    eff

/-- Compute contractions along an arbitrary given polynomial map. -/
@[effect] theorem contract_mvPoly :
    Can (MSYZ R σ, ALL (τ : Type*) [ERep τ], finData τ ⟶ₑ
      INPUT f : MvPolynomial σ R →ₐ[R] MvPolynomial τ R,
      contract f.toRingHom) := by
  eff_intro' R σ τ f
  -- Finite σ from effective finiteness.
  eff_obtain n e := can_equiv_fin σ
  · eff
  let := Finite.of_equiv _ e
  let g := aeval (Sum.elim X (fun i => f (X i)))
    (R := R)
  have eq : f = g.comp (rename Sum.inr) := by ext; simp [g]
  rw [eq]
  eff_apply contract_comp _ _ _ (rename Sum.inr).toRingHom g.toRingHom
  · eff [contract_inr]
  · eff_apply contract_out_split R _ _ g (rename Sum.inl) (by ext; simp [g]) <;> eff

@[scoped effect] theorem comap_algHom :
    Can (RELS S, RELS T, ALL (R : Type*) [CommRing R] [Algebra R S] [Algebra R T]
      (f : S →ₐ[R] T), contract f.toRingHom ⟶ₑ
      INPUT I : Ideal T, getE (I.comap f)) := by
  eff_intro' S T R f +h
  eff_apply h

@[scoped effect] theorem ker_algHom :
    Can (RELS S, RELS T, ALL (R : Type*) [CommRing R] [Algebra R S] [Algebra R T]
      (f : S →ₐ[R] T), contract f.toRingHom ⟶ₑ getE (RingHom.ker f)) := by
  simp only [RingHom.ker_eq_comap_bot]
  eff

@[scoped effect] theorem ker_ringHom :
    Can (RELS S, RELS T, ALL (f : S →+* T), contract f ⟶ₑ getE (RingHom.ker f)) := by
  simp only [RingHom.ker_eq_comap_bot]
  eff

section ManyVars

variable {R σ : Type*} [CommRing R]

/-- Set variables outside s to zero. -/
def restrictVars (s : Finset σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial s R := by
  classical
  exact aeval (fun i => if h : i ∈ s then X ⟨i,h⟩ else 0)

theorem restrictVars_comp (s : Finset σ) :
    (restrictVars (R := R) s).comp (rename Subtype.val) = AlgHom.id _ _ := by
  classical
  ext i
  simp [restrictVars]

theorem rename_restrictVars {s : Finset σ} {p : MvPolynomial σ R}
    (h : p.vars ⊆ s) :
    rename Subtype.val (restrictVars s p) = p := by
  obtain ⟨q, e⟩ := exists_rename_eq_of_vars_subset_range p (Subtype.val (p := (· ∈ s)))
    Subtype.val_injective (fun i hi => ⟨⟨i, h hi⟩, rfl⟩)
  rw [← e, ← AlgHom.comp_apply (restrictVars s), restrictVars_comp]
  rfl

@[effect] theorem can_restrictVars :
    Can (RELS R, ALL (σ : Type*) [ERep σ], ringOps R ⟶ₑ decEqE σ ⟶ₑ
      INPUT s : Finset σ, getE (restrictVars (R := R) s)) := by
  unfold restrictVars
  eff

theorem decEq_of_unitTest :
    Can (RELOPS R M, linRel R M ⟶ₑ unitTest R ⟶ₑ decEqE M) := by
  eff_intro' R M x y
  eff_via x - y ∈ (⊥ : Submodule R M)
  · eff
  · simp [sub_eq_zero]

theorem mem_mvPoly :
    Can (SYZ R, ALL (σ : Type*) [ERep σ], decEqE σ ⟶ₑ
      INPUT (I : Ideal (MvPolynomial σ R)) (p : MvPolynomial σ R), getE (p ∈ I)) := by
  classical
  eff_intro' R σ (I, h) p
  eff_have : decEqE R
  · eff_apply decEq_of_unitTest R R <;> eff
  eff_obtain ps hps := h
  let s := (p :: ps).toFinset.biUnion vars
  eff_via restrictVars s p ∈ I.map (restrictVars s)
  · eff_apply Relations.mem
    all_goals eff
  · have below (q) (hq : q ∈ p :: ps) : vars q ⊆ s :=
      Finset.subset_biUnion_of_mem _ (List.mem_toFinset.mpr hq)
    have le : I.map (restrictVars s) ≤ I.comap (rename Subtype.val) := by
      rw [Ideal.map_le_iff_le_comap, ← hps, Submodule.span_le]
      intro q hq
      change rename Subtype.val (restrictVars s q) ∈ Ideal.span {x | x ∈ ps}
      rw [rename_restrictVars (below q (List.mem_cons_of_mem _ hq))]
      exact Submodule.subset_span hq
    refine propext ⟨fun hp => ?_, fun hp => Ideal.mem_map_of_mem _ hp⟩
    have g := Ideal.mem_comap.mp (le hp)
    rwa [rename_restrictVars (below p List.mem_cons_self)] at g

end ManyVars

end Relations

theorem MvIdealDec.assemblyStep.{u,v} : MvIdealDec.{u,v} := by
  constructor
  eff_intro' ι K I p
  eff_apply Relations.mem_mvPoly <;> eff

namespace EffFormal

open MvPolynomial

variable {R σ T : Type*} [CommRing R] [CommRing T] [Algebra R T]


local macro "ALG " R:ident T:ident ", " b:term : term =>
  `(ALL ($R:ident : Type*) ($T:ident : Type*) [CommRing $R] [CommRing $T] [Algebra $R $T] [ERep $T], $b)

@[effect] theorem can_quot_mkₐ :
    Can (ALG R T, ALL I : Ideal T, getE (Ideal.Quotient.mkₐ R I)) := by
  eff_intro' R T I
  eff_change getE (Ideal.Quotient.mk I)
  eff

@[effect] theorem can_quot_liftₐ :
    Can (ALG R T, ALL (S : Type*) [CommRing S] [Algebra R S] [ERep S] (I : Ideal S),
      INPUT f : S →ₐ[R] T, ALL h : ∀ x ∈ I, f x = 0,
      getE (Ideal.Quotient.liftₐ I f h)) := by
  eff_intro' R T S I f h
  eff_change getE (Ideal.Quotient.lift I f.toRingHom h)
  eff

@[effect] theorem can_enum_algHom_mv :
    Can (ALG R T, ALL [ERep R] (σ : Type*) [ERep σ],
      finData σ ⟶ₑ ringOps T ⟶ₑ enumerate T ⟶ₑ getE (algebraMap R T) ⟶ₑ
      enumerate (MvPolynomial σ R →ₐ[R] T)) := by
  eff_intro' R T σ +_ +_ +_ +_
  eff_apply can_enum_surj (σ → T) _ aeval (fun f =>
    ⟨fun i => f (X i), by apply algHom_ext; intro i; rw [aeval_X]⟩)
  · eff
  · eff

@[effect] theorem can_enum_algHom_quot :
    Can (ALG R T, ALL (S : Type*) [CommRing S] [Algebra R S] [ERep S],
      enumerate (S →ₐ[R] T) ⟶ₑ semiEqE T ⟶ₑ getE (0 : T) ⟶ₑ
      INPUT I : Ideal S, enumerate (S ⧸ I →ₐ[R] T)) := by
  eff_intro' R T S I
  eff_apply can_enum_surj {f : S →ₐ[R] T // I ≤ RingHom.ker f} _
    (fun f => Ideal.Quotient.liftₐ I f.1 (fun _ hx => f.2 hx))
  · intro g
    let q := Ideal.Quotient.mkₐ R I
    have le : I ≤ RingHom.ker (g.comp q) := by
      intro x hx
      have e : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [RingHom.mem_ker, AlgHom.comp_apply, e, map_zero]
    exact ⟨⟨_, le⟩, Ideal.Quotient.algHom_ext R rfl⟩
  · eff_apply can_enum_subtype
    · eff
    · eff_intro f
      eff_apply SubmoduleEff.le
      · eff
      · simp only [RingHom.mem_ker]; eff
  · eff_intro f
    eff_apply can_quot_liftₐ R T S I f.1 (fun _ hx => f.2 hx)
    eff

@[effect] theorem can_semiEq_algHom_mv :
    Can (ALG R T, ALL [ERep R] (σ : Type*) [ERep σ],
      listAll σ ⟶ₑ getE (1 : R) ⟶ₑ semiEqE T ⟶ₑ
      semiEqE (MvPolynomial σ R →ₐ[R] T)) := by
  eff_intro' R T σ f g
  eff_semi_via ∀ i, f (X i) = g (X i)
  · eff
  · exact ⟨algHom_ext, by rintro rfl; simp⟩

@[effect] theorem can_semiEq_algHom_quot :
    Can (ALG R T, ALL (S : Type*) [CommRing S] [Algebra R S] [ERep S],
      semiEqE (S →ₐ[R] T) ⟶ₑ ALL I : Ideal S, semiEqE (S ⧸ I →ₐ[R] T)) := by
  eff_intro' R T S I f g
  rw [← AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R I)]
  eff

@[effect] theorem can_kerSquareLift :
    Can (ALG R T, ALL (S : Type*) [CommRing S] [Algebra R S] [ERep S],
      INPUT f : S →ₐ[R] T, getE f.kerSquareLift) := by
  eff_intro' R T S f x
  eff_destruct! x with [x]
  eff_change getE (f x)
  eff

/-- A presented algebra. -/
local macro "PRES " R:ident σ:ident I:ident ", " b:term : term =>
  `(ALL ($R:ident : Type*) [CommRing $R] [ERep $R] ($σ:ident : Type*) [ERep $σ],
    enumRing $R ⟶ₑ finData $σ ⟶ₑ INPUT $I:ident : Ideal (MvPolynomial $σ $R), $b)

@[effect] theorem semi_formallySmooth :
    Can (PRES R σ I, semi (Algebra.FormallySmooth R (MvPolynomial σ R ⧸ I))) := by
  eff_intro' R σ I
  let q := Ideal.Quotient.mkₐ R I
  rw [Algebra.FormallySmooth.iff_split_surjection q (Ideal.Quotient.mkₐ_surjective R I)]
  eff_have : getE (RingHom.ker q.toRingHom)
  · eff_via I
    · eff
    · exact Ideal.mk_ker.symm
  eff

/-- Testing formal unramifiedness on a universal pair of maps. -/
theorem formallyUnramified_iff (I : Ideal (MvPolynomial σ R)) :
    let a := rename (R := R) (Sum.inl : σ → σ ⊕ σ)
    let b := rename (R := R) (Sum.inr : σ → σ ⊕ σ)
    let D := Ideal.span (Set.range fun i => a (X i) - b (X i))
    Algebra.FormallyUnramified R (MvPolynomial σ R ⧸ I) ↔
      D ≤ I.map a ⊔ I.map b ⊔ D ^ 2 := by
  intro a b D
  let U := I.map a ⊔ I.map b ⊔ D ^ 2
  let qI := Ideal.Quotient.mkₐ R I
  have mem i : a (X i) - b (X i) ∈ D := Ideal.subset_span (Set.mem_range_self _)
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  constructor
  · intro inj
    let q := Ideal.Quotient.mkₐ R U
    have ker : RingHom.ker q = U := Ideal.mk_ker
    have la : I.map a ≤ U := le_sup_left.trans le_sup_left
    have lb : I.map b ≤ U := le_sup_right.trans le_sup_left
    let f := Ideal.Quotient.liftₐ I (q.comp a) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (la (Ideal.mem_map_of_mem a hx))
    let g := Ideal.Quotient.liftₐ I (q.comp b) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (lb (Ideal.mem_map_of_mem b hx))
    have sq : (D.map q) ^ 2 = ⊥ := by
      rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, ker]
      exact le_sup_right
    have eq : f = g := by
      apply inj _ sq
      apply Ideal.Quotient.algHom_ext
      apply algHom_ext
      intro i
      change Ideal.Quotient.mk _ (q (a (X i))) = Ideal.Quotient.mk _ (q (b (X i)))
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem q (mem i)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq (qI (X i)))
  · intro le T _ _ J sq f g h
    let t := aeval (R := R) (Sum.elim (fun i => f (qI (X i))) (fun i => g (qI (X i))))
    have ta : t.comp a = f.comp qI := by ext; simp [t,a]
    have tb : t.comp b = g.comp qI := by ext; simp [t,b]
    have td : D.map t ≤ J := by
      apply Ideal.map_le_iff_le_comap.mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change t (_ - _) ∈ J
      rw [map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply t b, ta, tb]
      exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h (qI (X i)))
    have ui : U ≤ RingHom.ker t := by
      refine sup_le (sup_le (Ideal.map_le_iff_le_comap.mpr ?_)
        (Ideal.map_le_iff_le_comap.mpr ?_)) ?_
      · intro x hx
        change (t.comp a) x = 0
        rw [ta, AlgHom.comp_apply, show qI x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      · intro x hx
        change (t.comp b) x = 0
        rw [tb, AlgHom.comp_apply, show qI x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      · rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, eq_bot_iff, ← sq]
        exact pow_le_pow_left' td _
    apply Ideal.Quotient.algHom_ext
    rw [← ta, ← tb]
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
    exact ui (le (mem i))

@[effect] theorem semi_formallyUnramified :
    Can (PRES R σ I, semi (Algebra.FormallyUnramified R (MvPolynomial σ R ⧸ I))) := by
  simp only [formallyUnramified_iff]
  eff

@[effect] theorem semi_formallyEtale :
    Can (PRES R σ I, semi (Algebra.FormallyEtale R (MvPolynomial σ R ⧸ I))) := by
  simp only [Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth]
  eff

end EffFormal
end OAI.NumberTheory.Transcendence.Effective
