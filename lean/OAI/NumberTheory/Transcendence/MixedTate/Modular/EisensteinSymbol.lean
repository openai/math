module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.TwistedLayer
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Bottom
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.RegulatorClass

/-!
# Eisenstein symbols in motives

A top form on Kuga, the explicit Eisenstein differential, represents
the class constructed using unit symbols and the arrangement transfer.
More precisely it is its bottom form.

For a particular combination of products on the square of Kuga,
we further have rationality, giving a DA class.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel
open Cell hiding castB pullB crossB unitB pullBIso
open DAgm
open Analytic Form

/-- Tensor of `m+1` reduced Gms, cell version. -/
def torCell : ℕ → Cell (SmFT ℚ)
  | 0 => L ℚ
  | m+1 => L ℚ ⊗ torCell m

abbrev torM (m) := loc.obj (torCell m)

lemma torM_zero : torM 0 = loc.obj (L ℚ) := rfl
lemma torM_step (m) : torM (m+1) = torM 0 ⊗ torM m := rfl
lemma mid_step (m) : 1 + mid m = mid (m+1) := by unfold mid; omega

def torGen [KunB] : ∀ m, Orientation (torM m) (mid m) (m+1)
  | 0 => basedBL sQ
  | m+1 => (basedBL sQ).tensor (torGen m) (mid_step m) (Nat.add_comm _ _)

/-- Universal symbol class. -/
def oneSymbol : ms (SmFT.torus ℚ) ⟶ torM 0 :=
  loc.map (inCone (singleMap (SmFT.torusPt 1)))

variable [KunB] [BettiDescent] [Bottom]

lemma shows_oneSymbol :
    Shows (over oneSymbol (generator (torGen 0))) angular := by
  have e : over oneSymbol (generator (torGen 0)) = (Gm.hbEquiv Qc ℂ).symm 1 := by
    rw [← LToSingle_unitBL sQ]
    exact (LToSingle_viaQ ..).symm
  rw [e]
  exact shows_ang

section
variable {X : SmFT ℚ}

def tupleSymbol : ∀ m, (Fin (m+1) → (X ⟶ SmFT.torus ℚ)) → (ms X ⟶ torM m)
  | 0, f => mf (f 0) ≫ oneSymbol
  | m+1, f =>
    mf (SmFT.pair (𝟙 X) (𝟙 X)) ≫ joinM (M := torM 0) (N := torM m) (mf (f 0) ≫ oneSymbol) (tupleSymbol m fun i => f i.succ)

variable [IsQuasiProjective X.π]

lemma shows_singleSymbol (f : X ⟶ SmFT.torus ℚ) :
    Shows (over (mf f ≫ oneSymbol) (generator (torGen 0))) (QPull f.base angular) := by
  have : IsQuasiProjective (SmFT.torus ℚ).π := qpGm
  rw [over_mf]
  exact shows_oneSymbol.pull _

lemma shows_tupleSymbol (m : ℕ) (f : Fin (m+1) → (X ⟶ SmFT.torus ℚ)) :
    Shows (over (tupleSymbol m f) (generator (torGen m)))
      (tupleProd (fun i => QPull (f i).base angular)) := by
  induction m with
  | zero =>
    rw [tupleProd_succ, tupleProd_zero, mul_one]
    exact shows_singleSymbol _
  | succ m ih =>
    have eg : generator (torGen (m+1)) =
        mcross (mid_step m) (generator (torGen 0)) (generator (torGen m)) :=
      generator_tensor (torGen 0) (torGen m) (mid_step m) (Nat.add_comm _ _)
    erw [tupleSymbol, eg, over_mf, over_join, tupleProd_succ]
    exact (shows_singleSymbol _).cup (mid_step m) (ih _)

end

open Modular

variable {O : Orbit} {p : Params O} (X : CycleModel p.M) {m : ℕ} {G : Type} [Fintype G]
  (D : SymbolChart X m G)

def symCoeff (R : Rows p.M) (i : CycleIndex p.M m) : ℂ :=
  X.data.coef R.r i - X.data.coef R.s i

variable {X}

def symD (i : CycleIndex p.M m) : ms (X.K m) ⟶ torM m :=
  D.r ≫ tupleSymbol m (D.unit i)

def symB (i : CycleIndex p.M m) : HK X.toModel m (mid m) :=
  over (symD D i) (generator (torGen m))

private lemma shows_symB (i : CycleIndex p.M m) :
    Shows (sp D.j.base (symB D i))
      (∑ g, (D.weight g : ℂ) • QPull (D.act g).base
        (tupleProd fun k => QPull (D.unit i k).base angular)) := by
  rw [symB, ← over_mf, symD, ← Category.assoc, mf, D.j_r, over_eq,
    mp_comp, mp_sum, map_sum]
  have := D.qp
  refine Shows.sum _ fun g => ?_
  rw [mp_smul, map_smul, ← mf, strip_mp, ← over_eq]
  exact .smul _ ((shows_tupleSymbol ..).pull _)

def symSum (R : Rows p.M) : HK X.toModel m (mid m) :=
  ∑ i, symCoeff X R i • symB D i

private lemma shows_symSum_pull (R : Rows p.M) :
    Shows (sp D.j.base (symSum D R))
      (∑ g, (D.weight g : ℂ) • QPull (D.act g).base (∑ i, symCoeff X R i •
        (tupleProd fun k => QPull (D.unit i k).base angular))) := by
  simp only [symSum, map_sum, map_smul, Finset.smul_sum]
  conv => arg 2; rw [Finset.sum_comm]
  refine Shows.sum _ fun i => ?_
  conv => arg 2; arg 2; ext; rw [smul_comm]
  rw [← Finset.smul_sum]
  exact .smul _ (shows_symB ..)

variable [ArDeck]

omit [Bottom] in
lemma symSum_mem (R : Rows p.M) : symSum D R ∈ FB _ _ := by
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  have h := (invariant_over (torGen m) (symD D i)).mem_filt
  rw [Nat.cast_add, Nat.cast_one] at h
  exact h

lemma shows_symSum (R : Rows p.M) :
    Shows (symSum D R) (p.ω X.toModel m R) := by
  have := D.qp
  refine ⟨symSum_mem D R, D.detect _ _ (Shows.unique ?_ (shows_symSum_pull D R))⟩
  exact (shows ⟨_, symSum_mem D R⟩).pull D.j.base

lemma symbol_eq (R : Rows p.M) :
    symbol p X.toModel m R = symSum D R :=
  (shows_symSum D R).class_eq

/-! ## A rational class on Kuga squared -/

variable (X) [GaloisTheory]

/-- Coefficients for the class. -/
def crestCoeff (i j : CycleIndex p.M m) : ℂ :=
  ∑ u, p.α u * (symCoeff X (p.leftRows u) i * symCoeff X (p.rightRows u) j)

omit [KunB] [BettiDescent] [Bottom] [ArDeck] in
lemma crestCoeff_rat (i j : CycleIndex p.M m) : ∃ r : ℚ, (r : ℂ) = crestCoeff X i j := by
  apply (Groups.isRationalPoint_iff (K := ℚ)).mp
  intro σ _
  obtain ⟨v,hv⟩ := exists_cyclo σ p.M
  change σ _ = _
  rw [crestCoeff, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u => ?_
  simp only [map_mul, p.gal σ v hv, symCoeff, map_sub, X.data.coef_galois σ _ hv,
    Equiv.coe_mulLeft, Params.rightRows, Params.leftRows, Params.diffRows, Units.val_mul,
    mul_assoc]

abbrev squareSm (m) := X.K m ⊗ X.K m

abbrev bodyCell (m) := torCell m ⊗ torCell m
abbrev body (m) := torM m ⊗ torM m

def bodyGen (m) : Orientation (body m) (top m) (m+1 + (m+1)) :=
  (torGen m).tensor (torGen m) (mid_twice m) rfl

variable {X}

lemma crestCoeff_prod : crestH p X.toModel m =
    ∑ i, ∑ j, crestCoeff X i j • prod (mid_twice m) (symB D i) (symB D j) := by
  simp only [crestH_eq, symbol_eq D, symSum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul, crestCoeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_comm (symCoeff _ _ _)]

def crestArrow : ms (squareSm X m) ⟶ body m :=
  ∑ i, ∑ j, (crestCoeff_rat X i j).choose • joinM (symD D i) (symD D j)

lemma over_crestArrow :
    over (crestArrow D) (generator (bodyGen m)) = crestH p X.toModel m := by
  rw [crestArrow, over_eq, mp_sum, map_sum, crestCoeff_prod D]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mp_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mp_smul, map_smul, (crestCoeff_rat X i j).choose_spec, ← over_eq,
    bodyGen, generator_tensor, over_join]
  rfl

variable [Reflection] (p X m)

/-- A motivic class realizing the crest. -/
structure Crest where
  arrow : ms (squareSm X m) ⟶ body m
  spec : over arrow (generator (bodyGen m)) = crestH p X.toModel m

lemma exists_crest : Nonempty (Crest p X m) := by
  obtain ⟨_,_,⟨D⟩⟩ := Reflection.symbol X m
  exact ⟨⟨_,over_crestArrow D⟩⟩

lemma invariant_crest : Invariant (top m) (crestH p X.toModel m) := by
  obtain ⟨C⟩ := exists_crest p X m
  rw [← C.spec]
  have h := invariant_over (bodyGen m) C.arrow
  rw [show (↑(m+1+(m+1)) : ℤ) = top m by simp [top, mid]] at h
  exact h

lemma shows_crest : Shows (crestH p X.toModel m) (p.crest X.toModel m) := by
  obtain ⟨_,_,⟨D⟩⟩ := Reflection.symbol X m
  rw [crestH_eq, Params.crest]
  refine Shows.sum _ fun _ => Shows.smul _ ?_
  rw [symbol_eq D, symbol_eq D]
  exact (shows_symSum D _).prod _ (shows_symSum D _)

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
