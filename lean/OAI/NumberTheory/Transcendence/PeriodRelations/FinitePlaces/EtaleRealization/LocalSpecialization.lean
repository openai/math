module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Specialization
public import OAI.NumberTheory.Transcendence.Deep.Artin.Cross

/-!
# Comparing the neighborhood rule with specialization

We state inputs `StdSpecial` about the standard scheme,
and `Refinement` about étale cohomology on neighborhoods.

Under these, the specialization squares give the rule
(`YLaw`) and its étale calibration (`YLinks`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open Function (Bijective Surjective)

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
variable {R k σ : Type} [CommRing R] [Field k] [Field σ]
  {p l n : ℕ} [Fact l.Prime]

open Et Deep Effective

abbrev std (U : Test R p) := (Test.standard R U.r).obj

abbrev SpecFib (w : R →+* σ) (X : SchFT R) : Scheme :=
  (X.baseChange (Sp.map w)).X

abbrev spl (w : R →+* σ) (X : SchFT R) : SpecFib w X ⟶ X.X :=
  (X.cart (Sp.map w)).hom

abbrev splStd (w : R →+* σ) (U : Test R p) :
    SpecFib w U.src.obj ⟶ (std U).X :=
  spl w U.src.obj ≫ U.f.hom

/-- Shape is smooth and has good reduction of étale cohomology. -/
class StdSpecial : Prop where
  smooth (R : Type) [CommRing R] (m n : ℕ) :
    Smooth (Test.shape R m n).obj.π
  special {R k σ : Type} [CommRing R] [Field k] [Field σ] [IsAlgClosed σ]
    {p : ℕ} [Fact p.Prime] {j : R →+* k} (hj : IsVal p j)
    (w : R →+* σ) [IsLocalHom w]
    (a b : ℕ) {n : ℕ} (hn : ¬ p ∣ n) :
    (pull (ZMod n) (spl w (Test.shape R a b).obj)).Qiso

/-- For a class vanishing on the special fiber, one can actually
refine the model to kill it. -/
class Refinement : Prop where
  kill {R k σ : Type} [CommRing R] [Field k] [Field σ]
    {p : ℕ} [Fact p.Prime] {j : R →+* k} (hj : IsVal p j)
    {w : R →+* σ} (hw : Surjective w) [IsLocalHom w]
    (U : AP R) {n : ℕ} (hn : ¬ p ∣ n)
    {i : ℤ} (x : cohom (ZMod n) U.obj.X i)
    (hx : pullH _ (spl w U.obj) _ x = 0) :
    ∃ (V : AP R) (f : V.obj ⟶ U.obj), IsNeighborhood p f.hom ∧
      pullH _ f.hom _ x = 0

section

variable (j : R →+* k) (s : k →+* ℂ) (X : SchFT R) (i : ℤ)

def ebB (n : ℕ) :
    cohom (ZMod n) (SpecFib j X) i →ₗ[ZMod n]
      (Fib j X).HB (Sp.pt s) (ZMod n) i :=
  (((Fib j X).EB (Sp.pt s) _ _).comp
    (Cell.singleEX (SFT.forget _) (ZMod n) i _).symm.toLinearMap.toAddMonoidHom).toZModLinearMap n

def genB (n : ℕ) :
    cohom (ZMod n) X.X i →ₗ[ZMod n] (Fib j X).HB (Sp.pt s) (ZMod n) i :=
  (ebB j s X i n).comp (pullH _ (spl j X) i)

variable [ArtinKit] [IsAlgClosed k]

def beZ (l : ℕ) [Fact l.Prime] :
    (Fib j X).HB (Sp.pt s) ℤ_[l] i ≃ₗ[ℤ_[l]]
      cohomZ (SpecFib j X) l i :=
  ((Fib j X).BETIsoZ (Sp.pt s) l i).trans (Cell.singleETZX (SFT.forget _) l i _)

def genZ (l : ℕ) [Fact l.Prime] :
    cohomZ X.X l i →ₗ[ℤ_[l]] (Fib j X).HB (Sp.pt s) ℤ_[l] i :=
  (beZ j s X i l).symm.toLinearMap.comp (pullZ l i (spl j X))

def beQ (l : ℕ) [Fact l.Prime] :
    (Fib j X).HB (Sp.pt s) ℚ_[l] i ≃ₗ[ℚ_[l]]
      cohomQ (SpecFib j X) l i :=
  ((Fib j X).BETIso (Sp.pt s) l i).trans (Cell.singleETX (SFT.forget _) l i _)

def genQ (l : ℕ) [Fact l.Prime] :
    cohomQ X.X l i →ₗ[ℚ_[l]] (Fib j X).HB (Sp.pt s) ℚ_[l] i :=
  (beQ j s X i l).symm.toLinearMap.comp (pullQ l i (spl j X))

lemma ebB_bij (n : ℕ) [NeZero n] : Bijective (ebB j s X i n) :=
  (ArtinKit.EB (Fib j X) (Sp.pt s) n i).comp (LinearEquiv.bijective _)

end

section Square

variable {L A B C D E : Type*} [CommRing L]
 [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
 [Module L A] [Module L B] [Module L C] [Module L D] [Module L E]
 (a : A →ₗ[L] C) (b : B →ₗ[L] C)
 (g : A →ₗ[L] D) (h : B →ₗ[L] E)

/-- The graph of a map identified with a fiber product;
`D = A` via g, `E = B = C` via h and b. -/
structure Plot (f : D →ₗ[L] E) : Prop where
  bijB : Bijective b
  bijG : Bijective g
  bijH : Bijective h
  graph (x y) : f (g x) = h y ↔ a x = b y

lemma exists_plot (hb : Bijective b) (hg : Bijective g) (hh : Bijective h) :
    ∃ f, Plot a b g h f := by
  let i := LinearEquiv.ofBijective b hb
  let j := LinearEquiv.ofBijective g hg
  refine ⟨h.comp (i.symm.toLinearMap.comp (a.comp j.symm.toLinearMap)), hb, hg, hh, fun x y => ?_⟩
  change h (i.symm (a (j.symm (j x)))) = h y ↔ _
  rw [hh.1.eq_iff, j.symm_apply_apply, i.symm_apply_eq]
  rfl

end Square

section

variable (j : R →+* k) (s : k →+* ℂ) (w : R →+* σ) (U : Test R p) (i : ℤ)

abbrev LinkB (f : YHom j s U i (ZMod n)) :=
  Plot (pullH _ (spl w U.src.obj) i) (pullH _ (splStd w U) i)
    (genB j s U.src.obj i n) (genB j s (std U) i n) f

variable [ArtinKit] [IsAlgClosed k]

abbrev LinkZ (f : YHom j s U i ℤ_[l]) :=
  Plot (pullZ l i (spl w U.src.obj)) (pullZ l i (splStd w U))
    (genZ j s U.src.obj i l) (genZ j s (std U) i l) f

abbrev LinkQ (f : YHom j s U i ℚ_[l]) :=
  Plot (pullQ l i (spl w U.src.obj)) (pullQ l i (splStd w U))
    (genQ j s U.src.obj i l) (genQ j s (std U) i l) f

structure Links : Prop extends Works j s U i where
  linkB {n : ℕ} (hn : ¬ p ∣ n) : LinkB j s w U i (YB j s U i n)
  linkZ {l : ℕ} [Fact l.Prime] (hl : l ≠ p) : LinkZ j s w U i (YZ j s U i l)
  linkQ {l : ℕ} [Fact l.Prime] (hl : l ≠ p) : LinkQ j s w U i (YQ j s U i l)

end

/-- Étale calibration of y. -/
class YLinks : Prop where
  links [ArtinKit] {R k σ : Type} [CommRing R] [Field k] [Field σ]
    [IsAlgClosed k] [IsAlgClosed σ]
    {p : ℕ} [Fact p.Prime]
    {j : R →+* k} (hj : IsVal p j) (s : k →+* ℂ)
    {w : R →+* σ} (hw : Surjective w) [IsLocalHom w]
    (U : Test R p) (i : ℤ) :
    Links j s w U i

section

variable [ArtinKit] [IsAlgClosed k] (j : R →+* k) (s : k →+* ℂ)
 (X : SchFT R) (i : ℤ)

lemma eb_beZ (x : (Fib j X).HB (Sp.pt s) ℤ_[l] i) (a : ℕ) :
    ebB j s X i (l^a) (beZ j s X i l x a) =
      Cell.coeffB _ _ _ (PadicInt.toZModPow a) x := by
  let e := Cell.singleEX (SFT.forget _) (ZMod (l^a)) i (X.baseChange (Sp.map j))
  change (Fib j X).EB _ _ _ (e.symm (e (((Fib j X).BETIsoZ (Sp.pt s) l i x) a))) = _
  rw [e.symm_apply_apply]
  exact Cell.EB_BETIsoZ ..

lemma be_toRat (x : (Fib j X).HB (Sp.pt s) ℤ_[l] i) :
    beQ j s X i l (Cell.castB _ _ _ ℤ_[l] ℚ_[l] x) =
      (tower _ _ _).toRat (beZ j s X i l x) := by
  erw [beQ, LinearEquiv.trans_apply, Cell.BETIso_toRat]
  exact (Cell.singleEtTowerX (SFT.forget _) l i (X.baseChange (Sp.map j))).rat_toRat _

lemma be_genZ (x : cohomZ X.X l i) :
    beZ j s X i l (genZ j s X i l x) = pullZ l i (spl j X) x :=
  (beZ ..).apply_symm_apply _

lemma be_genQ (x : cohomQ X.X l i) :
    beQ j s X i l (genQ j s X i l x) = pullQ l i (spl j X) x :=
  (beQ ..).apply_symm_apply _

lemma red_genZ (x : cohomZ X.X l i) (a : ℕ) :
    Cell.coeffB _ _ _ (PadicInt.toZModPow a) (genZ j s X i l x) =
      genB j s X i (l^a) (x a) := by
  rw [← eb_beZ, be_genZ]
  rfl

lemma cast_genZ (x : cohomZ X.X l i) :
    Cell.castB _ _ _ ℤ_[l] ℚ_[l] (genZ j s X i l x) =
      genQ j s X i l ((tower _ _ _).toRat x) := by
  apply (beQ j s X i l).injective
  rw [be_toRat, be_genZ, be_genQ]
  exact ((pullTower l i (spl j X)).rat_toRat x).symm

lemma HBZ_ext {x y : (Fib j X).HB (Sp.pt s) ℤ_[l] i}
    (h : ∀ a, Cell.coeffB _ _ _ (PadicInt.toZModPow a) x =
               Cell.coeffB _ _ _ (PadicInt.toZModPow a) y) :
    x = y := by
  apply (beZ j s X i l).injective
  ext a
  apply (ebB_bij j s X i (l^a)).injective
  rw [eb_beZ, eb_beZ, h]

end

section
variable {j : R →+* k} {s : k →+* ℂ} {U : Test R p} {i : ℤ}

lemma YBSpec.eq_y {f} (h : YBSpec j s U i n f) : f = YB j s U i n := by
  have g := YB_good j s U i n ⟨f,h⟩
  exact LinearMap.ext fun x => (h _ _).mp ((g x _).mpr rfl)

lemma YZSpec.eq_y [ArtinKit] [IsAlgClosed k] {f} (h : YZSpec j s U i l f) :
    f = YZ j s U i l := by
  have g := YZ_good j s U i l ⟨f,h⟩
  exact LinearMap.ext fun x => HBZ_ext j s (std U) i (fun a => (h a x).trans (g a x).symm)

lemma YQSpec.eq_y [Cell.HBFinite] {f} (h : YQSpec j s U i l f) :
    f = YQ j s U i l := by
  have g := YQ_good j s U i l ⟨f,h⟩
  refine LinearMap.ext fun x => ?_
  induction x using (Cell.isBaseChange_castB _ _ _ ℤ_[l] ℚ_[l]).inductionOn with
  | tmul x => exact (h x).symm.trans (g x)
  | add _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ a => rw [map_smul,map_smul,a]

end

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
