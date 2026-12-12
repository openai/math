module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Moments
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Universal
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.PointClassifier
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Rational
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Global
import OAI.NumberTheory.Transcendence.Geo.Simplicial.Normalization

/-!
# Slant theorem for probes

Our input for geometry: the probe takes classes from discrete evaluation
on Y, with all its classes into the GL telescope represented this way.

Given y in a probe group of a cell over BMat₁, we find a finite stage of
classification, for some high dyadic rank, on which the telescope image
of y (expanded in diagonals) also comes through a discrete cell.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

namespace SlantProbe

open KTheory.Stable Modular.Segre BMat Parts EBar Classifier Cell

section
open Simplicial SC

abbrev cast : ℤ →+ ℚ := (Int.castRingHom ℚ).toAddMonoidHom

lemma rational_chains (X : SSet.{0}) : RationalMono (SC.chainCoeff X cast) := by
  constructor
  · intro i
    rw [chainCoeff_eq]
    intro x y e
    rcases le_or_gt i 0 with hi|hi
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, -(n:ℤ) = i := ⟨(-i).toNat, by omega⟩
      obtain ⟨a,rfl⟩ := (place (free ℤ X) (n := n) rfl).surjective x
      obtain ⟨b,rfl⟩ := (place (free ℤ X) (n := n) rfl).surjective y
      rw [simpMap_place, simpMap_place] at e
      have coeff (a : (free ℤ X) _⦋n⦌) (s) :
          Finsupp.applyAddHom s ((freeCoeff X cast).app _ a) = cast (Finsupp.applyAddHom s a) := by
        induction a using free_induction with
        | zero => simp
        | add _ _ h g => rw [map_add, map_add, h, g, map_add, map_add]
        | atom x a =>
          rw [freeCoeff_atom]
          classical
          change Finsupp.single _ _ _ = cast (Finsupp.single _ _ _)
          simp [Finsupp.single_apply]
      congr 1
      apply Finsupp.ext
      intro s
      change Finsupp.applyAddHom s a = Finsupp.applyAddHom s b
      apply_fun cast
      · rw [← coeff, ← coeff, (place _ _).injective e]
      · exact Int.cast_injective
    · exact (simpCx_isLE _ i hi).allEq x y
  · intro i x
    induction x using chain_induction with
    | zero => exact .zero _
    | add _ _ h g => exact h.add g
    | single n h s r =>
      have c := Clears.map ((chainCoeff X cast).f i) (SC.single X h s 1)
      rw [chainCoeff_single, show cast 1 = 1 from Int.cast_one] at c
      simpa [← single_smul] using c.smul r

end

variable (k : Type) [Field k]

abbrev target (r : ℕ) := globalize k (GLChains r)

def rationalize (r : ℕ) : Chains (base k (Rows r)) ⟶ target k r where
  app _ := SC.chainCoeff _ cast
  naturality _ _ f := SC.chainCoeff_nat cast ((base k (Rows r)).map f)

variable {k}

def trace {r : ℕ} {L : Cell (BMat k (Rows r))} (f : Classifier L) :
    (ground L).yoneda ⟶ target k r :=
  down f ≫ rationalize k r

abbrev diag {r} (s : Moments.Subsets r) : Rho (Rows 0) (Rows r) := Rho.diag s

lemma diag_trace {L : Cell (BMat k (Rows 0))} (f : Classifier L)
    {r} (s : Moments.Subsets r) :
    yonedaMap (identify L (diag s)) ≫ trace (push (diag s) f) =
      trace f ≫ globalizeMap k (Moments.includeDiag s) := by
  rw [trace, ← Category.assoc, down_push, Category.assoc, trace, Category.assoc]
  exact congrArg _ (NatTrans.ext (funext fun _ =>
    SC.chainCoeff_nat cast ((baseMap k (diag s)).app _)))

variable (F : Probe (SmFT k)ᵒᵖ)
variable (Y : SmFT k) (j : ℕ)

structure Eval where
  fn : ∀ P : (SmFT k)ᵒᵖ ⥤ Cx.{0}, (P.obj (Opposite.op Y)).H (-(j:ℤ)) →+ F.H P 0
  nat : ∀ {P Q} (f : P ⟶ Q) x, fn _ ((f.app _).H _ x) = F.map f 0 (fn _ x)
  surj : Function.Surjective (fn (globalize k TelGL))

open scoped Matrix

variable {F Y j}

lemma point (e : Eval F Y j) {r} (x : ((target k r).obj (Opposite.op Y)).H (-(j:ℤ))) :
    ∃ (S : Cell (SingleObj (GL (Rows r) (Func Y))))
      (_ : ∀ i, 0 ≤ S.deg i ∧ S.deg i ≤ j) (f : Classifier (S.map (BMat.single _ Y)))
      (y : F.H (ground (S.map (BMat.single _ Y))).yoneda 0),
      F.map (trace f) 0 y = e.fn _ x := by
  have c : RationalMono ((rationalize k r).app (Opposite.op Y)) := rational_chains _
  obtain ⟨n,hn,x',h⟩ := c.clears_H _ x
  obtain ⟨S,f,hS,z,hz⟩ := PointClassifier.lift_class _ Y j x'
  refine ⟨S,hS,f,(n:ℚ)⁻¹ • e.fn _ z, ?_⟩
  rw [trace, map_rat_smul, Probe.map_comp_apply, ← e.nat, ← e.nat, hz, h, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ n, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

abbrev branch (L : Cell (BMat k (Rows 0))) {r} (s : Moments.Subsets r)
    {D : Cell (BMat k (Rows r))} (b : L.map (diag s).push ⟶ D) : ground L ⟶ ground D :=
  identify L (diag s) ≫ forgetMap b

variable {L : Cell (BMat k (Rows 0))}

def weightY (x : F.H (ground L).yoneda 0) {r} (s : Moments.Subsets r) :
    F.H (ground (L.map (diag s).push)).yoneda 0 :=
  Moments.weight r s • F.map (yonedaMap (identify L (diag s))) 0 x

lemma passes (e : Eval F Y j) (f : Classifier L) (x : F.H (ground L).yoneda 0) :
    ∀ᶠ r in atTop, ∃ (S : Cell (SingleObj (GL (Rows r) (Func Y))))
      (_ : ∀ i, 0 ≤ S.deg i ∧ S.deg i ≤ j)
      (g : Classifier (S.map (BMat.single _ Y))), ∃ y,
      F.map (down g) 0 y =
        ∑ s : Moments.Subsets r, F.map (down (push (diag s) f)) 0 (weightY x s) := by
  have p : ∀ᶠ r in atTop, ∃ z, e.fn (target k r) z =
      ∑ s, Moments.weight r s • F.map (globalizeMap k (Moments.includeDiag s)) 0
        (F.map (trace f) 0 x) :=
    Moments.eventually_lift F.rings (Func Y) 0 (-(j:ℤ))
      (fun P => e.fn (globalize k P)) (fun q => e.nat (globalizeMap k q)) e.surj
      (F.map (trace f) 0 x)
  filter_upwards [p] with r ⟨z,hz⟩
  obtain ⟨S,hS,g,y,hy⟩ := point e z
  refine ⟨S,hS,g,y,?_⟩
  apply (F.weq_of_rationalMono (rationalize k r) (fun _ => rational_chains _) 0).injective
  rw [map_sum, ← Probe.map_comp_apply, ← trace, hy, hz]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Probe.map_comp_apply, ← diag_trace, weightY, ← Probe.map_comp_apply, ← trace,
    map_rat_smul, Probe.map_comp_apply]

lemma slant (e : Eval F Y j) (p : ground L ⟶ tip k) (x : F.H (ground L).yoneda 0) :
    ∀ᶠ r in atTop, ∃ (D : Cell (BMat k (Rows r))) (ε : ground D ⟶ tip k)
      (S : Cell (SingleObj (GL (Rows r) (Func Y))))
      (a : S.map (BMat.single _ Y) ⟶ D)
      (b : ∀ s : Moments.Subsets r, L.map (diag s).push ⟶ D)
      (y : F.H (ground (S.map (BMat.single _ Y))).yoneda 0),
      (∀ i, 0 ≤ D.deg i) ∧ (∀ i, 0 ≤ S.deg i ∧ S.deg i ≤ j) ∧
      (∀ s, branch L s (b s) ≫ ε = p) ∧
      F.map (yonedaMap (forgetMap a)) 0 y =
        ∑ s, Moments.weight r s • F.map (yonedaMap (branch L s (b s))) 0 x := by
  obtain ⟨f,rfl⟩ := exists_of_aug p
  filter_upwards [passes e f x] with r ⟨S,hS,g,y,h⟩
  obtain ⟨D,d,a,b,hD,-,hb,w⟩ := Universal.finite_relation F _ _ _ _ h
  refine ⟨D, aug d, S, a, b, y, hD,hS, fun s => ?_, w.trans ?_⟩
  · rw [branch, Category.assoc, ← aug_pre, hb, aug_push]
  · simp only [Universal.push, weightY, map_rat_smul, branch, yonedaMap_comp,
      Probe.map_comp_apply]

end SlantProbe

end OAI.NumberTheory.Transcendence.MixedTate.DAK
