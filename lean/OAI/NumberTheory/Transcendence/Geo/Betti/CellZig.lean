module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Zigzag
public import OAI.NumberTheory.Transcendence.Geo.Topos.CellH
public import OAI.NumberTheory.Transcendence.Lefschetz.HS

/-!
# Singular–sheaf comparison, including for cells: definitions

The maps in each direction on cohomology are totalized: invert the
relevant leg of the zigzag in the given degree, with 0 fallback. For
use on suitable spaces, where both legs are quasi-isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence

section

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

open Classical in
/-- `r⁻¹ ∘ l` with zero fallback. -/
def bridgeOver (l : A →+ C) (r : B →+ C) : A →+ B :=
  if hr : Bijective r then (AddEquiv.ofBijective r hr).symm.toAddMonoidHom.comp l else 0

lemma bridgeOver_eq {l : A →+ C} {r : B →+ C} (hr : Bijective r)
    (x : A) (y : B) :
    bridgeOver l r x = y ↔ l x = r y := by
  rw [bridgeOver, dite_eq_left hr]
  exact (AddEquiv.ofBijective r hr).symm_apply_eq

lemma bridgeOver_apply (l : A →+ C) (r : B →+ C) (p : A → A) (q : B → B) (q0 : q 0 = 0)
    (h : ∀ {x y}, l x = r y → l (p x) = r (q y)) (x : A) :
    bridgeOver l r (p x) = q (bridgeOver l r x) := by
  by_cases hr : Bijective r
  · rw [bridgeOver_eq hr]
    exact h ((bridgeOver_eq hr ..).mp rfl)
  rw [bridgeOver, dite_eq_right hr]; exact q0.symm

end

section

variable {J : Type*} [Category* J] {K : Type*} [Ring K]

lemma Coeffs.smulMap_hcell {S : Sites J} (A : Coeffs S) [A.Scalar K]
    (W : Cell J) (i : ℤ) (r : K) (x) :
    (A.smulMap r).hcell W i x = r • x := by
  have h : W.cohNat (A.smulMap r).rg = (W.coh A.Rsections).smulMap r := by
    apply Cx.Hom.ext
    intro n a
    refine Cell.coh_ext fun j q => ?_
    rw [Cell.val_cohNat, rg_smulMap_app]; rfl
  rw [Hom.hcell, h, Cx.smulMap_H_apply]

lemma Sites.Map.contra_id_smulMap (S : Sites J) (W : Cell J)
    {A : Type*} [AddCommGroup A] [Module K A] (i : ℤ) (r : K) (x) :
    (id S).contra W i (DistribSMul.toAddMonoidHom A r) x = r • x := by
  rw [contra_id_eq]
  exact (S.constants A).smulMap_hcell W i r x

lemma Cell.cohNat_H_square {F : Jᵒᵖ ⥤ Cx} {G : Jᵒᵖ ⥤ Cx} {G' : Jᵒᵖ ⥤ Cx}
    {D : Jᵒᵖ ⥤ Cx} {f : Cx.NatX F G} {g : Cx.NatX G D}
    {f' : Cx.NatX F G'} {g' : Cx.NatX G' D}
    (h : g.comp f = g'.comp f') (W : Cell J) (i : ℤ) (x) :
    (W.cohNat g).H i ((W.cohNat f).H i x) =
      (W.cohNat g').H i ((W.cohNat f').H i x) :=
  Cx.Hom.H_square (by rw [← W.cohNat_comp, ← W.cohNat_comp, h]) i x

end

namespace Cell

open Betti

variable {J : Type*} [Category* J] (X : Cell J)
  (F : J ⥤ TopCat.{0}) (A : Type) [AddCommGroup A] (i : ℤ)

/-- Sheaf-side cohomology. -/
abbrev HSh := (topSites.pre F).H X A i

abbrev HZig := (X.coh (F.op ⋙ middle A)).H i

def zig : X.HS F A i →+ X.HZig F A i :=
  (X.cohNat ((toMiddle A).whisker F.op)).H i

def zag : X.HSh F A i →+ X.HZig F A i :=
  (X.cohNat ((constToMiddle A).whisker F.op)).H i

def betSh : X.HS F A i →+ X.HSh F A i :=
  bridgeOver (X.zig F A i) (X.zag F A i)

def shBet : X.HSh F A i →+ X.HS F A i :=
  bridgeOver (X.zag F A i) (X.zig F A i)

structure Zigs : Prop where
  left : Bijective (X.zig F A i)
  right : Bijective (X.zag F A i)

variable {X F A i}

def Zig (x : X.HS F A i) (y : X.HSh F A i) : Prop :=
  X.zig F A i x = X.zag F A i y

namespace Zigs

lemma betSh_eq (h : X.Zigs F A i) (x y) :
    X.betSh F A i x = y ↔ Zig x y :=
  bridgeOver_eq h.right x y

lemma shBet_eq (h : X.Zigs F A i) (y x) :
    X.shBet F A i y = x ↔ Zig x y :=
  (bridgeOver_eq h.left y x).trans eq_comm

lemma zig_betSh (h : X.Zigs F A i) (x) : Zig x (X.betSh F A i x) :=
  (h.betSh_eq ..).mp rfl

lemma zig_shBet (h : X.Zigs F A i) (y) : Zig (X.shBet F A i y) y :=
  (h.shBet_eq ..).mp rfl

lemma betSh_shBet (h : X.Zigs F A i) (y) : X.betSh F A i (X.shBet F A i y) = y :=
  (h.betSh_eq ..).mpr (h.zig_shBet y)

lemma shBet_betSh (h : X.Zigs F A i) (x) : X.shBet F A i (X.betSh F A i x) = x :=
  (h.shBet_eq ..).mpr (h.zig_betSh x)

def equiv (h : X.Zigs F A i) : X.HS F A i ≃+ X.HSh F A i where
  __ := X.betSh F A i
  invFun := X.shBet F A i
  left_inv := h.shBet_betSh
  right_inv := h.betSh_shBet

lemma equiv_apply (h : X.Zigs F A i) (x) : h.equiv x = X.betSh F A i x := rfl
lemma equiv_symm_apply (h : X.Zigs F A i) (y) : h.equiv.symm y = X.shBet F A i y := rfl

end Zigs

variable {x : X.HS F A i} {y : X.HSh F A i}

lemma Zig.maps {D : Type*} [Category* D] {Y : Cell D} {G : D ⥤ TopCat.{0}}
    {B : Type} [AddCommGroup B] {j : ℤ} (h : Zig x y)
    {u : Y.HS G B j} {v : Y.HSh G B j}
    (m : X.HZig F A i → Y.HZig G B j)
    (l : m (X.zig F A i x) = Y.zig G B j u)
    (r : m (X.zag F A i y) = Y.zag G B j v) :
    Zig u v :=
  l.symm.trans ((congrArg m h).trans r)

lemma Zig.post (h : Zig x y) {B : Type} [AddCommGroup B] (a : A →+ B) :
    Zig (X.postS F i a x) ((Sites.Map.id (topSites.pre F)).contra X i a y) := by
  rw [Sites.Map.contra_id_eq]
  refine h.maps ((X.cohNat ((middlePost a).whisker F.op)).H i) ?_ ?_
  · exact X.cohNat_H_square (f' := (Cx.NatX.ofNatTrans (postNat a)).whisker F.op)
      (congrArg (fun z => z.whisker F.op) (middlePost_toMiddle a)) i x
  · exact X.cohNat_H_square (f' := (theoryPost a).whisker F.op)
      (congrArg (fun z => z.whisker F.op) (middlePost_constToMiddle a)) i y

variable {K : Type*} [Ring K] [Module K A]

lemma Zig.smul (h : Zig x y) (r : K) : Zig (r • x) (r • y) := by
  rw [← X.postS_smulMap, ← Sites.Map.contra_id_smulMap _ X]
  exact h.post _

variable (X F A i)

lemma betSh_smul (r : K) (x) :
    X.betSh F A i (r • x) = r • X.betSh F A i x :=
  bridgeOver_apply _ _ (r • ·) (r • ·) (smul_zero r) (fun h => Zig.smul h r) x

lemma shBet_smul (r : K) (y) :
    X.shBet F A i (r • y) = r • X.shBet F A i y :=
  bridgeOver_apply _ _ (r • ·) (r • ·) (smul_zero r)
    (fun h => Eq.symm (Zig.smul h.symm r)) y

end Cell

namespace Betti

open Opposite

variable (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (i : ℤ)

abbrev sheafCohom := ((CxSh.const (TopSite X) (Cx.single 0 A)).Rsections).H i

def betSh : cohom A X i →+ sheafCohom A X i :=
  bridgeOver (((toMiddle A).app (op (TopCat.of X))).H i)
    (((constToMiddle A).app (op (TopCat.of X))).H i)

def shBet : sheafCohom A X i →+ cohom A X i :=
  bridgeOver (((constToMiddle A).app (op (TopCat.of X))).H i)
    (((toMiddle A).app (op (TopCat.of X))).H i)

variable {A X i}

def ClassZig (x : cohom A X i) (y : sheafCohom A X i) : Prop :=
  ((toMiddle A).app (op (TopCat.of X))).H i x =
    ((constToMiddle A).app (op (TopCat.of X))).H i y

end Betti
end OAI.NumberTheory.Transcendence
