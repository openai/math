module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
public import OAI.NumberTheory.Transcendence.Geo.Betti.Comparison
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# The comparison is an isomorphism and functorial

For cells of spaces satisfying `BettiRegular`. The `Zig` underlying
relation on cohomology classes has functoriality properties even
without that hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function Opposite

namespace OAI.NumberTheory.Transcendence.Betti

variable {A : Type} [AddCommGroup A] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {i : ℤ}

lemma ClassZig.pull {x : cohom A X i} {y : sheafCohom A X i} (h : ClassZig x y)
    (f : C(Y,X)) :
    ClassZig ((pull A f).H i x) ((sheafPull A f).H i y) :=
  let t := (TopCat.ofHom f).op
  (Cx.Hom.H_square ((toMiddle A).naturality t) i x).symm.trans
    ((congrArg (((middle A).map t).H i) h).trans
      (Cx.Hom.H_square ((constToMiddle A).naturality t) i y))

lemma classZig_const (a : A) :
    ClassZig (constClass X a)
      ((coeffUnit (TopSite X) (Cx.single 0 A)).H 0 ((Cx.single.HEquiv 0 A).symm a)) := by
  rw [← augMap_constClass]
  exact Cx.Hom.H_square (toMiddle_aug (op (TopCat.of X))) ..

lemma ClassZig.post {x : cohom A X i} {y : sheafCohom A X i} (h : ClassZig x y)
    {B : Type} [AddCommGroup B] (a : A →+ B) :
    ClassZig ((post X a).H i x)
      (((theoryPost a).app (op (TopCat.of X))).H i y) :=
  let z := op (TopCat.of X)
  (Cx.Hom.H_square (congrArg (fun t => t.app z) (middlePost_toMiddle a)) i x).symm.trans
    ((congrArg (((middlePost a).app z).H i) h).trans
      (Cx.Hom.H_square
        (congrArg (fun t => t.app z) (middlePost_constToMiddle a)) i y))

namespace BettiRegular

lemma betSh_eq (h : BettiRegular X) (x y) :
    betSh A X i x = y ↔ ClassZig x y :=
  bridgeOver_eq (h.qiso_constToMiddle i) x y

lemma shBet_eq (h : BettiRegular X) (y x) :
    shBet A X i y = x ↔ ClassZig x y :=
  (bridgeOver_eq (h.qiso_toMiddle i) y x).trans eq_comm

lemma zig_shBet (h : BettiRegular X) (y) : ClassZig (shBet A X i y) y :=
  (h.shBet_eq ..).mp rfl

lemma zig_betSh (h : BettiRegular X) (x) : ClassZig x (betSh A X i x) :=
  (h.betSh_eq ..).mp rfl

lemma shBet_betSh (h : BettiRegular X) (x) : shBet A X i (betSh A X i x) = x :=
  (h.shBet_eq ..).mpr (h.zig_betSh x)

lemma betSh_shBet (h : BettiRegular X) (y) : betSh A X i (shBet A X i y) = y :=
  (h.betSh_eq ..).mpr (h.zig_shBet y)

lemma bijective_shBet (h : BettiRegular X) : Bijective (shBet A X i) :=
  ⟨LeftInverse.injective h.betSh_shBet, RightInverse.surjective h.shBet_betSh⟩

lemma bijective_betSh (h : BettiRegular X) : Bijective (betSh A X i) :=
  ⟨LeftInverse.injective h.shBet_betSh, RightInverse.surjective h.betSh_shBet⟩

end BettiRegular
end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {J : Type*} [Category* J] (X : Cell J)
    (F : J ⥤ TopCat.{0}) (A : Type) [AddCommGroup A] (i : ℤ)

lemma zigs_of (h : ∀ j, BettiRegular (F.obj (X.X j))) : X.Zigs F A i where
  left := X.qiso_cohNat (f := (toMiddle A).whisker F.op) (fun j => (h j).qiso_toMiddle) i
  right := X.qiso_cohNat (f := (constToMiddle A).whisker F.op)
    (fun j => (h j).qiso_constToMiddle) i

lemma zigs (h : ∀ j, BettiRegular (F.obj j)) : X.Zigs F A i :=
  X.zigs_of F A i fun _ => h _

abbrev viaZig (h : ∀ j, BettiRegular (F.obj j)) :
    X.HS F A i ≃+ X.HSh F A i :=
  (X.zigs F A i h).equiv

variable {X F A i}

lemma Zigs.bijective_betSh (h : X.Zigs F A i) : Bijective (X.betSh F A i) :=
  h.equiv.bijective

lemma Zigs.bijective_shBet (h : X.Zigs F A i) : Bijective (X.shBet F A i) :=
  h.equiv.symm.bijective

private lemma eq_iff_image {P Q : Type*} (m : P → Q) (hm : Injective m)
    {a b : P} {c d : Q} (l : m a = c) (r : m b = d) : a = b ↔ c = d := by
  rw [← l, ← r, hm.eq_iff]

lemma zig_single_iff (j : J) (x : (single j).HS F A i) (y : (single j).HSh F A i) :
    Zig x y ↔ ClassZig ((cohSingleIso (via F A) j).hom.H i x)
      ((cohSingleIso (F.op ⋙ sheafTheory A) j).hom.H i y) := by
  exact eq_iff_image _ (Cx.isoH (cohSingleIso _ j) i).injective
    (Cx.Hom.H_square (cohSingleIso_nat _ ((toMiddle A).whisker F.op) j) i x)
    (Cx.Hom.H_square (cohSingleIso_nat _ ((constToMiddle A).whisker F.op) j) i y)

variable (F A)

lemma zig_shift_iff {s j : ℤ} (d : s + j = i) (x : (X.shift s).HS F A i)
    (y : (X.shift s).HSh F A i) :
    Zig x y ↔ Zig (X.HShift (via F A) d x) (X.HShift (F.op ⋙ sheafTheory A) d y) :=
  eq_iff_image _ (X.HShift (F.op ⋙ middle A) d).injective
    (HShift_nat _ d ((toMiddle A).whisker F.op) x)
    (HShift_nat _ d ((constToMiddle A).whisker F.op) y)

variable {F A}

lemma Zig.pull {x : X.HS F A i} {y : X.HSh F A i} (h : Zig x y)
    {Y : Cell J} (f : Y ⟶ X) :
    Zig ((pull (via F A) f).H i x)
      (((topSites.pre F).constants A).hpull f i y) :=
  h.maps ((Cell.pull (F.op ⋙ middle A) f).H i)
    (Cx.Hom.H_square (cohNat_naturality ((toMiddle A).whisker F.op) f) i x)
    (Cx.Hom.H_square (cohNat_naturality ((constToMiddle A).whisker F.op) f) i y)

lemma Zig.delta {x : X.HS F A i} {y : X.HSh F A i} (h : Zig x y)
    {Y : Cell J} (f : X ⟶ Y) {j : ℤ} (e : i+1=j) :
    Zig (coneδ (via F A) f e x) (coneδ (F.op ⋙ sheafTheory A) f e y) :=
  h.maps (coneδ (F.op ⋙ middle A) f e)
    (DFunLike.congr_fun ((coneLES_nat _ f ((toMiddle A).whisker F.op)).comm_δ e) x)
    (DFunLike.congr_fun ((coneLES_nat _ f ((constToMiddle A).whisker F.op)).comm_δ e) y)

lemma zig_map_iff {K : Type*} [Category* K] (L : J ⥤ K) (G : K ⥤ TopCat.{0})
    (x : (X.map L).HS G A i) (y : (X.map L).HSh G A i) :
    Zig x y ↔ Zig (F := L ⋙ G)
      ((X.cohMapIso L (via G A)).hom.H i x)
      (((topSites.pre G).constants A).hpre L X i y) :=
  eq_iff_image _ (Cx.isoH (X.cohMapIso L (G.op ⋙ middle A)) i).injective
    (Cx.Hom.H_square (cohMapIso_nat L _ ((toMiddle A).whisker G.op)) i x)
    (Cx.Hom.H_square (cohMapIso_nat L _ ((constToMiddle A).whisker G.op)) i y)

open Functor

lemma cohNat_H_whisker {K : Type*} [Category* K] {P : Kᵒᵖ ⥤ Cx} {Q : Kᵒᵖ ⥤ Cx}
    {D E : J ⥤ K} (t : D ⟶ E) (a : Cx.NatX P Q) (x) :
    (X.cohNat (.ofNatTrans (whiskerRight (NatTrans.op t) Q))).H i
        ((X.cohNat (a.whisker E.op)).H i x) =
      (X.cohNat (a.whisker D.op)).H i ((X.cohNat (.ofNatTrans (whiskerRight (NatTrans.op t) P))).H i x) := by
  apply X.cohNat_H_square
  exact Cx.NatX.ext fun j => a.naturality ((NatTrans.op t).app j)

lemma Zig.nat {x : X.HS F A i} {y : X.HSh F A i} (h : Zig x y)
    {G : J ⥤ TopCat.{0}} (t : G ⟶ F) :
    Zig ((X.cohNat (viaPull A t)).H i x) ((topSites.preMap t).restrict X A i y) :=
  h.maps _ (cohNat_H_whisker t (toMiddle A) x) (cohNat_H_whisker t (constToMiddle A) y)

end OAI.NumberTheory.Transcendence.Cell
