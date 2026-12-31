module

public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.Amplifier
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Constant pack on passive ranked ultraproduct
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Stock.Step

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type} {U : UFrame I} {H : Ac.{0}} [Abel H] [Measured H]
  [Tensor H] [TensorMeasured H] [Serre.Available.{0}]
  {S : Store.{0}} {B : ChartBook S} {K : PackOn B H}

local notation "P" => U.ranked (fun _ => H)
local notation "w" => WireSys.ofCategory H
local notation "u" => WireSys.ofCategory (ULPlan.cat P)
local notation "L" => K.after (U.rankedDiagT H)

omit [Tensor H] [TensorMeasured H] in
private theorem by_range (X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    ∃ (Y : (P).cat) (f : ∀ i, Mor (Y.rep i) (X.rep i)), p = fun i => (f i).range := by
  let r := (P).rawSub X p
  exact ⟨(P).q r.obj, fun i => ((P).eval i).map r.incl, funext fun i =>
    ((P).eval_rawSub X p i).symm⟩

theorem cyl_sub_ranked (X Y : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    (u).ten.cyl Y ((P).sub X p) =
      (P).sub (X ⊗ₒ Y) (fun i => (w).ten.cyl (Y.rep i) (p i)) := by
  obtain ⟨Z,f,rfl⟩ := by_range X p
  change (tRight Y).sub ((P).sub X (fun i => (f i).range)) = _
  rw [ULPlan.sub_range, (tRight_exact Y).sub_range]
  change ((P).map Z X f ▷ₐ Y).range = _
  rw [← ULPlan.map_whiskerRight, ← ULPlan.sub_range]
  exact (P).sub_congr _ (fun i => ((tRight_exact (Y.rep i)).sub_range _).symm)

theorem lcyl_sub_ranked (Y X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    (u).ten.lcyl Y ((P).sub X p) =
      (P).sub (Y ⊗ₒ X) (fun i => (w).ten.lcyl (Y.rep i) (p i)) := by
  rw [TensorPP.lcyl, cyl_sub_ranked]
  exact ((P).sub_push (X ⊗ₒ Y) (Y ⊗ₒ X) (fun i => (tBraid (X.rep i) (Y.rep i)).hom)
    (fun i => (w).ten.cyl (Y.rep i) (p i))).symm

theorem cyl12_sub_ranked (Z Y X : (P).cat) (p : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    (u).ten.cyl12 Z ((P).sub (X ⊗ₒ Y) p) =
      (P).sub (X ⊗ₒ Y ⊗ₒ Z) (fun i => (w).ten.cyl12 (Z.rep i) (p i)) := by
  rw [TensorPP.cyl12, cyl_sub_ranked]
  exact ((P).sub_push ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ Y ⊗ₒ Z)
    (fun i => (tAssoc (X.rep i) (Y.rep i) (Z.rep i)).hom)
    (fun i => (w).ten.cyl (Z.rep i) (p i))).symm

variable {a b c : B.Chart}

private theorem join_sub_ranked (h : B.Split a b c) :
    ((L).join h).hom = (P).map _ _ (fun _ => (K.join h).hom) :=
  Mor.aid_seq ((U.rankedDiagT H).map (K.join h).hom)

private theorem prepend_sub_ranked (X : (P).cat) (h : B.Split a b c) :
    ((L).prepend h X).hom = (P).map _ _ (fun i => (K.prepend h (X.rep i)).hom) := by
  change (tAssoc ((L).bat a) ((L).bat b) X).inv ≫ₐ (((L).join h).hom ▷ₐ X) = _
  erw [join_sub_ranked, ← ULPlan.map_whiskerRight]
  rw [← ULPlan.map_tAssoc_inv, ← ULPlan.map_seq]
  rfl

theorem install_sub_ranked (X : (P).cat) (h : B.Split a b c)
    (p : ∀ i, Sb (K.bat b ⊗ₒ X.rep i)) :
    (L).install u h ((P).sub ((L).bat b ⊗ₒ X) p) =
      (P).sub ((L).bat c ⊗ₒ X) (fun i => K.install w h (p i)) := by
  erw [PackOn.install, prepend_sub_ranked, lcyl_sub_ranked]
  exact ((P).sub_push ((L).bat a ⊗ₒ (L).bat b ⊗ₒ X) ((L).bat c ⊗ₒ X)
    (fun i => (K.prepend h (X.rep i)).hom)
    (fun i => (w).ten.lcyl (K.bat a) (p i))).symm

theorem relocate_sub_ranked (X : (P).cat) {m} (h : B.Sends m a b)
    (p : ∀ i, Sb (K.bat a ⊗ₒ X.rep i)) :
    (L).relocate u h ((P).sub ((L).bat a ⊗ₒ X) p) =
      (P).sub ((L).bat b ⊗ₒ X) (fun i => K.relocate w h (p i)) := by
  have e : ((L).ren h).hom = (P).map _ _ (fun _ => (K.ren h).hom) := rfl
  erw [PackOn.relocate, e, ← ULPlan.map_whiskerRight]
  exact ((P).sub_push ((L).bat a ⊗ₒ X) ((L).bat b ⊗ₒ X)
    (fun i => (K.ren h).hom ▷ₐ X.rep i) p).symm

section

variable (A D : PP (U.ranked (fun _ => H)).cat) (F : ∀ X, A.pred X → D.pred X)

omit [Tensor H] [TensorMeasured H] in
theorem all_map (h : ∀ X Y f p,
    F Y (A.map ((P).map X Y f) p) = D.map ((P).map X Y f) (F X p))
    {X Y} (f : Mor X Y) (p) :
    F Y (A.map f p) = D.map f (F X p) := by
  obtain ⟨Z,s,g,⟨i,l,r⟩,e⟩ := (P).roof f
  have k : A.map ((P).map Z X s) (A.map i p) = p :=
    A.map_hom_inv ⟨_,i,l,r⟩ _
  rw [← k]
  rw [← A.map_seq, e, h, h, ← D.map_seq, e]

omit [Tensor H] [TensorMeasured H] in
theorem all_pre (h : ∀ X Y f p,
    F X (A.pre ((P).map X Y f) p) = D.pre ((P).map X Y f) (F Y p))
    {X Y} (f : Mor X Y) (p) :
    F X (A.pre f p) = D.pre f (F Y p) := by
  obtain ⟨Z,s,g,⟨i,l,r⟩,e⟩ := (P).roof f
  have k : Function.LeftInverse (D.pre i) (D.pre ((P).map Z X s)) :=
    fun q => D.pre_inv_hom ⟨_,i,l,r⟩ q
  apply k.injective
  rw [← h, ← A.pre_seq, e, h, ← D.pre_seq, e]

end
end OAI.NumberTheory.Langlands.Stock.Step
