module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Scope
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.WelcomeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft.Emerge

/-!
# Filing quotients

Take positivity in fog. Apply the scope cut theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

open _root_.CategoryTheory Limits DG Gauge
open scoped Ac

variable {s : Format} {E : Ac.{0}} [Abel E] [Measured E] [Serre.Available.{0}]

namespace Filing

open CategoryTheory.Langlands

variable {C : DGCat.{0}} [Stable C] {P : Price C.triCat}
  {R : Screen s C.triCat E}
  (S : Scope haze (C := fun _ => C) (fun _ => P) (fun _ => R))

variable (P) in
abbrev Cabin := haze.Air (C := fun _ => C) (fun _ => P)

variable (X Y Z : Cabin P)

abbrev eye (f : ∀ n, X.1 n ⟶ Y.1 n) (l) :=
  (S.screen.view l).onTri (X.map Y f)

def cover (l) : IsoA ((S.screen.view l).sample X.z) (run (R.view l) X.1) :=
  (S.compare l).app X

lemma square (f : ∀ n, X.1 n ⟶ Y.1 n) (l) :
    eye S X Y f l ≫ₐ (cover S Y l).hom = (cover S X l).hom ≫ₐ glint R f l :=
  (S.compare l).map X Y f

lemma range (f : ∀ n, X.1 n ⟶ Y.1 n) (l) :
    (cover S Y l).hom.push (eye S X Y f l).range = (glint R f l).range := by
  rw [← Mor.range_seq,square,(cover S X l).hom_epic.range_seq]

lemma accepts (f : ∀ n, X.1 n ⟶ Y.1 n) (h : Admits R f) :
    S.screen.grid.Accepts (TriCat.packMor _ (X.map Y f)) := by
  intro t
  have pull l :
      (cover S Y l).hom.pull (glint R f l).range = (eye S X Y f l).range := by
    rw [← range S X Y, (cover S Y l).hom_monic.pull_push]
  exact (ExactMod.epi_iff (fun k => (cover S Y (s.atTerm t k)).hom)
    (fun _ => (cover S Y _).hom_epic) (fun _ => pull _) (S.edge Y t)).mpr (h t)

lemma reads (f : ∀ n, X.1 n ⟶ Y.1 n) (p : ∀ n, Y.1 n ⟶ Z.1 n)
    (h : S.screen.grid.Coker (TriCat.packMor _ (X.map Y f)) (TriCat.packMor _ (Y.map Z p))) :
    Reads R f p := by
  intro l
  constructor
  · rw [ExactA.iff_range,← range S X Y]
    have e : (eye S X Y f l).range = (eye S Y Z p l).ker := (h.exact l).range
    rw [e,← (cover S Z l).hom_monic.ker_seq,square,Mor.ker_seq,(cover S Y l).hom_epic.push_pull]
  · rw [Mor.epic_iff_range,← range S Y Z]
    have e : (eye S Y Z p l).range = ⊤ := (h.epic l).range
    rw [e,Mor.push_top,(cover S Z l).hom_epic.range]

lemma iso_eye (f : ∀ n, X.1 n ⟶ Y.1 n) (l) :
    (eye S X Y f l).IsIso ↔ (glint R f l).IsIso := by
  constructor
  · intro h
    have e := h.seq (cover S Y l).hom_isIso
    rw [square] at e
    exact e.of_seq_right (cover S X l).hom_isIso
  · intro h
    have e := (cover S X l).hom_isIso.seq h
    rw [← square] at e
    exact e.of_seq_left (cover S Y l).hom_isIso

lemma iso (h : S.Sound) (f : ∀ n, X.1 n ⟶ Y.1 n) (x : S.screen.Pos X.z) :
    IsIso (X.map Y f) ↔ S.screen.Pos Y.z ∧ ∀ l, (glint R f l).IsIso := by
  constructor
  · intro m
    exact ⟨x.of_iso (asIso (X.map Y f)),fun l => (iso_eye S X Y f l).mp
      ((S.screen.view l).map_isIso (f := TriCat.packMor _ (X.map Y f)) m.out)⟩
  · rintro ⟨y,t⟩
    exact ⟨h.sees.good.conservative (f := TriCat.packMor _ (X.map Y f)) x y
      (fun l => (iso_eye S X Y f l).mpr (t l))⟩

variable [BUP.Law]

def Warm (x : ℕ → C.triCat) :=
  ∃ hx, S.screen.Pos (Air.z (⟨x,hx⟩ : Cabin P))

lemma read (h : S.Sound) (f : ∀ n, X.1 n ⟶ Y.1 n)
    {z : ℕ → C.triCat} (p : ∀ n, Y.1 n ⟶ z n)
    (x : S.screen.Pos X.z) (y : S.screen.Pos Y.z)
    (c : ∀ n, QuotientCut P (f n) (p n)) (d : Admits R f) :
    Warm S z ∧ Reads R f p := by
  choose a b g j k t u r s e using c
  let A : Cabin P := ⟨a,X.band.right Y.band (fun n => (t n).ext)⟩
  have cut n : P.IsCut (1/2) (b n) (a n) (z n) := ⟨r n,s n,(u n).ext⟩
  let B : Cabin P := ⟨b,(A.band.cut cut).1⟩
  let Z : Cabin P := ⟨z,(A.band.cut cut).2⟩
  have t' := X.tri Y A f g (.of_forall t)
  have u' := B.tri A Z j k (.of_forall u)
  obtain ⟨hi,lo⟩ := h.cut B A Z (a := 1/2) ⟨by norm_num,by norm_num⟩ cut
    (h.sees.co.ready t' x y (accepts S X Y f d))
  refine ⟨⟨Z.2,lo⟩, reads S X Y Z f p ?_⟩
  have eq : Y.map A g ≫ A.map Z k = Y.map Z p :=
    (Y.map_comp A Z g k).symm.trans (Y.map_congr Z (.of_forall e))
  rw [← eq]
  exact h.sees.co.coker t' u' x y hi lo

def file (proj : R.Projects P) (h : S.Sound) : File P R where
  Warm := Warm S
  high x := (proj.phases x).1
  cool := by
    rintro x ⟨b,w⟩
    refine Screen.pos_iff_zero.mpr fun l j hj =>
      (len_faithful E).eq_zero.mp ((bar_const_zero _).mp
        ((S.pos_iff ⟨_,b⟩).mp w l j hj))
  read {x y _} f p xpos ypos := by
    let X : Cabin P := ⟨x,_,_,.of_forall (fun n => proj.phases (xpos n))⟩
    let Y : Cabin P := ⟨y,_,_,.of_forall (fun n => proj.phases (ypos n))⟩
    exact read S X Y h f p (S.pos X (.of_forall xpos)) (S.pos Y (.of_forall ypos))
  cost := by
    rintro x y f ⟨b,w⟩ ⟨l,r,d⟩
    let X : Cabin P := ⟨x,b⟩
    let Y : Cabin P := ⟨y,l,r,.of_forall d⟩
    refine (X.map_iso_iff Y f).symm.trans ((iso S X Y h f w).trans (and_congr ?_ Iff.rfl))
    exact ⟨fun t => ⟨Y.2,t⟩,fun ⟨_,t⟩ => t⟩

end Filing

theorem filing [BUP.Law] [ScopeAPI] {C : TriCat.{0}} {P : Price C} {R : Screen s C E}
    (proj : R.Projects P) : Nonempty (File P R) := by
  obtain ⟨D,_,rfl⟩ := proj.enhanced
  obtain ⟨S,h⟩ := ScopeAPI.scope haze (C := fun _ => D)
    (fun _ => P) (fun _ => R) (fun _ => proj)
  exact ⟨Filing.file S proj h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Draft

end

/-! Positive lifting. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

public theorem liftAPI [Serre.Available.{0}] [BUP.Law] [ScopeAPI] : LiftAPI where
  oneGrid d h := Draft.oneGrid (Draft.filing h).some d h.good
  emerges c d disp h _ _ _ _ tpl :=
    Draft.Template.emerges (Draft.filing h).some h.good disp c d tpl

public theorem welcomeAPI [Serre.Available.{0}] [BUP.Law] [ScopeAPI] : WelcomeAPI where
  welcomes h d := Draft.welcomes (Draft.filing h).some h.good h.ok.finite d

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
