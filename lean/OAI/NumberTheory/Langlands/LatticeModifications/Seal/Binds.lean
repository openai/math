module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.DG.SeqTri

/-!
# Restricting weaker pairs through a seal

Orthogonality in negative degrees across a cut suffices:
* to carry negative vanishing up from the generators;
* to detect transformations on the generators (if the end-pair is orthogonal).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

open Filter Topology

variable {B : SealBase} (s : Seal B) (m : Mode) {D : DGCat.{0}}

lemma stable_echo [Stable D] :
    (s.S ⇉ D).triCat.Stable (s.Echo m) := by
  have up : (s.S ⇉ D).triCat.Stable (fun F : Enh s.S D =>
      ∀ (_ : m.up) (i : B.I) (x : Diag seq s.S),
        (s.price i).DirectSummit x.ob x.step →
        Tendsto (fun n => (s.price i).mass (x.ob n)) atTop (𝓝 0) →
        seq.IsNull (F.comp x)) := by
    refine TriCat.stable_forall fun _ => TriCat.stable_forall fun _ =>
      TriCat.stable_forall fun x => TriCat.stable_forall fun _ => TriCat.stable_forall fun _ => ?_
    exact ((seq.stable_isNull (D := D)).comap
      (D := (s.S ⇉ D).triCat) (F := (x.pre D).h) (x.pre D).exact)
  have dn : (s.S ⇉ D).triCat.Stable (fun F : Enh s.S D =>
      ∀ (_ : m.down) (i : B.I) (x : Diag twr s.S),
        (s.price i).InverseSummit x.ob x.back →
        Tendsto (fun n => (s.price i).mass (x.ob n)) atTop (𝓝 0) →
        twr.IsNull (F.comp x)) := by
    refine TriCat.stable_forall fun _ => TriCat.stable_forall fun _ =>
      TriCat.stable_forall fun x => TriCat.stable_forall fun _ => TriCat.stable_forall fun _ => ?_
    exact ((twr.stable_isNull (D := D)).comap
      (D := (s.S ⇉ D).triCat) (F := (x.pre D).h) (x.pre D).exact)
  exact (up.and dn).congr fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.up, h.down⟩⟩

def Under (F G : Enh s.S D) : Prop :=
  ∀ (i : B.I) ⦃c X Y⦄, (s.price i).High c X → (s.price i).Low c Y →
    D.NoNeg (F.ob X) (G.ob Y)

variable {s m} [Stable D] {F G : Enh s.S D}

lemma Echo.suspend (h : s.Echo m F) (n : ℤ) :
    s.Echo m ((s.S ⇉ D).triCat.shift F n) :=
  TriCat.shift_ind (p := fun n => s.Echo m ((s.S ⇉ D).triCat.shift F n))
    (by rw [TriCat.shift_zero]; exact h)
    (fun n => ((s.stable_echo m).susp ((s.S ⇉ D).triCat.susp_shift F n)).symm) n

private lemma shift_kill {C : DGCat.{0}} [Stable C]
    (u : Strict C D) (X : D.Obj) (Y : C.Obj) (h : D.NoNeg X (u.obj Y))
    (n : ℤ) (hn : n < 0) (f : X ⟶ u.obj (C.triCat.shift Y n)) : f = 0 := by
  obtain ⟨e⟩ := TriCat.Exact.shift (C := C.triCat) (D := D.triCat)
    (F := u.h) u.exact Y n
  exact (cancel_mono e.hom).mp (((D.noNeg_shift.mp h) n hn).allEq _ _)

lemma Under.orth (h : s.Under F G) (n : ℤ) (hn : n < 0) :
    s.Orth F ((s.S ⇉ D).triCat.shift G n) := by
  intro i c X Y hx hy
  exact shift_kill (vert (K := s.S.bar) D Y) (F.ob X) G (h i hx hy) n hn

lemma Spec.neg_under (suc : s.Spec m) (a : s.Echo m F) (b : s.Echo m G)
    (h : s.Under F G) (k : (B.K ⤇ D).NoNeg (F.comp s.gen) (G.comp s.gen)) :
    (s.S ⇉ D).NoNeg F G := by
  rw [DGCat.noNeg_shift]
  intro n hn
  have kill := shift_kill (s.gen.pre D) (F.comp s.gen) G k n hn
  exact ⟨fun _ _ => (suc.bijective a (b.suspend n) (h.orth n hn)).1
    ((kill _).trans (kill _).symm)⟩

private lemma cone_kill {X Y Z W : D.Obj} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : D.triCat.tri f g) (h : D.NoNeg X W) (k : ∀ y : Y ⟶ W, y = 0)
    (z : Z ⟶ W) : z = 0 := by
  have sx := D.triCat.shift_one X
  obtain ⟨_, t'⟩ := t.rot sx
  refine t'.desc_zero ((sx.hom_zero (D.triCat.shift_neg_one W)).mpr ?_) (k _)
  intro y
  exact ((D.noNeg_shift.mp h) (-1) (by decide)).allEq _ _

lemma Under.cone_orth (h : s.Under F G) (k : s.Orth G G)
    {J : Enh s.S D} {f : F ⟶ G} {g : G ⟶ J}
    (t : (s.S ⇉ D).triCat.tri f g) : s.Orth J G := by
  intro i c X Y hx hy
  exact cone_kill ((vert (K := s.S.bar) D X).exact t) (h i hx hy) (k i hx hy)

private lemma detect {C Q : TriCat.{0}} (R : C ⥤ Q) (r : TriCat.Exact R)
    {X Y : C} (k : Function.Injective (fun i : Y ⟶ Y => R.map i))
    (h : ∀ ⦃Z⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, C.tri f g →
      Function.Surjective (fun i : Z ⟶ Y => R.map i))
    {f : X ⟶ Y} (e : R.map f = 0) : f = 0 := by
  obtain ⟨Z, g, t⟩ := C.cone f
  obtain ⟨u, eq⟩ := (r t).desc (k := 𝟙 _) (by rw [Category.comp_id, e])
  obtain ⟨v, rfl⟩ := h t u
  have i : g ≫ v = 𝟙 Y := k (by dsimp; rw [Functor.map_comp, eq, R.map_id])
  rw [← Category.comp_id f, ← i, ← Category.assoc, t.comp, Limits.zero_comp]

lemma Spec.injective_under (suc : s.Spec m) (a : s.Echo m F) (b : s.Echo m G)
    (h : s.Under F G) (k : s.Orth G G) :
    Function.Injective (fun u : F ⟶ G => (s.restrict D).map u) := by
  intro u v e
  apply sub_eq_zero.mp
  apply detect (C := (s.S ⇉ D).triCat) (Q := (B.K ⤇ D).triCat)
    (s.restrict D) (s.gen.pre D).exact (suc.bijective b b k).1
  · intro J f g t
    exact (suc.bijective ((s.stable_echo m).right t.ext a b) b (h.cone_orth k t)).2
  · rw [Functor.map_sub]
    exact sub_eq_zero.mpr e

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
