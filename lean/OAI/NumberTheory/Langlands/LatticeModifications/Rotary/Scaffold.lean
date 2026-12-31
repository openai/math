module

public import OAI.NumberTheory.Langlands.LatticeModifications.LoftLaw
public import OAI.NumberTheory.Langlands.AG.Stroke
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels

/-! Stabilizing at any high enough stage. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

section
variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]

variable (p k n E)

def spin (l : ℕ) :
    Stroke (latSpace p k n E ×ₛ latSpace p k n E) (isoJet p k n E l) :=
  ⟨_,(JetOrientationLaws.strong _).rep, isoJet.orient ..⟩

lemma spin_strong (l) : (spin p k n E l).Strong := ⟨_, JetOrientationLaws.strong l⟩

variable {t l m : ℕ}
def unwind (h : (l : ℕ∞) ≤ m) : Stroke (isoJet p k n E l) (isoJet p k n E m) :=
  ⟨_,(JetOrientationLaws.lower h).rep, isoJet.orientLower ..⟩

lemma spin_unwind (h : (l : ℕ∞) ≤ m) :
    spin p k n E l ⨟ unwind p k n E h = spin p k n E m := by
  rw [Stroke.concat _ _ (isoJet.lower_ends h)]
  exact Stroke.ext rfl (JetOrientationLaws.composite h)


lemma unwind_unwind (e : (t : ℕ∞) ≤ l) (h : (l : ℕ∞) ≤ m) :
    unwind p k n E e ⨟ unwind p k n E h = unwind p k n E (e.trans h) := by
  apply (spin_strong p k n E t).cancel
  · exact isoJet.lower_lower ..
  · rw [← Stroke.assoc,spin_unwind,spin_unwind,spin_unwind]

end
variable {t l : ℕ}

variable {σ : E ≃ E} {w : List (Step n E)} {X : Space k}

structure Scaffold (t l : ℕ) (f : X ⟶ marked p k σ w) (u : ℕ) where
  a : ℕ
  r : MarkRange w a t l
  bound : marked.MapsBounded f a
  high : l+l ≤ u

namespace Scaffold

open Langlands

variable {u : ℕ} {f : X ⟶ marked p k σ w}
    (S : Scaffold t l f u)

include S in
lemma level : (t : ℕ∞) ≤ u := (level_le S.r).trans (Nat.cast_le.mpr S.high)

lemma stage : (l : ℕ∞) + S.a + S.a ≤ u :=
  (stage_le S.r).trans (Nat.cast_le.mpr S.high)


abbrev Slope := loft l f S.level

def root : Scaffold t l f (l+l) := ⟨S.a,S.r,S.bound,le_rfl⟩

include S in
lemma le : ((l+l : ℕ) : ℕ∞) ≤ u := Nat.cast_le.mpr S.high

def cap : S.Slope ⟶ S.root.Slope :=
  pb.lift (pb.fst .. ≫ isoJet.lower S.le) (pb.snd ..)
    (by rw [Category.assoc,isoJet.lower_lower,pb.condition])

variable [Finite E]

abbrev front := pane S.r S.bound S.stage S.level
abbrev ledge := sill S.r S.bound
abbrev shaft := beam S.r S.bound S.stage S.level


variable {A : CommAlgCat.{0} k}


lemma front_zarSurj : ZarSurj S.front := by
  intro A x
  refine (isoJet.lower_zarSurj S.level (S.ledge.app x)).mono ?_
  rintro B φ ⟨c,h⟩
  obtain ⟨z,-,g⟩ := (loft_pb S.r S.bound S.stage S.level).exists_app c _
    (h.trans (S.ledge.naturality φ x).symm)
  exact ⟨z,g⟩

lemma steady (y : S.Slope A) :
    oak.Balance σ ((clasp ..).app y.val.2) y.val.1 (S.shaft.app y) :=
  balance ..

open isoJet in
lemma balance_lower {l u l' u' : ℕ∞} (h : l' ≤ l) (e : u' ≤ u)
    {c z : isoJet p k n E l A} {i : isoJet p k n E u A}
    {c' z' : isoJet p k n E l' A} {i' : isoJet p k n E u' A}
    (b : oak.Balance σ c i z) (b' : oak.Balance σ c' i' z')
    (j : (isoJet.lower h).app c = c') (r : (isoJet.lower e).app i = i') :
    (isoJet.lower h).app z = z' := by
  subst c' i'
  refine ZariskiSep.eq_of_locEq (((locally_gauge c).and (locally_gauge i)).mono ?_)
  rintro B φ ⟨⟨_,_,x⟩,⟨_,_,y⟩⟩
  rw [← Hom.naturality, (b.map φ).eq, (b'.map φ).eq]
  simp only [← Hom.naturality,← x,← y, lower_ofGauge, F_ofGauge, reverse_ofGauge, castAfter_ofGauge]

lemma cap_front : S.cap ≫ S.root.front = S.front := by
  refine isoBundle.hom_ext ?_ ?_
  · exact Space.hom_ext fun _ _ => rfl
  · refine Space.hom_ext fun _ y => ?_
    simpa only [isoJet.lower_refl,id_app] using!
      (balance_lower le_rfl S.le (S.steady y) (S.root.steady (S.cap.app y))
        (by rw [isoJet.lower_refl]; rfl) rfl).symm

variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]

def W (_S : Scaffold t l f u) : Stroke (X ×ₛ latSpace p k n E) (hut l f) :=
  (spin ..).base (isoBundle.isPullback ..)

def J : Stroke (over t l f) (loft l f S.level) :=
  (unwind ..).base (pb.isPullback ..)

def R : Stroke (hut l f) (loft l f S.level) :=
  (unwind ..).base (loft_pb S.r S.bound S.stage S.level)


omit [Finite E] in
lemma copy_J : (unwind p k n E S.level).Copy (tagKey ..) (pb.fst ..) S.J :=
  Stroke.copy ..

lemma copy_R : (unwind p k n E S.level).Copy S.ledge (pb.fst ..) S.R :=
  Stroke.copy ..

omit [Finite E] in
lemma copy_W :
    (spin ..).Copy (prod.lift prod.snd (prod.fst ≫ finish f)) (isoBundle.jet ..) S.W :=
  Stroke.copy ..


section Move
variable {m : ℕ} {Y : Space k} {v : List (Step n E)} {g : Y ⟶ marked p k σ v}
    (T : Scaffold t m g u)
    (i : over t l f ⟶ over t m g)
    (h : i ≫ tagKey .. = tagKey ..)

def across (h : i ≫ tagKey .. = tagKey ..) : S.Slope ⟶ T.Slope :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ i)
    (by rw [Category.assoc,h,pb.condition])

omit [Finite E] in
lemma copied_J : T.J.Copy i (S.across T i h) S.J :=
  T.copy_J.factor S.copy_J rfl h rfl

lemma copied_R (q : hut l f ⟶ hut m g)
    (e : S.across T i h ≫ T.front = S.front ≫ q) :
    T.R.Copy q (S.across T i h) S.R := by
  refine T.copy_R.factor S.copy_R e ?_ rfl
  apply S.front_zarSurj.hom_ext
  rw [← Category.assoc, ← e, Category.assoc]
  change S.across .. ≫ T.R.f ≫ _ = S.R.f ≫ _
  rw [← T.copy_R.pb.w,← S.copy_R.pb.w]
  rfl
end Move

omit [Finite E] in
lemma J_univ [JetHomotopy p k n E] : S.J.Universal :=
  (joist_homotopy S.level (Nat.cast_pos.mp S.r.pos)).bijective

variable [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]

def D : Stroke (X ×ₛ latSpace p k n E) (over t l f) :=
  ⟨portal ..,(MarkerOrientationLaws.calibrated S.r S.bound).rep,orient ..⟩

variable [JetHomotopy p k n E]

lemma stable [LoftLaw p k n E] :
    S.D ⨟ S.J = S.W ⨟ S.R := by
  have root : S.D ⨟ S.root.J = S.W ⨟ S.root.R := by
    rw [Stroke.concat S.W _ (pane_base ..)]
    refine Stroke.ext rfl ?_
    change (orient ..).thenAs (joist ..) rfl = roof ..
    rw [LoftLaw.formula S.r S.bound,floor_rule _ _ _ _ S.D.rep]
    rfl
  have q : IsPullback (pb.fst ..) S.cap (isoJet.lower S.le) (pb.fst ..) :=
    .of_bot (by rw [isoJet.lower_lower]; exact pb.isPullback ..) rfl (pb.isPullback ..)
  have j := S.root.copy_J.comp ((unwind p k n E S.le).copy q)
  have r := S.root.copy_R.comp ((unwind p k n E S.le).copy q)
  rw [unwind_unwind] at j r
  rw [← j.unique S.copy_J rfl,← Stroke.assoc,root,Stroke.assoc,r.unique S.copy_R S.cap_front]


end Scaffold
end OAI.NumberTheory.Langlands.LatticeModifications.Rotary
