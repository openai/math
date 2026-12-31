module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor

/-!
# Full matrices at infinite precision
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt Profile

variable {R : Roster} (S : Shape R) {A B : R.Alg}

namespace Shape

/-- Infinite atlas point as full Witt-vector matrices. -/
def full (x : S.atlas ⊤ A) : S.Matrices (WittVector R.p A) :=
  Matrices.map (R.unjet A) x

lemma full_map (f : A ⟶ B) (x : S.atlas ⊤ A) :
    S.full ((S.atlas ⊤).map f x) =
      Matrices.map (WittVector.map f.hom.toRingHom) (S.full x) :=
  (congrArg (fun f => Matrices.map f x) (RingHom.ext
    (show ∀ z, ((WittVector.map _).comp _ ) z = ((R.unjet B).comp _) z from R.map_unjet f))).symm

lemma full_trip (x : S.atlas ⊤ A) (i) :
    (S.rationalTags A i).trip (S.full x i) = S.trip x i :=
  congrArg (VertexData.trip _) (funext fun _ => Tags.rational_z ..)

lemma mark_iff (x : S.atlas ⊤ A) (i) (g) :
    S.Mark x i g ↔
      g = (S.rationalTags A i).F g * (S.rationalTags A i).trip (S.full x i) := by
  rw [full_trip]; rfl

abbrev Cast (tag : (i : R.I) → (S.profile i).Panel → WittVector R.p A) :=
  (i : R.I) → (S.profile i).Actors (tag i)

structure Clutch (q : S.inputs A)
    (tag : (i : R.I) → (S.profile i).Panel → WittVector R.p A) : Prop where
  unjet (i j) : R.unjet A (S.tags ⊤ q ⟨i,j⟩) = tag i j

lemma rationalClutch : S.Clutch 0 (fun i => (S.rationalTags A i).tag) where
  unjet _ _ := by
    change R.unjet _ (R.tag _ 0) = R.p
    simp [Ground.tag]

namespace Clutch

variable {S} {q : S.inputs A} {tag}
  (c : S.Clutch q tag)

def changeActor (c : S.Clutch q tag) {a : S.Actor ⊤ A} (h : a.Fits q) :
    S.Cast tag :=
  fun i => Actors.map (R.unjet A) (c.unjet i) (Changes.Fit.actor h i)

lemma full_act {a : S.Actor ⊤ A} (h : a.Fits q) (x : S.atlas ⊤ A) (i) :
    S.full (h.act x) i =
      (c.changeActor h i).act (Gauge.shiftMap R.σ (WittVector.map (pfrob _ R.p))) (S.full x i) := by
  refine Actors.map_act _ (R.unjet A) (c.unjet i) _ ?_ (Changes.Fit.actor h i) (x i)
  intro g
  exact congrArg (fun f => Gauge.shiftMap R.σ f g)
    (show (R.unjet A).comp (R.twist ⊤ A) = (WittVector.map (pfrob _ R.p)).comp (R.unjet A) from
      RingHom.ext R.unjet_twist)

end Clutch

end Shape

namespace Badge

variable {S}

def score (b : Badge S A) : S.Score A :=
  fun i => ⟨S.full b.data i, b.g i, (S.mark_iff ..).mp (b.mark i)⟩

variable (b : Badge S A)

lemma score_data : b.score.data = S.full b.data := rfl
lemma score_close : b.score.close = b.g := rfl

lemma score_map (f : A ⟶ B) : (b.map f).score = b.score.map f.hom.toRingHom :=
  Shape.Score.ext (S.full_map f _) rfl

lemma score_act (a h i) :
    (b.act a h).score i = (b.score i).act (S.rationalClutch.changeActor h i) :=
  Tags.Framed.ext (S.rationalClutch.full_act ..) rfl

lemma strings_act (a h) : (b.act a h).score.strings = b.score.strings := by
  funext i
  rw [Shape.Score.strings, score_act]
  exact Tags.Framed.string_act ..

end Badge

variable [PerfectRing A R.p]

lemma unjet_bijective :
    Function.Bijective (R.unjet A) :=
  have h : Function.Bijective (core.proj R.p A).hom.toRingHom :=
    ((forget (CommAlgCat R.k)).mapIso (asIso (core.proj R.p A))).toEquiv.bijective
  have h' : Function.Bijective (WittVector.map (p := R.p) (core.proj R.p A).hom.toRingHom) :=
    ⟨WittVector.map_injective _ h.1, WittVector.map_surjective _ h.2⟩
  h'.comp (f := JetRing.topEquiv.symm) JetRing.topEquiv.symm.bijective

namespace Shape

def jetInv (A : R.Alg) [PerfectRing A R.p] : WittVector R.p A →+* R.Jet ⊤ A :=
  (RingEquiv.ofBijective (R.unjet A) unjet_bijective).symm

lemma unjet_jetInv : (R.unjet A).comp (jetInv A) = .id _ :=
  RingHom.ext (RingEquiv.ofBijective _ unjet_bijective).apply_symm_apply

lemma jetInv_unjet : (jetInv A).comp (R.unjet A) = .id _ :=
  RingHom.ext (RingEquiv.ofBijective _ unjet_bijective).symm_apply_apply

def fullAtlasEquiv (A : R.Alg) [PerfectRing A R.p] :
    S.atlas ⊤ A ≃ S.Matrices (WittVector R.p A) where
  toFun := S.full
  invFun := Matrices.map (jetInv A)
  left_inv x := congrArg (fun f => Matrices.map f x) jetInv_unjet
  right_inv x := congrArg (fun f => Matrices.map f x) unjet_jetInv

lemma full_bijective : Function.Bijective (S.full (A := A)) :=
  (S.fullAtlasEquiv A).bijective

variable {S}

omit [PerfectRing A R.p] in
lemma cast_ext {tag : (i : R.I) → (S.profile i).Panel → WittVector R.p A}
    (a b : S.Cast tag)
    (h : ∀ i j, ((a i).edge j).val = ((b i).edge j).val)
    (k : ∀ i, (a i).close = (b i).close) :
    a = b := funext fun i => Actors.ext (fun j => Subtype.ext (h i j)) (k i)

lemma Clutch.changeActor_surj {q : S.inputs A} {tag}
    (c : S.Clutch q tag) (b : S.Cast tag) :
    ∃ a h, c.changeActor (a := a) h = b := by
  let y : S.Changes (WittVector R.p A) := fun i =>
    (fun j => ((b i).edge j).val, (b i).close)
  have hy : y.Fit (fun j => tag j.1 j.2) := fun i j => ((b i).edge j).property
  refine ⟨Changes.map (jetInv A) y, hy.map _ ?_, ?_⟩
  · intro ⟨i,j⟩
    rw [← c.unjet]
    exact DFunLike.congr_fun jetInv_unjet _
  · have e := congrArg (fun f => Changes.map f y) unjet_jetInv
    exact cast_ext _ _ (fun i j => congrFun (congrArg Prod.fst (congrFun e i)) j)
      (fun i => by have := congrArg Prod.snd (congrFun e i); exact this)

end Shape

variable {S}

lemma Badge.score_injective :
    Function.Injective (score : Badge S A → _) :=
  fun _ _ h => Badge.ext (S.full_bijective.1 (congrArg Shape.Score.data h))
    (congrArg Shape.Score.close h)

namespace Shape.Score

variable (x : S.Score A)

def badge : Badge S A where
  data := (S.fullAtlasEquiv A).symm x.data
  g := x.close
  mark i := by
    rw [S.mark_iff, show S.full ((S.fullAtlasEquiv A).symm x.data) = _ from
      (S.fullAtlasEquiv A).apply_symm_apply x.data]
    exact (x i).lang

@[simp] lemma badge_score : x.badge.score = x :=
  Score.ext ((S.fullAtlasEquiv A).apply_symm_apply _) rfl

end Shape.Score

namespace Badge

@[simp] lemma score_badge (b : Badge S A) : b.score.badge = b :=
  score_injective b.score.badge_score

def scoreEquiv (S : Shape R) (A : R.Alg) [PerfectRing A R.p] :
    Badge S A ≃ S.Score A where
  toFun := score
  invFun := Shape.Score.badge
  left_inv := score_badge
  right_inv := Shape.Score.badge_score

lemma exists_act {b b' : Badge S A} (h : b.score.strings = b'.score.strings) :
    ∃ a ha, b.act a ha = b' := by
  choose u hu using fun i => Tags.Framed.exists_act Laurent.of_injective (congrFun h i)
  obtain ⟨a,ha,rfl⟩ := S.rationalClutch.changeActor_surj u
  exact ⟨a,ha,score_injective (funext fun i => (score_act ..).trans (hu i))⟩

end Badge

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
