module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Average
public import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Basic

/-!
# Skeletal filtration in probes

On simplicial presheaves, isomorphism on probes up to averaging
propagates from termwise to total.
Also API for later use with the bar construction.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Injective Surjective Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

variable {D : Type*} [Category* D]
variable {P Q R : D ⥤ Cx.{0}}

open Cx (single cut)

@[implicit_reducible]
def cutF (P : D ⥤ Cx.{0}) (n : ℤ) : D ⥤ Cx where
  obj a := ((P.obj a).cut n).cx
  map f := (P.map f).restrict (cut.mapsTo _ _)
  map_id _ := by simp only [P.map_id]; rfl
  map_comp _ _ := by simp only [P.map_comp]; rfl

@[implicit_reducible]
def grade (P : D ⥤ Cx.{0}) (n : ℤ) : D ⥤ Cx where
  obj a := single n ((P.obj a).E n)
  map f := single.map n ((P.map f).f n)
  map_id _ := by rw [P.map_id]; rfl
  map_comp _ _ := by rw [P.map_comp]; rfl

namespace grade

instance [Cx.ScalarF ℚ P] (n : ℤ) : Cx.ScalarF ℚ (grade P n) where
  scalar a := inferInstanceAs ((single _ ((P.obj a).E n)).Scalar ℚ)
  linear f := Cx.Hom.linear_rat (single.map _ ((P.map f).f n))

def map (f : P ⟶ Q) (n : ℤ) : grade P n ⟶ grade Q n where
  app a := single.map n ((f.app a).f n)
  naturality _ _ i :=
    congrArg (fun t => single.map n (Cx.Hom.f t n)) (f.naturality i)

@[simp] lemma map_id (P : D ⥤ Cx.{0}) (n) : map (𝟙 P) n = 𝟙 _ := rfl

lemma map_comp (f : P ⟶ Q) (g : Q ⟶ R) (n) :
    map (f ≫ g) n = map f n ≫ map g n := rfl

end grade

namespace cutF

variable {m n : ℤ}

instance [Cx.ScalarF ℚ P] (n : ℤ) : Cx.ScalarF ℚ (cutF P n) where
  scalar a := inferInstanceAs (((P.obj a).cut n).cx.Scalar ℚ)
  linear f := Cx.Hom.linear_rat ((P.map f).restrict (cut.mapsTo _ _))

def incl (P : D ⥤ Cx.{0}) (n : ℤ) : cutF P n ⟶ P where
  app a := ((P.obj a).cut n).ι
  naturality _ _ _ := rfl

def proj (P : D ⥤ Cx.{0}) (n : ℤ) : cutF P n ⟶ grade P n where
  app a := cut.proj (P.obj a) n
  naturality _ _ i := (cut.naturality (P.map i) n).symm

def step (P : D ⥤ Cx.{0}) (h : m ≤ n) : cutF P n ⟶ cutF P m where
  app _ := Cx.Subcomplex.inclusion (cut.antitone h)
  naturality _ _ _ := rfl

lemma rows (P : D ⥤ Cx.{0}) (h : m+1=n) : ExactRows (step P (by omega : m ≤ n)) (proj P m) :=
  fun _ => cut.shortExact _ h

def map (f : P ⟶ Q) (n) : cutF P n ⟶ cutF Q n where
  app a := (f.app a).restrict (cut.mapsTo _ _)
  naturality _ _ i := congrArg (fun t => Cx.Hom.restrict t (cut.mapsTo _ n)) (f.naturality i)

@[simp] lemma map_id (P : D ⥤ Cx.{0}) (n) : map (𝟙 P) n = 𝟙 _ := rfl

lemma map_comp (f : P ⟶ Q) (g : Q ⟶ R) (n) :
    map (f ≫ g) n = map f n ≫ map g n := rfl

lemma map_incl (f : P ⟶ Q) (n) : map f n ≫ incl Q n = incl P n ≫ f := rfl

lemma map_proj (f : P ⟶ Q) (n) : map f n ≫ proj Q n = proj P n ≫ grade.map f n :=
  NatTrans.ext (funext fun a => (cut.naturality (f.app a) n).symm)

lemma map_step (f : P ⟶ Q) (h : m ≤ n) : map f n ≫ step Q h = step P h ≫ map f m := rfl

def lift (f : P ⟶ Q) (h : ∀ a, (P.obj a).IsGE n) : P ⟶ cutF Q n where
  app a := ((Q.obj a).cut n).lift (f.app a) (fun i x hi => by
    rw [(h a i (not_le.mp hi)).elim x 0, map_zero])
  naturality _ b i := Cx.Hom.ext fun j x => ((Q.obj b).cut n).val_injective
    (congrArg (fun t => (Cx.Hom.f t j) x) (f.naturality i) :)

@[simp] lemma lift_incl (f : P ⟶ Q) (h : ∀ a, (P.obj a).IsGE n) :
    lift f h ≫ incl Q n = f := rfl

lemma ext {f g : P ⟶ cutF Q n} (h : f ≫ incl Q n = g ≫ incl Q n) : f = g :=
  NatTrans.ext (funext fun a => Cx.Hom.ext fun j x => ((Q.obj a).cut n).val_injective
    (congrArg (fun t => ((NatTrans.app t a).f j) x) h :))


end cutF

lemma Probe.direct (F : Probe D) {P : ℕ → D ⥤ Cx.{0}}
    (s : ∀ ⦃i j⦄, i ≤ j → (P i ⟶ P j)) (ι : ∀ i, P i ⟶ Q)
    (h : ∀ a, Cx.IsEColim (fun _ _ g => (s g).app a) (fun i => (ι i).app a)) (i) :
    IsDirectLimit.Add (fun _ _ g => F.map (s g) i) (fun n => F.map (ι n) i) := by
  let t (n) := s (Nat.le_succ n)
  have e : @steps _ _ P t = @s := by
    funext m n g
    induction g with
    | refl =>
      rw [steps_refl]
      exact NatTrans.ext (funext fun a => ((h a).step_refl m).symm)
    | step g ih =>
      rw [steps_succ _ g, ih]
      exact NatTrans.ext (funext fun a => ((h a).step_trans g (Nat.le_succ _)).symm)
  rw [← e]
  apply F.colim
  · intro n
    exact NatTrans.ext (funext fun a => (h a).comm (Nat.le_succ n))
  · intro a
    rw [e]
    exact (h a).isHColim

namespace cutF

lemma direct (F : Probe D) (P : D ⥤ Cx.{0}) (i) :
    IsDirectLimit.Add
      (fun _ _ h => F.map (step P (neg_le_neg (Int.ofNat_le.mpr h))) i)
      (fun n : ℕ => F.map (incl P (-(n:ℤ))) i) := by
  apply F.direct
  intro a j
  exact {
    step_refl := fun _ _ => rfl
    step_trans := fun _ _ _ => rfl
    comm := fun _ _ => rfl
    surj := fun x => ⟨(-j).toNat, (cut.val_bijective (X := P.obj a)
      (by omega : -((-j).toNat : ℤ) ≤ j)).surjective x⟩
    eq := fun {i _ _} h => ⟨i, le_rfl, ((P.obj a).cut _).val_injective h⟩ }

lemma null (F : Probe D) {m n : ℤ} (h : ∀ a, (P.obj a).IsLE m) (hn : m < n) :
    F.Null (cutF P n) :=
  F.null_of_acyclic (fun a i => by
    have : Subsingleton (((cutF P n).obj a).E i) :=
      if hi : i < n then cut.isGE i hi
      else by
        have := h a i (by omega)
        exact ((P.obj a).cut n).val_injective.subsingleton
    infer_instance)

variable {G : Type*} [Fintype G]

lemma detect (F : Probe D) (f : P ⟶ Q) (u : G → (P ⟶ P))
    (h : ∀ (n : ℕ), F.Detect (map f (-(n:ℤ))) (fun g => map (u g) (-(n:ℤ)))) :
    F.Detect f u := by
  intro i
  have nat {n} (x) :
      F.map f i (F.map (incl P n) i x) = F.map (incl Q n) i (F.map (map f n) i x) := by
    rw [← F.map_comp_apply, ← map_incl, F.map_comp_apply]
  constructor
  · intro y
    obtain ⟨n, y, rfl⟩ := (direct F Q i).surj y
    obtain ⟨x, rfl⟩ := (h n i).surj y
    exact ⟨_, nat x⟩
  · intro x hx
    obtain ⟨n, x, rfl⟩ := (direct F P i).surj x
    rw [nat] at hx
    obtain ⟨m, e, he⟩ := (direct F Q i).eq_zero hx
    rw [← F.map_comp_apply, map_step, F.map_comp_apply] at he
    rw [← (direct F P i).comm e]
    rw [← avg_map (fun g => F.map (map (u g) (-(m:ℤ))) i), (h m i).kill he, map_zero]
    intro g _
    rw [← F.map_comp_apply, map_incl, F.map_comp_apply]

lemma detect_of_grade [Group G] (F : Probe D) (f : P ⟶ Q) (u : G → (P ⟶ P))
    (hP : ∀ a, (P.obj a).IsLE 0) (hQ : ∀ a, (Q.obj a).IsLE 0)
    (hu : ∀ g, u g ≫ f = f) (hm : ∀ g g', u (g*g') = u g' ≫ u g)
    (h : ∀ (n : ℕ), F.Detect (grade.map f (-(n:ℤ))) (fun g => grade.map (u g) (-(n:ℤ)))) :
    F.Detect f u := by
  let p (m : ℤ) := F.Detect (map f m) (fun g => map (u g) m)
  have step' (n : ℕ) {m : ℤ} (e : -(n:ℤ)+1=m) (ih : p m) : p (-n) :=
    F.detect_les (rows P e) (rows Q e) ih (h n)
      (map_step ..).symm (map_proj ..).symm
      (fun _ => (map_step ..).symm) (fun _ => (map_proj ..).symm)
      (fun _ _ => by rw [hm, map_comp])
      (fun _ => by rw [← map_comp, hu]) (fun _ => by rw [← grade.map_comp, hu])
  apply detect
  intro n
  induction n with
  | zero =>
    apply step' 0 (m := 1) (by decide)
    apply F.detect_of_weq
    exact fun i => Cx.bijective_of_subsingletons _ (null F hP (by decide) i)
      (null F hQ (by decide) i)
  | succ n ih => exact step' _ (by omega) ih

end cutF

/-! ## Simplicial spaces -/

abbrev SSpace (D : Type*) [Category* D] := D ⥤ SSet.{0}

namespace SSpace

open Simplicial Opposite

variable {X Y Z : SSpace D}

@[implicit_reducible]
def level (X : SSpace D) (n : ℕ) : Space D :=
  X ⋙ (evaluation _ _).obj (op ⦋n⦌)

def levelMap (f : X ⟶ Y) (n : ℕ) : level X n ⟶ level Y n :=
  Functor.whiskerRight f ((evaluation _ _).obj _)

@[implicit_reducible]
def total (X : SSpace D) : D ⥤ Cx :=
  X ⋙ SC.chainFunctor ℚ

def totalMap (f : X ⟶ Y) : total X ⟶ total Y :=
  Functor.whiskerRight f _

@[simp] lemma totalMap_id (X : SSpace D) : totalMap (𝟙 X) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => SC.chainMap_id ℚ)

lemma totalMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : totalMap (f ≫ g) = totalMap f ≫ totalMap g :=
  NatTrans.ext (funext fun _ => SC.chainMap_comp ℚ _ _)

instance : Cx.ScalarF ℚ (total X) := Cx.ScalarF.comp ℚ X (SC.chainFunctor ℚ)

lemma total_le (X : SSpace D) (a) : ((total X).obj a).IsLE 0 :=
  SC.chain_isLE _ _

def fromLevel (X : SSpace D) (n : ℕ) :
    qfree (level X n) (-(n:ℤ)) ⟶ grade (total X) (-(n:ℤ)) where
  app a := single.map _ (SC.place (SC.free ℚ (X.obj a)) rfl).toAddMonoidHom
  naturality _ _ i :=
    Cx.Hom.ext fun _ x => single.ext
      ((SC.simpMap_place (SC.freeMap ℚ (X.map i)) (n := n) rfl (single.val x)).symm :)

lemma fromLevel_nat (f : X ⟶ Y) (n : ℕ) :
    qfree.map (levelMap f n) (-(n:ℤ)) ≫ fromLevel Y n =
      fromLevel X n ≫ grade.map (totalMap f) (-(n:ℤ)) :=
  NatTrans.ext (funext fun a => Cx.Hom.ext fun _ x => single.ext
    ((SC.simpMap_place (SC.freeMap ℚ (f.app a)) (n := n) rfl (single.val x)).symm :))

lemma fromLevel_gen (X : SSpace D) (n : ℕ) (a x) :
    single.val (((fromLevel X n).app a).f _ (qfree.gen (level X n) _ x)) =
      SC.single (X.obj a) rfl x 1 := rfl

lemma fromLevel_weq (F : Probe D) (X : SSpace D) (n : ℕ) : F.Weq (fromLevel X n) :=
  F.qiso _ fun a => Cx.Hom.qiso_of_bijective _ fun j =>
    Function.bijective_iff_has_inverse.mpr
      (let e := SC.place (SC.free ℚ (X.obj a)) (n := n) rfl
       ⟨(single.map (-(n:ℤ)) e.symm.toAddMonoidHom).f j,
         fun x => single.ext (e.symm_apply_apply (single.val x)),
         fun x => single.ext (e.apply_symm_apply (single.val x))⟩)

lemma detect {G : Type*} [Fintype G] [Group G] (F : Probe D) (f : X ⟶ Y)
    (u : G → (X ⟶ X)) (hu : ∀ g, u g ≫ f = f) (hm : ∀ g g', u (g*g') = u g' ≫ u g)
    (h : ∀ n, F.Tests (levelMap f n) (fun g => levelMap (u g) n)) :
    F.Detect (totalMap f) (fun g => totalMap (u g)) :=
  cutF.detect_of_grade F _ _ (total_le _) (total_le _)
    (fun _ => by rw [← totalMap_comp, hu])
    (fun _ _ => by rw [hm, totalMap_comp])
    (fun n => (F.detect_congr _ _ (fromLevel_weq F _ _) (fromLevel_weq F _ _)
      (fromLevel_nat f n) (fun _ => fromLevel_nat _ _)).mp (h n _))

end SSpace
end OAI.NumberTheory.Transcendence.MixedTate.DAK
