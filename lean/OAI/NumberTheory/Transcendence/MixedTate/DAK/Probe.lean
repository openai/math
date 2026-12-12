module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Telescope

/-!
# Probing diagrams of complexes

A convenient strictly foundational interface for the DA–K bridge.
A Probe on C is a cohomological test functor on diagrams of (small)
complexes over C, rational and countable-coproduct preserving.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

universe v u
variable {C : Type u} [Category.{v} C]

abbrev ExactRows {P Q R : C ⥤ Cx.{0}} (f : P ⟶ Q) (g : Q ⟶ R) : Prop :=
  ∀ X, Cx.ShortExact (f.app X) (g.app X)

structure Probe (C : Type u) [Category.{v} C] where
  H (P : C ⥤ Cx.{0}) (i : ℤ) : Type 1
  [add (P i) : AddCommGroup (H P i)]
  [rat (P i) : Module ℚ (H P i)]
  map {P Q : C ⥤ Cx} (f : P ⟶ Q) (i : ℤ) : H P i →+ H Q i
  map_id (P i) : map (𝟙 P) i = .id _
  map_comp {P Q R : C ⥤ Cx} (f : P ⟶ Q) (g : Q ⟶ R) (i) :
    map (f ≫ g) i = (map g i).comp (map f i)
  map_add {P Q : C ⥤ Cx} (f g : P ⟶ Q) (i) :
    map (f + g) i = map f i + map g i
  δ {P Q R : C ⥤ Cx} {f : P ⟶ Q} {g : Q ⟶ R}
    (s : ExactRows f g) ⦃i j : ℤ⦄ (h : i+1=j) : H R i →+ H P j
  les {P Q R : C ⥤ Cx} {f : P ⟶ Q} {g : Q ⟶ R}
    (s : ExactRows f g) : Cx.LES (map f) (map g) (δ s)
  δ_naturality {P Q R P' Q' R' : C ⥤ Cx} {f : P ⟶ Q} {g : Q ⟶ R} {f' : P' ⟶ Q'} {g' : Q' ⟶ R'}
    (s : ExactRows f g) (s' : ExactRows f' g') (a : P ⟶ P') (b : Q ⟶ Q') (c : R ⟶ R')
    (hx : f ≫ b = a ≫ f') (hy : g ≫ c = b ≫ g') ⦃i j : ℤ⦄ (h : i+1=j) :
    (δ s' h).comp (map c i) = (map a j).comp (δ s h)
  qiso {P Q : C ⥤ Cx} (f : P ⟶ Q) (hf : ∀ X, (f.app X).Qiso) (i) : Bijective (map f i)
  compact (P : ℕ → C ⥤ Cx) (i) (z : H (Cx.sumF P) i) :
    ∃ (m : ℕ) (x : ∀ n, H (P n) i), z = ∑ n ∈ Finset.range m, map (Cx.sumF.ι P n) i (x n)

namespace Probe

attribute [instance] add rat

variable (F : Probe C) {P Q R P' Q' R' : C ⥤ Cx.{0}}

def mapAdd (P Q : C ⥤ Cx.{0}) (i : ℤ) :
    (P ⟶ Q) →+ F.H P i →+ F.H Q i :=
  AddMonoidHom.mk' (F.map · i) (F.map_add · · i)

attribute [simp] map_id map_add

@[simp] lemma map_zero_hom (P Q : C ⥤ Cx.{0}) (i : ℤ) :
    F.map (0 : P ⟶ Q) i = 0 :=
  (F.mapAdd P Q i).map_zero

@[simp] lemma map_neg_hom (f : P ⟶ Q) (i) :
    F.map (-f) i = - F.map f i :=
  (F.mapAdd P Q i).map_neg f

@[simp] lemma map_sub_hom (f g : P ⟶ Q) (i) :
    F.map (f - g) i = F.map f i - F.map g i :=
  (F.mapAdd P Q i).map_sub f g

lemma map_sum_hom {ι : Type*} (s : Finset ι) (f : ι → (P ⟶ Q)) (i) :
    F.map (∑ j ∈ s, f j) i = ∑ j ∈ s, F.map (f j) i :=
  _root_.map_sum (F.mapAdd P Q i) f s

@[simp] lemma map_smul_hom [Cx.ScalarF ℚ Q] (r : ℚ) (f : P ⟶ Q) (i) :
    F.map (r • f) i = r • F.map f i :=
  map_rat_smul (F.mapAdd P Q i) r f

lemma map_comp_apply (f : P ⟶ Q) (g : Q ⟶ R) (i) (x) :
    F.map (f ≫ g) i x = F.map g i (F.map f i x) := by rw [map_comp]; rfl

lemma maps {f : P ⟶ Q} {g : Q ⟶ R} {f' : P' ⟶ Q'} {g' : Q' ⟶ R'}
    (s : ExactRows f g) (s' : ExactRows f' g') (a : P ⟶ P') (b : Q ⟶ Q') (c : R ⟶ R')
    (hx : f ≫ b = a ≫ f') (hy : g ≫ c = b ≫ g') :
    (F.les s).Maps (F.les s') (F.map a) (F.map b) (F.map c) where
  comm_f i := by rw [← map_comp, ← map_comp, hx]
  comm_g i := by rw [← map_comp, ← map_comp, hy]
  comm_δ := F.δ_naturality s s' a b c hx hy

def Weq (f : P ⟶ Q) : Prop :=
  ∀ i, Bijective (F.map f i)

def Null (P : C ⥤ Cx.{0}) : Prop :=
  ∀ i, Subsingleton (F.H P i)

lemma weq_id (P : C ⥤ Cx.{0}) : F.Weq (𝟙 P) := by
  intro i; rw [map_id]; exact Function.bijective_id

lemma weq_comp {f : P ⟶ Q} {g : Q ⟶ R} (hf : F.Weq f) (hg : F.Weq g) :
    F.Weq (f ≫ g) := by intro i; rw [map_comp]; exact (hg i).comp (hf i)

lemma weq_after {f : P ⟶ Q} (hf : F.Weq f) (g : Q ⟶ R) :
    F.Weq (f ≫ g) ↔ F.Weq g :=
  forall_congr' fun i => by rw [map_comp]; exact (hf i).of_comp_iff _

lemma weq_before (f : P ⟶ Q) {g : Q ⟶ R} (hg : F.Weq g) :
    F.Weq (f ≫ g) ↔ F.Weq f :=
  forall_congr' fun i => by rw [map_comp]; exact (hg i).of_comp_iff' _

lemma null_congr {f : P ⟶ Q} (hf : F.Weq f) : F.Null P ↔ F.Null Q :=
  forall_congr' fun i => (Equiv.ofBijective _ (hf i)).subsingleton_congr

lemma null_of_acyclic (h : ∀ X (i : ℤ), Subsingleton ((P.obj X).H i)) : F.Null P := by
  intro i
  have hi := F.qiso (0 : P ⟶ P) (fun X j => by
    have := h X j
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun z => ⟨0, Subsingleton.elim ..⟩⟩) i
  rw [map_zero_hom] at hi
  exact ⟨fun _ _ => hi.injective rfl⟩

open Cx (coneF shiftF)

lemma coneRows (f : P ⟶ Q) : ExactRows (coneF.ι f) (coneF.π f) :=
  fun _ => Cx.cone.shortExact _

lemma null_cone_id (P : C ⥤ Cx.{0}) : F.Null (coneF (𝟙 P)) :=
  F.null_of_acyclic fun X => (Cx.cone.les (.id (P.obj X))).bijective_f_iff.mp (by
    intro i; rw [Cx.Hom.id_H]; exact Function.bijective_id)

lemma cone_ι_map {f : P ⟶ Q} {g : P' ⟶ Q'} (a : P ⟶ P') (b : Q ⟶ Q')
    (h : a ≫ g = f ≫ b) :
    coneF.ι f ≫ coneF.map a b h = b ≫ coneF.ι g :=
  NatTrans.ext (funext fun X => Cx.cone.map_ι _ _ (congrArg (·.app X) h))

lemma cone_map_π {f : P ⟶ Q} {g : P' ⟶ Q'} (a : P ⟶ P') (b : Q ⟶ Q')
    (h : a ≫ g = f ≫ b) :
    coneF.map a b h ≫ coneF.π g = coneF.π f ≫ shiftF.map a 1 :=
  NatTrans.ext (funext fun _ => rfl)

def susp (P : C ⥤ Cx.{0}) {i j : ℤ} (h : i+1=j) :
    F.H (shiftF P 1) i ≃+ F.H P j :=
  AddEquiv.ofBijective (F.δ (coneRows (𝟙 P)) h)
    ((F.les _).bijective_δ_iff.mpr (F.null_cone_id _) h)

lemma cone_δ (f : P ⟶ Q) {i j} (h : i+1=j) (x) :
    F.δ (coneRows f) h x = F.map f j (F.susp P h x) := by
  have e := F.δ_naturality (coneRows (𝟙 P)) (coneRows f) f _ (𝟙 _)
    (cone_ι_map (𝟙 _) _ (by simp))
    (by rw [cone_map_π]; rfl) h
  rw [map_id] at e
  exact DFunLike.congr_fun e x

lemma susp_naturality (a : P ⟶ P') {i j} (h : i+1=j) (x) :
    F.susp P' h (F.map (shiftF.map a 1) i x) = F.map a j (F.susp P h x) :=
  DFunLike.congr_fun (F.δ_naturality (coneRows (𝟙 P)) (coneRows (𝟙 P'))
    a _ (shiftF.map a 1) (cone_ι_map a _ (by simp)) (cone_map_π ..).symm h) x

def connect (f : P ⟶ Q) ⦃i j⦄ (h : i+1=j) :
    F.H (coneF f) i →+ F.H P j :=
  (F.susp P h).toAddMonoidHom.comp (F.map (coneF.π f) i)

lemma coneLES (f : P ⟶ Q) :
    Cx.LES (F.map f) (F.map (coneF.ι f)) (F.connect f) where
  mid i x := by
    let h := sub_add_cancel i 1
    rw [(F.les (coneRows f)).left h x]
    unfold Set.range
    simp_rw [cone_δ]
    symm
    exact (F.susp P h).surjective.exists
  left i j h x := by
    obtain ⟨x, rfl⟩ := (F.susp _ h).surjective x
    rw [← cone_δ, (F.les (coneRows f)).right h x]
    exact exists_congr fun _ => (F.susp P h).injective.eq_iff.symm
  right i j h x := by
    rw [← (F.les (coneRows f)).mid _ x]
    exact (F.susp _ h).map_eq_zero_iff

lemma weq_iff_null_cone (f : P ⟶ Q) :
    F.Weq f ↔ F.Null (coneF f) :=
  (F.coneLES f).bijective_f_iff

lemma coneMaps {f : P ⟶ Q} {g : P' ⟶ Q'} (a : P ⟶ P') (b : Q ⟶ Q')
    (h : a ≫ g = f ≫ b) :
    (F.coneLES f).Maps (F.coneLES g) (F.map a) (F.map b) (F.map (coneF.map a b h)) where
  comm_f i := by rw [← map_comp, ← map_comp, h]
  comm_g i := by rw [← map_comp, ← map_comp, cone_ι_map]
  comm_δ i j hj := by
    ext x
    change F.susp _ hj (F.map (coneF.π _) _ (F.map _ _ x)) =
      F.map a _ (F.susp _ hj (F.map _ _ x))
    rw [← map_comp_apply, cone_map_π, map_comp_apply, susp_naturality]

lemma homotopic {f g : P ⟶ Q} (h : Cx.HomotopyF f g) (i) :
    F.map f i = F.map g i := by
  let e : Cx.HomotopyF (𝟙 P ≫ (f - g)) 0 :=
    (h.add (.ofEq (rfl : -g = -g))).congr (by rw [Category.id_comp, sub_eq_add_neg]) (by simp)
  rw [← sub_eq_zero, ← map_sub_hom, ← coneF.ι_desc (f - g) e]
  ext x
  rw [map_comp_apply, (F.null_cone_id _ _).allEq (F.map (coneF.ι _) _ x) 0, map_zero]
  rfl

/-! ## Telescope: as in Cx.tel -/

open Cx (sumF tel telF)

section

variable {X : ℕ → C ⥤ Cx.{0}} (t : ∀ n, X n ⟶ X (n+1)) {n m : ℕ}

/-- Iterated step. -/
def steps ⦃n m⦄ (h : n ≤ m) : X n ⟶ X m where
  app a := tel.step (fun n => (t n).app a) h
  naturality a b f := by
    induction h with
    | refl => simp [Cx.comp_eq]
    | step h ih =>
        rw [tel.step_succ _ h, tel.step_succ _ h, ← Cx.comp_eq, ← Cx.comp_eq,
          ← Category.assoc, ih, Category.assoc, Category.assoc, (t _).naturality]

@[simp] lemma steps_app (h : n ≤ m) (a) :
    (steps t h).app a = tel.step (fun n => (t n).app a) h := rfl

@[simp] lemma steps_refl : steps t (le_refl n) = 𝟙 _ :=
  NatTrans.ext (funext fun a => tel.step_refl (fun n => (t n).app a))

lemma steps_trans {p} (h : n ≤ m) (g : m ≤ p) :
    steps t (h.trans g) = steps t h ≫ steps t g :=
  NatTrans.ext (funext fun a => tel.step_trans (fun n => (t n).app a) h g)

lemma steps_succ (h : n ≤ m) :
    steps t (Nat.le_succ_of_le h) = steps t h ≫ t m :=
  NatTrans.ext (funext fun a => tel.step_succ (fun n => (t n).app a) h)

lemma tel_comm (h : n ≤ m) (i) (x) :
    F.map (telF.ι t m) i (F.map (steps t h) i x) = F.map (telF.ι t n) i x := by
  induction h with
  | refl => simp
  | step h ih =>
      rw [steps_succ t h, map_comp_apply, ← map_comp_apply (f := t _),
        ← F.homotopic (telF.homotopy t _), ih]

private def cut (m) : sumF X ⟶ X m :=
  sumF.desc fun n => if h : n ≤ m then steps t h else 0

private lemma cut_delta (m) : telF.delta t ≫ cut t m = sumF.π X m := by
  apply NatTrans.ext
  funext a
  have e : (cut t m).app a = tel.cut (fun n => (t n).app a) m := by
    simp only [cut, sumF.desc_app, tel.cut]
    congr 1
    funext n
    split <;> rfl
  rw [NatTrans.comp_app, e]
  exact tel.cut_delta (fun n => (t n).app a) m

lemma ι_π (j : ℕ) : sumF.ι X j ≫ sumF.π X j = 𝟙 _ :=
  NatTrans.ext (funext fun _ => by ext; simp)

lemma ι_π_ne {i j : ℕ} (h : j ≠ i) : sumF.ι X i ≫ sumF.π X j = 0 :=
  NatTrans.ext (funext fun _ => by ext; simp [Cx.sum.π_ι_f_ne h])

lemma proj_sum (s : Finset ℕ) (i) (x : ∀ n, F.H (X n) i) (m) :
    F.map (sumF.π X m) i (∑ n ∈ s, F.map (sumF.ι X n) i (x n)) =
      if m ∈ s then x m else 0 := by
  simp only [map_sum, ← map_comp_apply]
  split
  · rw [Finset.sum_eq_single_of_mem m ‹_›, ι_π, map_id]
    · rfl
    · intro n _ hn
      simp [ι_π_ne hn.symm]
  · exact Finset.sum_eq_zero fun n hn => by simp [ι_π_ne (show m ≠ n from by grind)]

lemma tel_delta_injective (i) : Function.Injective (F.map (telF.delta t) i) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨m, x, rfl⟩ := F.compact X i z
  refine Finset.sum_eq_zero fun n hn => ?_
  replace hz := congrArg (F.map (cut t n) i) hz
  rw [map_zero, ← map_comp_apply, cut_delta, proj_sum, ite_eq_left hn] at hz
  rw [hz, map_zero]

lemma tel (i : ℤ) :
    IsDirectLimit.Add (fun _ _ h => F.map (steps t h) i) (fun n => F.map (telF.ι t n) i) := by
  let les := F.coneLES (telF.delta t)
  apply IsDirectLimit.of_add
  · simp
  · intro n m p h g x
    rw [steps_trans t h g, map_comp_apply]
  · intros; apply tel_comm
  · intro z
    obtain ⟨x, rfl⟩ := (les.right rfl z).mp <| F.tel_delta_injective t _ <|
      ((les.left rfl).apply_apply_eq_zero z).trans (map_zero _).symm
    obtain ⟨m, x, rfl⟩ := F.compact _ _ x
    refine ⟨m, ∑ n ∈ Finset.range m, if h : n ≤ m then F.map (steps t h) i (x n) else 0, ?_⟩
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun n hn => by
      rw [dite_eq_left (Finset.mem_range.mp hn).le, tel_comm, telF.ι, map_comp_apply]
  · intro n x h
    rw [telF.ι, map_comp_apply] at h
    obtain ⟨y, hy⟩ := (les.mid i _).mp h
    obtain ⟨p, y, rfl⟩ := F.compact _ _ y
    refine ⟨max n p, le_max_left _ _, ?_⟩
    replace hy := congrArg (F.map (cut t (max n p)) i) hy
    rw [← map_comp_apply, ← map_comp_apply, cut_delta, proj_sum,
      ite_eq_right (by simp), cut, sumF.ι_desc, dite_eq_left (le_max_left ..)] at hy
    exact hy.symm

lemma colim {Y : C ⥤ Cx.{0}} (f : ∀ n, X n ⟶ Y) (hf : ∀ n, t n ≫ f (n+1) = f n)
    (h : ∀ a, Cx.IsHColim (fun _ _ e => (steps t e).app a) (fun n => (f n).app a)) (i) :
    IsDirectLimit.Add (fun _ _ e => F.map (steps t e) i) (fun n => F.map (f n) i) := by
  let g : telF t ⟶ Y := telF.desc f (fun n => .ofEq (hf n).symm)
  have hg n : telF.ι t n ≫ g = f n := telF.ι_desc _ _ _
  have hq a : (g.app a).Qiso := by
    intro j
    apply (Cx.tel.isHColim (fun n => (t n).app a) j).bijective
    have eg n x :
        (g.app a).H j ((Cx.tel.ι (fun n => (t n).app a) n).H j x) = ((f n).app a).H j x := by
      rw [← hg, NatTrans.comp_app, Cx.comp_eq, Cx.Hom.comp_H]
      rfl
    simp_rw [eg]
    exact h a j
  refine (F.tel t i).transfer (fun _ => id) (F.map g i) (by intros; rfl) ?_
    (fun _ => Function.surjective_id) (F.qiso _ hq i)
  intro n x
  dsimp only [id_eq]
  rw [← hg, map_comp_apply]

end

/-! ## Restriction -/

variable {D : Type*} [Category* D]
open Functor

def along (u : C ⥤ D) : Probe D where
  H P := F.H (u ⋙ P)
  add _ _ := F.add ..
  rat _ _ := F.rat ..
  map f := F.map (whiskerLeft u f)
  map_id _ := F.map_id _
  map_comp f g := F.map_comp (whiskerLeft u f) (whiskerLeft u g)
  map_add f g := F.map_add (whiskerLeft u f) (whiskerLeft u g)
  δ {_ _ _} {f g} s :=
    F.δ (f := whiskerLeft u f) (g := whiskerLeft u g) (fun _ => s _)
  les s := F.les (fun _ => s _)
  δ_naturality _ _ _ b _ hx hy :=
    F.δ_naturality _ _ _ (whiskerLeft u b) _
      (congrArg (whiskerLeft u) hx) (congrArg (whiskerLeft u) hy)
  qiso _ h := F.qiso _ (fun _ => h _)
  compact P := F.compact (fun n => u ⋙ P n)

end Probe
end OAI.NumberTheory.Transcendence.MixedTate.DAK
