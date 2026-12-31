module

public import OAI.NumberTheory.Langlands.Low.Plus
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.StoragePack

/-! Ultrapower of a pack, landed on enlarged wires. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Plus

open Filter
open scoped Ac Classical

variable {I : Type} (U : UFrame I) {S : Store.{0}} (D : ChartBook S)

def book : ChartBook (U.store fun _ => S) where
  Chart := I → D.Chart
  loc a := U.cls (fun i => D.loc (a i))
  tiny a := (U.store_tiny _ _).mpr (.of_forall fun _ => D.tiny _)
  exists_loc := by
    intro r hr
    obtain ⟨r,rfl,h⟩ := U.store_tiny_lift _ hr
    choose a ha using fun i => D.exists_loc (h i)
    exact ⟨a,U.cls_eq.mpr (.of_forall ha)⟩
  empty _ := D.empty
  loc_empty := U.cls_eq.mpr (.of_forall fun _ => D.loc_empty)

variable {U D}

theorem ae_sends {m a b} (h : (book U D).Sends (U.cls m) a b) :
    ∀ᶠ i in U.f, D.Sends (m i) (a i) (b i) := U.cls_eq.mp h

theorem ae_split {a b c} (h : (book U D).Split a b c) :
    ∀ᶠ i in U.f, D.Split (a i) (b i) (c i) :=
  ((U.cls_disjoint _ _).mp h.disjoint).mp
    ((U.cls_eq.mp h.union).mono fun _ e d => ⟨d,e⟩)

variable {K C : Ac.{0}} [Tensor K] [Tensor C] {s : SpoolData K}
variable {G : TFun (U.spool fun _ => s) C} (l : Local G)
variable {P : PackOn D K} (p : P.Small s.mass)

def battery (G : TFun (U.spool fun _ => s) C) (p : P.Small s.mass) (a : (book U D).Chart) :
    Plus G := ⟨fun i => P.bat (a i), 1, .of_forall fun _ => (p _).le⟩

def join (l : Local G) (p : P.Small s.mass) {a b c} (h : (book U D).Split a b c) :
    IsoA (battery G p a ⊗ₒ battery G p b) (battery G p c) :=
  vecIso G l _ _ _ (fun _ hi => P.join hi) (ae_split h)

def ren (l : Local G) (p : P.Small s.mass) {m a b} (h : (book U D).Sends m a b) :
    IsoA (battery G p a) (battery G p b) :=
  vecIso G l _ _ (fun i => D.Sends ((U.cls_surjective m).choose i) (a i) (b i))
    (fun _ hi => P.ren hi)
    (ae_sends (by rw [(U.cls_surjective m).choose_spec]; exact h))

theorem ren_vec (m : I → S.Move) {a b} (h : (book U D).Sends (U.cls m) a b) :
    (ren l p h).hom = vec G (battery G p a) (battery G p b)
      (fun i => if hi : D.Sends (m i) (a i) (b i) then (P.ren hi).hom else 0) := by
  dsimp only [ren, vecIso]
  apply l
  filter_upwards [U.cls_eq.mp (U.cls_surjective (U.cls m)).choose_spec] with i hi
  exact congrArg (fun x => if h : D.Sends x (a i) (b i) then (P.ren h).hom else 0) hi

def u (l : Local G) (p : P.Small s.mass) :
    IsoA (tUnit _) (battery G p (book U D).empty) :=
  vecIso G l _ _ (fun _ => True) (fun _ _ => P.unit) (.of_forall fun _ => trivial)

def pack (l : Local G) (p : P.Small s.mass) : PackOn (book U D) (Plus G) where
  bat := battery G p
  ren h := ren l p h
  join h := join l p h
  unit := u l p
  ren_one a := by
    rw [ren_vec _ _ (fun _ => 1), vec_id G]
    apply l
    filter_upwards with i
    erw [dite_eq_left (D.sends_one _)]
    exact P.ren_one _
  ren_seq {a b c m n} h h' := by
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    obtain ⟨n,rfl⟩ := U.cls_surjective n
    erw [ren_vec _ _ _ h, ren_vec _ _ _ h', ren_vec l p (fun i => n i * m i)
      ((book U D).sends_mul h h'), vec_seq]
    apply l
    filter_upwards [ae_sends h, ae_sends h'] with i hi hi'
    erw [dite_eq_left hi, dite_eq_left hi', dite_eq_left (D.sends_mul hi hi')]
    exact P.ren_seq hi hi'
  ren_agree {a b m n} h h' e := by
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    obtain ⟨n,rfl⟩ := U.cls_surjective n
    apply IsoA.ext
    rw [ren_vec, ren_vec]
    apply l
    filter_upwards [ae_sends h, ae_sends h', (U.store_agree ..).mp e] with i hi hi' he
    erw [dite_eq_left hi, dite_eq_left hi', P.ren_agree hi hi' he]
  join_ren {a b c d e f m} h ha hb hc := by
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    rw [ren_vec, ren_vec, ren_vec]
    dsimp only [join, vecIso]
    erw [vec_seq, vec_tensor, vec_seq]
    apply l
    filter_upwards [ae_split h, ae_sends ha, ae_sends hb, ae_sends hc] with i hi hai hbi hci
    erw [dite_eq_left hi, dite_eq_left hci, dite_eq_left hai, dite_eq_left hbi,
      dite_eq_left (D.sends_split hai hbi hci hi)]
    exact P.join_ren hi hai hbi hci
  join_assoc h hl h' hr := by
    dsimp only [join, vecIso]
    erw [vec_assoc G, vec_id G, vec_id G, vec_tensor, vec_tensor, vec_seq, vec_seq, vec_seq]
    apply l
    filter_upwards [ae_split h, ae_split hl, ae_split h', ae_split hr] with i hi hli hi' hri
    rw [dite_eq_left hi, dite_eq_left hli, dite_eq_left hi', dite_eq_left hri]
    exact P.join_assoc hi hli hi' hri
  join_braid h := by
    dsimp only [join, vecIso]
    erw [vec_braid G, vec_seq]
    apply l
    filter_upwards [ae_split h] with i hi
    rw [dite_eq_left hi.symm, dite_eq_left hi]
    exact P.join_braid hi
  join_unit_left a := by
    dsimp only [join, u, vecIso]
    erw [vec_left G, vec_id G, vec_tensor, vec_seq]
    apply l
    filter_upwards with i
    erw [dite_eq_left trivial, dite_eq_left (D.split_left _)]
    exact P.join_unit_left _
  join_unit_right a := by
    dsimp only [join, u, vecIso]
    erw [vec_right G, vec_id G, vec_tensor, vec_seq]
    apply l
    filter_upwards with i
    erw [dite_eq_left trivial, dite_eq_left (D.split_right _)]
    exact P.join_unit_right _

end OAI.NumberTheory.Langlands.Low.Plus
