module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkRange
import OAI.NumberTheory.Langlands.AG.Space.External

/-!
# Products at the port

`quay`: slotwise families
`berth`: embedding of a general family into this picture
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R)

section
variable {W X Y Z : R.I → Space R.k}

lemma hall_pb {a : ∀ i, W i ⟶ X i} {b : ∀ i, W i ⟶ Y i}
    {c : ∀ i, X i ⟶ Z i} {d : ∀ i, Y i ⟶ Z i}
    (sq : ∀ i, IsPullback (a i) (b i) (c i) (d i)) :
    IsPullback (S.hallMap a) (S.hallMap b) (S.hallMap c) (S.hallMap d) :=
  prod.map_pb (pi.map_pb sq) (.id_horiz _)

lemma hall_stable
    (P : ∀ {X Y : Space R.k}, (Y ⟶ X) → Prop)
    (iso : ∀ {X Y} (f : Y ⟶ X) [IsIso f], P f)
    (comp : ∀ {X Y Z} {f : Z ⟶ Y} {g : Y ⟶ X}, P f → P g → P (f ≫ g))
    (base : ∀ {X Y Z W} {f : Y ⟶ X} {g : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z},
        P f → IsPullback a b f g → P b)
    {f : ∀ i, X i ⟶ Y i} (h : ∀ i, P (f i)) : P (S.hallMap f) :=
  base (pi.map_stable P iso comp base h) (prod.map_fst_pb ..)

/-- Regrouping. -/
def quilt (X Y : R.I → Space R.k) : S.hall X ×ₛ pi Y ⟶ S.hall (fun i => X i ×ₛ Y i) :=
  prod.lift (pi.lift fun i => prod.lift (prod.fst ≫ S.hallSlot X i) (prod.snd ≫ pi.π _ _))
    (prod.fst ≫ prod.snd)

instance (X Y : R.I → Space R.k) : IsIso (S.quilt X Y) :=
  ⟨prod.lift (S.hallMap fun _ => prod.fst) (prod.fst ≫ pi.map fun _ => prod.snd),rfl,rfl⟩

end

section
variable (t m : ℕ∞) {Y : R.I → Space R.k} (f : ∀ i, Y i ⟶ S.pole i)

def quay : S.port t m (S.hallMap f) ⟶ S.hall (fun i => uBranch.over t m (f i)) :=
  prod.lift (pi.lift fun i => pb.lift (pb.fst .. ≫ S.hallSlot _ i)
    (pb.snd .. ≫ S.hallSlot _ i)
    (congrArg (· ≫ S.hallSlot S.pole i) (pb.condition (S.result t m) (S.hallMap f))))
    (pb.fst .. ≫ prod.snd)

@[reassoc (attr := simp)] lemma quay_fst :
    S.quay t m f ≫ S.hallMap (fun _ => pb.fst ..) = pb.fst .. := rfl

@[reassoc (attr := simp)] lemma quay_snd :
    S.quay t m f ≫ S.hallMap (fun _ => pb.snd ..) = pb.snd .. :=
  prod.hom_ext rfl (congrArg (fun g : _ ⟶ S.poles => g ≫ prod.snd) (pb.condition (S.result t m) (S.hallMap f)))

set_option backward.isDefEq.respectTransparency.types false in
instance : IsIso (S.quay t m f) := by
  have sq := S.hall_pb (fun i => pb.isPullback (uBranch.result _ _ _ _ t m) (f i))
  exact ⟨pb.lift _ _ sq.w, pb.hom_ext (by simp) (by simp), sq.hom_ext (by simp) (by simp)⟩

lemma quay_project :
    S.quay t m f ≫ S.hallMap (fun _ => uBranch.project ..) = S.shore t m (S.hallMap f) := rfl

lemma quay_portal :
    S.quay t m f ≫ S.hallMap (fun _ => uBranch.portal ..) =
      S.dock t m (S.hallMap f) ≫ S.quilt _ _ :=
  prod.hom_ext rfl
    (congrArg (fun g : _ ⟶ S.poles => g ≫ prod.snd) (pb.condition (S.result t m) (S.hallMap f)))

lemma quay_pb :
    IsPullback (S.quay t m f) (S.dock t m (S.hallMap f))
      (S.hallMap (fun _ => uBranch.portal ..)) (S.quilt _ _) :=
  .of_horiz_isIso ⟨S.quay_portal t m f⟩

@[reassoc]
lemma lowerPort_quay {t' m'} (ht : t ≤ t') (hm : m ≤ m') :
    S.lowerPort ht hm (S.hallMap f) ≫ S.quay t m f =
      S.quay t' m' f ≫ S.hallMap (fun i => uBranch.lowerOver (f i) ht hm) := rfl

end

def coreSlots (a : ℕ) (i : R.I) : (S.coreSub a i).space ⟶ S.pole i :=
  Subsp.ι _

abbrev coreQuay (t m : ℕ∞) (a : ℕ) :
    S.port t m (S.coreIncl a) ⟶
      S.hall (fun i => uBranch.piece R.p R.k R.σ (S.profile i).word a t m) :=
  S.quay t m (S.coreSlots a)

variable {Y Y' : Space R.k} {f : Y ⟶ S.poles} {f' : Y' ⟶ S.poles}
    (t m : ℕ∞) (g : Y' ⟶ Y) (e : g ≫ f = f')

abbrev portBase := S.portMap (le_refl t) (le_refl m) g e

@[reassoc] lemma portBase_fst : S.portBase t m g e ≫ pb.fst .. = pb.fst .. := by
  simp [portBase]

@[reassoc] lemma portBase_shore : S.portBase t m g e ≫ S.shore t m f = S.shore t m f' := by
  simp [portBase]

lemma portBase_pb :
    IsPullback (S.portBase t m g e) (pb.snd ..) (pb.snd ..) g :=
  .of_right (by rw [portBase_fst,e]; exact pb.isPullback _ _) rfl (pb.isPullback _ _)

lemma portBase_dock_pb :
    IsPullback (S.portBase t m g e) (S.dock t m f') (S.dock t m f)
      (prod.map g (𝟙 _)) :=
  .of_bot (S.portBase_pb t m g e) (S.portMap_dock ..) (prod.map_fst_pb g _).flip

variable {t m} {t' m' : ℕ∞} (ht : t ≤ t') (hm : m ≤ m')

@[reassoc]
lemma portBase_lower :
    S.portBase t' m' g e ≫ S.lowerPort ht hm f =
      S.lowerPort ht hm f' ≫ S.portBase t m g e :=
  pb.hom_ext (by simp [portBase,lowerPort]) rfl

lemma portBase_lower_pb :
    IsPullback (S.portBase t' m' g e) (S.lowerPort ht hm f')
      (S.lowerPort ht hm f) (S.portBase t m g e) :=
  .of_bot (S.portBase_pb t' m' g e)
    (S.portBase_lower ..) (S.portBase_pb t m g e)

abbrev berth (t m : ℕ∞) {a : ℕ} (hf : S.WithinCores f a) :=
  S.portBase t m hf.lift hf.lift_incl

namespace PortRange

variable {S} {a b : ℕ}

lemma smaller (r : S.PortRange a t m) (h : b ≤ a) : S.PortRange b t m :=
  fun i => (r i).smaller h

lemma increase (r : S.PortRange a t m) (h : m ≤ m') : S.PortRange a t m' :=
  fun i => (r i).increase h

lemma top : S.PortRange a ⊤ ⊤ := fun _ => MarkRange.top

end PortRange

def portStart (a : ℕ) :=
  max 1 (Finset.univ.sup fun i => MarkRange.threshold (S.profile i).word a)

lemma portStart_pos (a : ℕ) : 0 < S.portStart a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

lemma portRange_of_le {a t : ℕ} (h : S.portStart a ≤ t) (hm : (MarkRange.level a t : ℕ∞) ≤ m) :
    S.PortRange a t m :=
  fun i => MarkRange.level_iff.mpr
    ⟨le_trans (Finset.le_sup (f := fun i => MarkRange.threshold (S.profile i).word a)
      (Finset.mem_univ i)) ((le_max_right ..).trans h),hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
