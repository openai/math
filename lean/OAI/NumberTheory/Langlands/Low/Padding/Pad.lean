module

public import OAI.NumberTheory.Langlands.Landing
public import OAI.NumberTheory.Langlands.StorageFinite
public import OAI.NumberTheory.Langlands.NSASpool
public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.PackOn.TandemPack
import OAI.NumberTheory.Langlands.Store.TandemRoutes
public import OAI.NumberTheory.Langlands.Slots
import OAI.NumberTheory.Langlands.Slots.SlotsPack
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! Enlarge a prescribed pack to include all small batteries. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Padding

open scoped Ac

variable {N K : Ac.{0}} [Tensor N] [Tensor K]
variable {S T : Store.{0}} {B : ChartBook S} {D : ChartBook T}

def inc (S T : Store.{0}) : S.Hom (S.tandem T) where
  region r := (r,⊥)
  move m := (m,1)
  bot := rfl
  inf _ _ := Prod.ext rfl (inf_idem _).symm
  sup _ _ := Prod.ext rfl (sup_idem _).symm
  tiny h := ⟨h,T.tiny_bot⟩
  one := rfl
  mul _ _ := Prod.ext rfl (one_mul _).symm
  act _ _ := Prod.ext rfl (T.one_act _).symm
  agree h := Store.tandem_agree.mpr ⟨h, fun _ _ => rfl⟩

def insertChart (B : ChartBook S) (D : ChartBook T) :
    B.Morphism (B.tandem D) (inc S T) :=
  ⟨fun i => (i,D.empty), fun _ => Prod.ext rfl D.loc_empty⟩

private theorem serves (r : S.Routes) (t : T.Routes) :
    (inc S T).Serves r (r.tandem t) where
  region a := Prod.ext (top_inf_eq _).symm (bot_inf_eq _).symm
  agree _ := Store.tandem_agree.mpr ⟨fun _ _ => rfl, by
    intro _ h
    rw [le_bot_iff.mp h, Store.act_bot, Store.act_bot]⟩

theorem join_empty (L : PackOn D K) :
    (L.join (D.split_left D.empty)).hom =
      L.unit.inv ▷ₐ _ ≫ₐ (tLUnit _).hom := by
  rw [← L.join_unit_left, ← Mor.seq_assoc, ← wr_seq]
  simp

def peel (L : PackOn D K) (X : K) : IsoA (X ⊗ₒ L.bat D.empty) X :=
  ((IsoA.refl X).tensor L.unit.symm).trans (tRUnit _)

theorem peel_nat (L : PackOn D K) {X Y : K} (f : Mor X Y) :
    f ▷ₐ _ ≫ₐ (peel L _).hom = (peel L _).hom ≫ₐ f := by
  unfold peel
  strings

theorem peel_split (L : PackOn D K) {X Y Z : K} (f : Mor (X ⊗ₒ Y) Z) :
    (PackOn.loft ..).hom ≫ₐ f ⊗ₐ (L.join (D.split_left D.empty)).hom ≫ₐ (peel L _).hom =
      (peel L _).hom ⊗ₐ (peel L _).hom ≫ₐ f := by
  rw [join_empty]
  unfold peel PackOn.loft
  strings

variable (P : PackOn B N) (J : TFun N K)

def transport (L : PackOn D K) :
    P.Transport ((P.after J).tandem L) (insertChart B D) J where
  bat i := peel L _
  join h := by
    change ((PackOn.loft ..).hom ≫ₐ
      ((J.mul ..).hom ≫ₐ J.map (P.join h).hom) ⊗ₐ (L.join (D.split_left _)).hom) ≫ₐ _ = _
    erw [Mor.seq_assoc]
    exact peel_split _ _
  ren h := by
    change J.map (P.ren h).hom ⊗ₐ (L.ren (D.sends_one D.empty)).hom ≫ₐ _ = _
    rw [L.ren_one]
    exact peel_nat _ _

theorem pad (s : SpoolData K)
    (hi : ∀ {X Y : K}, IsoA X Y → s.mass X = s.mass Y)
    (p : P.Small (fun X => s.mass (J X))) :
    ∃ (κ : Type) (L : PackOn (Slots.book κ) K),
      ((P.after J).tandem L).Small s.mass ∧ ((P.after J).tandem L).Rich s.mass ∧
      ∀ r : S.Routes, ∃ t, (inc S (Slots.store κ)).Serves r t := by
  let := Slots.kit
  let κ := {X : K // s.mass X = 1}
  let f : κ → K := Subtype.val
  let L := Slots.pack f
  refine ⟨κ,L,?_,?_,
    fun r => ⟨_, serves r (Slots.routes κ)⟩⟩
  · have hl : L.Small s.mass := Slots.small _ hi s.mul s.one fun x => by
      obtain ⟨e⟩ := Slots.pack_single f x
      exact (hi e).trans x.1.property
    rintro ⟨i,j⟩
    change s.mass (J (P.bat i) ⊗ₒ L.bat j) = 1
    rw [s.mul, hl, mul_one]
    exact p i
  · intro X h
    let x : Slots.Slot κ := (⟨X,h⟩,0)
    obtain ⟨e⟩ := Slots.pack_single f x
    exact ⟨(B.empty, Slots.single x), ⟨(tLUnit _).symm.trans
      ((P.after J).unit.tensor e.symm)⟩⟩

end OAI.NumberTheory.Langlands.Low.Padding
