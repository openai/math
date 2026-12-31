module

public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.NumberTheory.Langlands.ULPlan.Saturated
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# A reservoir for window coefficients

* Tank: measured ultralimit at fixed width.
* Pump: embedding of the brewed window into the tank.
* Pump chart on raw arrows between panes.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
open Filter Topology Depths Win

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (P : I → Cloud)

section

omit [Serre.Available] in
theorem _root_.OAI.NumberTheory.Langlands.Depths.Win.incl_sat (C : Ac) [Abel C] [Depths C] (w : ℝ) :
    (incl (C := C) (w := w)).SaturatedEmbedding :=
  AF.SaturatedEmbedding.of_closed_sub (incl_exact _ _) (incl_full _ _) (incl_faithful _ _)
    fun {X Y} _ hi ↦ ⟨⟨Y, (killed X).monic hi⟩, ⟨IsoA.refl _⟩⟩

variable (w : ℝ)

abbrev tank := U.ranked (fun i ↦ Win (P i).C w)

abbrev cistern := U.ranked (fun i ↦ (P i).C)

omit [Serre.Available] in
theorem tank_pass :
    (U.tank P w).PassFamily (U.cistern P) (fun i ↦ i) (fun _ ↦ incl) :=
  (U.tank P w).pass_ranked _ (fun _ ↦ incl_exact _ _) (fun _ _ ↦ rfl)

@[expose, instance_reducible]
def tankIncl : AF (U.tank P w).cat (U.cistern P).cat :=
  (U.tank P w).sendFamily _ _ _ (U.tank_pass P w)

theorem tankIncl_rep (X : (U.tank P w).cat) (i : I) :
    (U.tankIncl P w X).rep i = incl (X.rep i) := rfl

theorem tankIncl_sat : (U.tankIncl P w).SaturatedEmbedding :=
  (U.tank P w).send_saturated _ _ (U.tank_pass P w) fun _ ↦ incl_sat _ _

theorem tankIncl_len (X : (U.tank P w).cat) :
    len _ (U.tankIncl P w X) = len _ X :=
  congrArg ENNReal.toReal ((U.tank P w).elen_send _ _ (U.tank_pass P w) X)

theorem tankIncl_map (X Y : (U.tank P w).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (U.tankIncl P w).map ((U.tank P w).map X Y f) =
      (U.cistern P).map (U.tankIncl P w X) (U.tankIncl P w Y) (fun i ↦ incl.map (f i)) :=
  (U.tank P w).sendFamily_map _ _ _ (U.tank_pass P w) X Y f

omit [Serre.Available] in
theorem jar_pass :
    (U.jar P).PassFamily (U.cistern P) (fun i ↦ i) (fun _ ↦ AF.id _) :=
  (U.jar P).pass_ranked _ (fun _ ↦ fun _ _ _ _ _ h ↦ h) (fun _ _ ↦ rfl)

@[expose, instance_reducible]
def jarIncl : AF (U.jar P).cat (U.cistern P).cat :=
  (U.jar P).sendFamily _ _ _ (U.jar_pass P)

theorem jarIncl_rep (X : (U.jar P).cat) (i : I) :
    (U.jarIncl P X).rep i = X.rep i := rfl

theorem jarIncl_sat : (U.jarIncl P).SaturatedEmbedding := by
  refine (U.jar P).send_saturated _ _ (U.jar_pass P) fun i ↦ ?_
  exact AF.SaturatedEmbedding.of_closed_sub
    (fun _ _ _ _ _ h ↦ h) (fun _ _ f ↦ ⟨f, rfl⟩) (fun _ _ _ _ h ↦ h)
    (fun {_ Y} _ _ ↦ ⟨Y, ⟨IsoA.refl _⟩⟩)

theorem jarIncl_len (X : (U.jar P).cat) :
    len _ (U.jarIncl P X) = len _ X :=
  congrArg ENNReal.toReal ((U.jar P).elen_send _ _ (U.jar_pass P) X)

theorem jarIncl_map (X Y : (U.jar P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (U.jarIncl P).map ((U.jar P).map X Y f) =
      (U.cistern P).map (U.jarIncl P X) (U.jarIncl P Y) f :=
  (U.jar P).sendFamily_map _ _ _ (U.jar_pass P) X Y f

end

variable [Brew] {w d : ℝ}

theorem tankSlot_ok (h : d ≤ w) (X : (U.brew P).N) :
    (U.tank P w).ok (fun i ↦ (P i).W.pane h (U.pass P i X)) := by
  obtain ⟨r, hr⟩ := U.pass_bdd P X
  apply (U.ranked_ok _ _).mpr
  exact ⟨max d 0 * r, hr.mono fun i hi ↦ by
    rw [Wires.len_pane]
    exact mul_le_mul_of_nonneg_left hi (le_max_right ..)⟩

@[expose, instance_reducible]
def tankSlot (h : d ≤ w) (X : (U.brew P).N) : (U.tank P w).cat :=
  (U.tank P w).obj _ (U.tankSlot_ok P h X)

theorem tankIncl_slot (h : d ≤ w) (X : (U.brew P).N) :
    U.tankIncl P w (U.tankSlot P h X) = U.jarIncl P ((U.brew P).W.eval d X) := rfl

variable (w)

theorem exists_pump :
    ∃ F : AF (Win (U.brew P).C w) (U.tank P w).cat,
      Nonempty (AI (F.seq (U.tankIncl P w)) (incl.seq (U.jarIncl P))) := by
  apply (U.tankIncl_sat P w).lift
  intro X
  obtain ⟨Y, f, hf⟩ := (U.brew P).W.panel_covers w X
  exact (U.tankIncl_sat P w).closed_quot (X := U.tankSlot P (le_refl w) Y)
    ((U.jarIncl_sat P).exact.map_epic ((incl_exact _ _).map_epic hf))

def pump : AF (Win (U.brew P).C w) (U.tank P w).cat :=
  (U.exists_pump P w).choose

def pumpChart : AI ((U.pump P w).seq (U.tankIncl P w)) (incl.seq (U.jarIncl P)) :=
  (U.exists_pump P w).choose_spec.some

theorem pump_sat : (U.pump P w).SaturatedEmbedding :=
  (((incl_sat _ _).seq (U.jarIncl_sat P)).of_iso (U.pumpChart P w).symm).of_seq
    (U.tankIncl_sat P w).faithful

theorem pump_len (X : Win (U.brew P).C w) :
    len _ (U.pump P w X) = len _ X :=
  calc
    _ = _ := (U.tankIncl_len P w _).symm
    _ = _ := (len _).iso ((U.pumpChart P w).app X)
    _ = _ := U.jarIncl_len P _

variable {w}

@[expose]
def pumpSeam (h : d ≤ w) (X : (U.brew P).N) : IsoA
    (U.jarIncl P (incl ((U.brew P).W.pane h X)))
    (U.tankIncl P w (U.tankSlot P h X)) :=
  IsoA.refl _

def pumpSlot (h : d ≤ w) (X : (U.brew P).N) :
    IsoA (U.pump P w ((U.brew P).W.pane h X)) (U.tankSlot P h X) :=
  (U.tankIncl_sat P w).full.preimageIso (U.tankIncl_sat P w).faithful
    (((U.pumpChart P w).app _).trans (U.pumpSeam P h X))

theorem pumpSlot_incl (h : d ≤ w) (X : (U.brew P).N) :
    (U.tankIncl P w).map (U.pumpSlot P h X).hom =
      ((U.pumpChart P w).app ((U.brew P).W.pane h X)).hom ≫ₐ
      (U.pumpSeam P h X).hom :=
  (U.tankIncl_sat P w).full.map_preimageIso_hom (U.tankIncl_sat P w).faithful
    (((U.pumpChart P w).app _).trans (U.pumpSeam P h X))

section

variable {d' : ℝ} (h : d ≤ w) (k : d' ≤ w)
  (X Y : (U.brew P).N)
  (f : ∀ i, Mor ((P i).W.pane h (U.pass P i X))
      ((P i).W.pane k (U.pass P i Y)))

@[expose]
def paneRaw : Mor ((U.brew P).W.pane h X) ((U.brew P).W.pane k Y) :=
  liftMap ((U.jar P).map _ _ fun i ↦ incl.map (f i))

theorem pumpSlot_natural :
    (U.pump P w).map (U.paneRaw P h k X Y f) ≫ₐ (U.pumpSlot P k Y).hom =
      (U.pumpSlot P h X).hom ≫ₐ
      (U.tank P w).map (U.tankSlot P h X) (U.tankSlot P k Y) f := by
  apply (U.tankIncl_sat P w).faithful
  rw [AF.map_seq, AF.map_seq, pumpSlot_incl, pumpSlot_incl, tankIncl_map]
  rw [← AF.seq_map, ← Mor.seq_assoc, (U.pumpChart P w).natural, Mor.seq_assoc,
    Mor.seq_assoc]
  congr 1
  erw [AF.seq_map, paneRaw, incl_liftMap, jarIncl_map]
  exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm

end

end OAI.NumberTheory.Langlands.UFrame
