module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Transport.FrameMap
public import OAI.NumberTheory.Langlands.LocalWD.Realization
public import OAI.NumberTheory.Langlands.CoinvAPI
public import OAI.NumberTheory.Langlands.LocalWD.Away.Realizes

import OAI.NumberTheory.Langlands.LocalWD.Away.Inertia
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.WDTate
import OAI.NumberTheory.Langlands.WD.ScaleN

/-!
# Common WD theory from the comparison construction
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD

open Comparison Local FRep Filter Topology LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] [LocalWDData]

variable (K p) in
/-- Agreement with some Deligne formula, for use in common theory. -/
def Deligne : Prop :=
  ∀ {X : FRep (QpBar p) (AbsGal K)}, X.IsContinuous → ∃ c, Away.IsParameter c ∧
    Away.Realizes c (X.comp (toGalois K).toMonoidHom) X.localWD

variable [PeriodRings]
  {S : Type} [CommRing S] [Algebra (QpBar p) S]
  (C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S)

local notation "GalRep" => FRep (QpBar p) (AbsGal K)

structure Core : Prop where
  actual : extract K p = C.realization
  admits {X : GalRep} : X.LocalGeometric → C.Admissible X
  π : C.π = (toGalois K).toMonoidHom
  small : Tendsto C.τ C.small (𝓝 1)
  line (a : ℤ) : C.HasFrame (tateLine K p a) (WD.tate 1 a)
  transport (σ : Gp p) : Nonempty (C.Transport C σ.toAlgHom.toRingHom)

namespace Core

variable {C} (B : Core C) {X Y : FRep (QpBar p) (AbsGal K)}

def compatible : C.Compatible (extract K p) FRep.LocalGeometric :=
  C.compatible B.actual (fun _ => B.admits)

def frame (hX : X.LocalGeometric) : C.Frame X X.localWD :=
  B.compatible.frame hX

theorem map_eq (hX : X.LocalGeometric) (hY : Y.LocalGeometric) (f : X.Hom Y) :
    X.localWDMap f = (B.frame hX).map (B.frame hY) f :=
  B.compatible.map_eq hX hY f

include B

theorem has (hX : X.LocalGeometric) : C.HasFrame X X.localWD :=
  ⟨B.frame hX⟩

theorem identify {D} (h : C.HasFrame X D) : X.localWD.Iso D := by
  change ((extract K p).obj X).Iso D
  rw [B.actual]
  obtain ⟨F⟩ := h
  exact (C.frame ⟨_, ⟨F⟩⟩).iso F

theorem tate (hX : X.LocalGeometric) (a : ℤ) :
    (X.tate a).localWD.Iso (X.localWD.tate a) := by
  refine B.identify (((B.has hX).tensor (B.line a)).congr (X.tensor_tateLine a) ?_)
  rw [WD.tensor_tate]
  exact X.localWD.tensor_one.tate a

theorem artin (hX : X.OpenKer) :
    X.localWD.N = 0 ∧ X.localWD.r.Iso (X.comp (toGalois K).toMonoidHom) := by
  have F := Frame.ofSmooth C X _ B.π (B.small.eventually hX.eventually)
    (hX.comp _ (toGalois K).continuous)
  have e := B.identify ⟨F⟩
  exact ⟨e.N_eq_zero_iff.mpr rfl, e.r⟩

end Core

variable (K p) in
def Restriction : Prop :=
  ∀ {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {X : GalRep} (_ : X.LocalGeometric) (f : ClosureHom K L) (_ : Isometry f.base)
    (j : LocalWeil L →* LocalWeil K) (hj : WeilDegree.Compatible j)
    (_ : ∀ w, toGalois K (j w) = f.galMap (toGalois L w)),
    (X.galRes f).localWD.Iso (X.localWD.comp j hj)

theorem Core.theory {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}
    (B : Core C) (hr : Restriction K p) (hd : (resChar K).val ≠ p → Deligne K p) :
    LocalWDAt K p where
  localWDMap_id h := by
    rw [B.map_eq h h]
    exact WD.Hom.r_injective (B.frame h).wmap_id
  localWDMap_comp h h' h'' g f := by
    rw [B.map_eq h h'', B.map_eq h' h'', B.map_eq h h']
    exact WD.Hom.r_injective
      ((B.frame h).wmap_comp (B.frame h').toWeilFrame (B.frame h'').toWeilFrame f g)
  localWDMap_add h h' f g := by
    rw [B.map_eq h h', B.map_eq h h', B.map_eq h h']
    exact WD.Hom.r_injective ((B.frame h).wmap_add (B.frame h').toWeilFrame f g)
  localWDMap_smul h h' a f := by
    rw [B.map_eq h h', B.map_eq h h']
    exact WD.Hom.r_injective ((B.frame h).wmap_smul (B.frame h').toWeilFrame f a)
  localWD_dim h := (B.frame h).dim
  localWDMap_rank h h' f := by
    rw [B.map_eq h h']
    exact (B.frame h).wmap_rank (B.frame h').toWeilFrame f
  localWD_prod h h' := B.identify ((B.has h).prod (B.has h'))
  localWD_pi h := B.identify (HasFrame.pi C _ B.π (fun i => B.has (h i)))
  localWD_tensor h h' := B.identify ((B.has h).tensor (B.has h'))
  localWD_dual h := B.identify ((B.has h).dual)
  localWD_linHom h h' := B.identify ((B.has h).linHom (B.has h'))
  localWD_zero := B.identify (HasFrame.zero C _ B.π)
  localWD_one := B.identify (HasFrame.one C _ B.π)
  localWD_tateLine a := B.identify (B.line a)
  localWD_tate := B.tate
  localWD_map h σ := by
    obtain ⟨T⟩ := B.transport σ
    exact B.identify (T.map (B.has h))
  localWD_galRes' := hr
  localWD_of_openKer := B.artin
  localWD_char h ne w := by
    obtain ⟨_, _, hh⟩ := hd ne h.isContinuous
    exact congrFun hh.char w
  localWD_roots h ne w := by
    obtain ⟨_, _, hh⟩ := hd ne h.isContinuous
    exact congrFun hh.roots w
  norm_eq_one_of_mem_localWD_roots {_} h ne {w} _ ha := by
    obtain ⟨_, _, hh⟩ := hd ne h.isContinuous
    rw [hh.roots] at ha
    exact h.isContinuous.unit_root (g := toGalois K w) ha
  localWD_conj h ne _ hw := by
    obtain ⟨_, _, hh⟩ := hd ne h.isContinuous
    exact hh.conj hw
  localWD_N_eq_zero_iff h ne := by
    obtain ⟨_, hc, hh⟩ := hd ne h.isContinuous
    exact hh.N_zero hc
  localWD_of_N_eq_zero h ne := by
    obtain ⟨_, _, hh⟩ := hd ne h.isContinuous
    exact hh.of_zero
  localWD_unramified_iff h ne := by
    obtain ⟨_, hc, hh⟩ := hd ne h.isContinuous
    exact hh.unramified hc
  localWD_eulerPart h ne := by
    obtain ⟨_, hc, hh⟩ := hd ne h.isContinuous
    exact hh.eulerPart hc

omit [PeriodRings] in
theorem coinv (hd : ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime], (resChar K).val ≠ p → Deligne K p) :
    LocalWDCoinvAPI where
  exists_surjective_localWD_coinv h ne := by
    obtain ⟨_, hc, hh⟩ := hd _ _ ne h
    exact hh.coinv hc

end OAI.NumberTheory.Langlands.LocalWD
