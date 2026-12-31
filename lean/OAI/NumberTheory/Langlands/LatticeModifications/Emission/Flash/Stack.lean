module

public import OAI.NumberTheory.Langlands.AF.Pairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
public import OAI.NumberTheory.Langlands.Mor.Regular
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-! # Pairs for the combined step

Stack yearly pairing relations. Here old year horizontal, so denominator
clearance is elementary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
open Filter
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
    {A : I → Heart} {b : U.Branch V} {B : J → Heart}

def Clear (U : UFrame I) (A : I → Heart) : Prop :=
  ∀ᶠ i in U.f, ∀ {X Y : (A i).C} (f : Mor X Y), f.Regular

variable [Serre.Available.{0}]

local notation "P" => Heart.plan U A
local notation "N" => Heart.plan U (fun i => Heart.step (b.over i) B)

theorem clear (h : Clear U A)
    {X Y : (P).cat} (f : Mor X Y) :
    ∃ g, (P).map X Y g = f := by
  obtain ⟨W,p,n,iso,e⟩ := (P).roof f
  have r : ∀ i, ∃ q : Mor (X.rep i) (W.rep i),
      (p i).Regular → p i ≫ₐ q ≫ₐ p i = p i := by
    intro i
    by_cases hr : (p i).Regular
    · exact ⟨hr.choose, fun _ => hr.choose_spec⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose q hq using r
  have k : (P).map X W q ≫ₐ (P).map W X p = aid X := by
    apply iso.epic.cancel.mp
    rw [Mor.seq_aid, ← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (P).map_congr_ae _ _ (h.mono fun i hi => hq i (hi _))
  refine ⟨fun i => q i ≫ₐ n i, ?_⟩
  rw [(P).map_seq X W Y q n, ← e, ← Mor.seq_assoc, k, Mor.aid_seq]


variable (F : Flash A b B)

abbrev Batch := ∀ i, AF.Pairs (F.E i) (F.E i)

abbrev Beam (X Y : (P).cat) :=
  ∀ i, Mor (F.E i (X.rep i)) (F.E i (Y.rep i))

def fire {X Y} (f : F.Beam X Y) : Mor (F.left X) (F.left Y) :=
  (fl b B).map ((N).map (F.loft X) (F.loft Y) f)

private theorem fire_seq {X Y Z} (f : F.Beam X Y) (g : F.Beam Y Z) :
    F.fire (X := X) (Y := Z) (fun i => f i ≫ₐ g i) = F.fire f ≫ₐ F.fire g := by
  unfold fire
  exact (congrArg _ ((N).map_seq (F.loft X) (F.loft Y) (F.loft Z) f g)).trans ((fl b B).map_seq _ _)

private theorem fire_add {X Y} (f g : F.Beam X Y) :
    F.fire (X := X) (Y := Y) (fun i => f i + g i) = F.fire f + F.fire g := by
  unfold fire
  exact (congrArg _ ((N).map_add (F.loft X) (F.loft Y) f g)).trans ((fl b B).map_add _ _)

def stack (h : Clear U A) (p : F.Batch) : AF.Pairs F.left F.left where
  rel {X Y} a b := ∃ f g : F.Beam X Y, (∀ᶠ i in U.f, (p i).rel (f i) (g i)) ∧
    F.fire f = a ∧ F.fire g = b
  map {X Y} f := by
    obtain ⟨g,rfl⟩ := clear h f
    have a := congrArg (fl b B).map (F.loft_map X Y g)
    refine ⟨_,_,?_,a.symm,a.symm⟩
    exact .of_forall fun i => (p i).map _
  seq := by
    rintro X Y Z _ _ _ _ ⟨f,g,h,rfl,rfl⟩ ⟨a,c,k,rfl,rfl⟩
    exact ⟨_,_, (h.and k).mono (fun i m => (p i).seq m.1 m.2), F.fire_seq .., F.fire_seq ..⟩
  add := by
    rintro X Y _ _ _ _ ⟨f,g,h,rfl,rfl⟩ ⟨a,c,k,rfl,rfl⟩
    exact ⟨_,_, (h.and k).mono (fun i m => (p i).add m.1 m.2), F.fire_add .., F.fire_add ..⟩
  rank := by
    rintro X Y _ _ ⟨f,g,h,rfl,rfl⟩
    refine ((fl_scales b B).rk_eq _).trans (Eq.trans ?_ ((fl_scales b B).rk_eq _).symm)
    have t := U.ranked_transfers (fun i => (Heart.step (b.over i) B).C)
    exact tendsto_nhds_unique_of_eventuallyEq (t.rk (F.loft X) (F.loft Y) f)
      (t.rk (F.loft X) (F.loft Y) g) (h.mono fun i m => (p i).rank m)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
