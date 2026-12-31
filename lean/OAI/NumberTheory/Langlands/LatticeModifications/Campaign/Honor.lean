module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant

/-!
# A proper statute: cofinal settlement, sticker algebra, voice pricing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall AG

universe u v
open _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type u} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {O : Layer Q} {M : Farm O}
  {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

namespace Statute

variable {patch : Plaques (l.roster B).JAll (l.setting B).D} {s : Statute M C patch}

def flat (s : Statute M C patch) (H : ℝ) : VDivR M.param :=
  (H / s.depth) • VDivR.scalar _

lemma flat_cl (s : Statute M C patch) (H : ℝ) :
    M.cl (s.flat H) = 0 := by rw [flat,map_smul,M.cl_scalar,smul_zero]

namespace Proper

open LinearAlgebra.Langlands

variable (h : s.Proper) (d e : VDivR M.param)
include h

lemma cushion (L : EPicR M.special.gd) :
    ∃ J ∈ M.special.gd.weak, J - L ∈ M.special.gd.weak := by
  obtain ⟨J,hJ⟩ := h.positive
  obtain ⟨t,tp,big⟩ := PointedCone.mem_algInterior.mp hJ (-L)
  exact ⟨_, GD.positive_weak (M.special.gd.positive.smul_mem tp hJ),
    by rw [sub_eq_add_neg]; exact big⟩

lemma post_zero : s.post 0 = 0 := by
  funext z x
  obtain ⟨t,ht⟩ := h.touch z x
  simp [ht]

lemma post_add (z x) : s.post (d+e) z x = s.post d z x + s.post e z x := by
  obtain ⟨t,ht⟩ := h.touch z x
  simp [ht,mul_add]

lemma post_smul (m : ℝ) (z x) : s.post (m • d) z x = m * s.post d z x := by
  obtain ⟨t,ht⟩ := h.touch z x
  simp [ht,mul_left_comm]


lemma post_scalar (z x) : s.post (VDivR.scalar _) z x = s.depth := by
  obtain ⟨t,ht⟩ := h.touch z x
  rw [ht,t.eval_scalar,mul_one]

lemma post_nonneg (hd : d.Effective) (z x) : 0 ≤ s.post d z x := by
  obtain ⟨t,ht⟩ := h.touch z x
  rw [ht]
  exact mul_nonneg h.depth_pos.le (t.eval_nonneg hd)

lemma post_flat (m : ℝ) : s.post (s.flat m) = fun _ _ => m := by
  funext z x
  rw [flat,h.post_smul,h.post_scalar,div_mul_cancel₀ _ h.depth_pos.ne']

lemma shave_post (m : ℝ) : shave (s.post d) m = s.post (d + s.flat (-m)) := by
  funext z x
  rw [h.post_add,h.post_flat]
  exact sub_eq_add_neg ..

lemma cap : Capped (s.post d).atD :=
  let ⟨_,hr⟩ := h.regular d
  let ⟨_,hb⟩ := hr.bounded
  ⟨_,fun _ _ => (abs_le.mp (hb ..)).2⟩

end Proper
end Statute

variable {s : Statute M C}
  {r : Station I l y} {a : Badges} {v : Viewport U}
  {P : Surface (U.Sky (r.poses a)) A}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots}
  {L : EPicR M.special.gd} {N : Layout l y a.slots}

local notation "Wd" => s.ward r U a w hv L
local notation "In" => r.Inlet U a (w.side hv)
local notation "Ab" => r.Abroad U a
local notation "Owl" => w.roll r a hv C (ordinary l B)
local notation "Portion" => fun state => w.wharf r a hv rfl C (ordinary l B) state N v P


namespace Statute
namespace Proper

variable (h : s.Proper) (d : VDivR M.param)
include h

lemma air {Z : Finset ℕ} {v : I → Venue l y} {w : Watcher v Q}
    {hv : w.view.Views Z} : Airworthy (S := fun i => (v i).Pose Z)
    (fun x => s.raw w hv d x.1 x.2) :=
  let ⟨_,hr⟩ := h.regular d
  let ⟨_,hb⟩ := hr.bounded
  ⟨_,fun _ => hb ..⟩


lemma fee_tends (x : U.Sky (r.poses a)) :
    Tendsto (fun y : Σ i, r.poses a i => s.raw w hv d y.1 y.2) x.f (𝓝 ((Wd).fee d x)) :=
  (h.air d).tendsto x

lemma ready {D} (open_ : IsOpen D) : (Wd).Ready D where
  honest := h.honest
  depth_pos := h.depth_pos
  nonneg := (r.s0.sigma_pos _).le
  soft d := (h.air d).soft open_
  add _ _ _ _ := tendsto_nhds_unique (h.fee_tends ..)
    (((h.fee_tends ..).add (h.fee_tends ..)).congr' (.of_forall fun _ => (h.post_add ..).symm))
  smul t _ _ _ := tendsto_nhds_unique (h.fee_tends ..)
    (((h.fee_tends ..).const_mul t).congr' (.of_forall fun _ => (h.post_smul ..).symm))
  scalar _ _ := tendsto_nhds_unique (h.fee_tends ..)
    (tendsto_const_nhds.congr' (.of_forall fun _ => (h.post_scalar ..).symm))
  effective hd _ _ := ge_of_tendsto (h.fee_tends ..) (.of_forall fun _ => h.post_nonneg _ hd ..)

end Proper
end Statute

lemma ordinary_country (state : Sounding) :
    (Owl state).country U = state.dom (w.side hv) r U a := by
  ext x
  rw [Registry.country,mem_iUnion,state.mem_dom]
  refine exists_congr fun n => ?_
  have : (Owl state).field n =
      {y | r.Allows a n y.1 y.2 ∧ state.Tested (w.side hv) n y.2} := by
    ext y
    exact ⟨fun ⟨_,_,ha,hb,_⟩ => ⟨ha,hb⟩, fun ⟨ha,hb⟩ =>
      ⟨_,_,ha,hb,mem_univ _,rfl,rfl⟩⟩
  rw [this]

lemma owl_in : (Owl .ord).country U = In := ordinary_country ..
lemma owl_ab : (Owl .deep).country U = Ab := ordinary_country ..

namespace Statute.Proper
variable (h : s.Proper)
include h

omit [Ranked A] [Lowers A] [OrderBot A] in
lemma deal (state : Sounding) (d) (x) :
    (Owl state).Strikes P x (s.post d).atD ↔
      P.Covers x (state.dom (w.side hv) r U a) ((Wd).fee d) := by
  rw [← ordinary_country (C := C)]
  apply Registry.strikes_voice (h.air d)
  intro _ _ _ _ _ p
  obtain ⟨_,_,_,(rfl : _ = _),rfl⟩ := p
  rfl


lemma bid_eq (state : Sounding)
    (rich : P.Rich (state.dom (w.side hv) r U a)) (d) :
    (Owl state).bid P (s.post d).atD = (Wd).tab P (state.dom (w.side hv) r U a) d := by
  have r' : P.Rich ((Owl state).country U) := by rwa [ordinary_country]
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [Registry.bid_le r' (h.cap _),h.deal (L := L), Ward.tab]
  exact (rich.forms ((h.ready (state.isOpen_dom ..)).soft d)).le_iff.symm

lemma bid_in (rich : P.Rich In) (d) :
    (Owl .ord).bid P (s.post d).atD = (Wd).tab P In d :=
  h.bid_eq .ord rich d

end Statute.Proper
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
