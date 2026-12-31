module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Split
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dyed
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Running
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp

/-! # Authentic splitting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Split

set_option autoImplicit false

open Supply PIT
open scoped Ac Topology

variable {I : Type} {M : Machine I}
variable {s : Station I} {p : Lamps M}
  {a : Batch M.N} {r : Receipts M a} {m : Stamping a} {x : Qty}

lemma transfer (P : ∀ i, Tokens → Marker → Slip M i → Prop)
    (h : ∀ A k u, Select s r m A k u → ∀ᶠ i in s.U.f, P i (A i) (k i) (u i)) :
    ∀ᶠ i in s.U.f, ∀ j, P i (a.words i j) (m i j) (r i j) := by
  let (i : I) : Nonempty (Slip M i) := ⟨Slip.penny M i ∅⟩
  refine Picks.transfer (fun i j => (a.words i j, m i j, r i j))
    (fun i t => P i t.1 t.2.1 t.2.2) ?_
  intro t g
  apply h
  filter_upwards [g] with i ⟨j,e⟩
  exact ⟨j, by rw [←e]; exact ⟨rfl,rfl,rfl⟩⟩

lemma intact (valid : Receipts.Valid s.U r) :
    ∃ t : Receipts M a, Receipts.Valid s.U t ∧ Intact t := by
  classical
  refine ⟨fun i j => if (a.words i j).Plain then Slip.penny M i (a.words i j) else r i j, ?_, ?_⟩
  · filter_upwards [valid] with i v j
    split
    · exact Slip.penny_valid ‹_›
    · exact v j
  · intro i j pl
    dsimp only
    rw [ite_eq_left pl]
    exact ⟨rfl, heq_of_eq (Slip.penny_map _)⟩

lemma Select.mark {A k u} (g : Select s r m A k u) (valid : Receipts.Valid s.U r)
    (stamp : Floats s x m) (adj : s.Adjusted) :
    Mark s x A k ∧ RoleSpare s.U A ∧ Auth s A u := by
  have h := stamp.roll adj A k (g.mono fun _ ⟨j,e,w,_⟩ => ⟨j, Prod.ext e.symm w.symm⟩)
  refine ⟨h.1,h.2,?_⟩
  filter_upwards [g, valid] with i ⟨j,e,w,d⟩ v
  rw [d,e]; exact v j

private lemma damage {B} (an : Anchor s p B)
    (valid : Receipts.Valid s.U r) (stamp : Floats s x m)
    {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ i in s.U.f, ∀ j,
      (p i).damage ((r i j).map (a.words i j)) ≤ δ * (s.s i).unit (m i j) := by
  apply transfer (fun i A k u => (p i).damage (u.map A) ≤ δ * (s.s i).unit k)
  intro A k u pick
  obtain ⟨mark,sp,auth⟩ := pick.mark valid stamp an.toAdjusted
  obtain ⟨l,b⟩ := mark.fee an sp auth
  have t : Tendsto (fun i => (p i).damage ((u i).map (A i)) / s.unit k i) s.U.f (𝓝 0) := by
    simp only [Lamp.damage, add_div]
    rw [← add_zero (0 : ℝ)]
    exact Tendsto.add l b
  filter_upwards [t.eventually (ge_mem_nhds dp)] with i h
  exact (div_le_iff₀ ((s.s i).unit_pos _)).mp h

private abbrev bp (r : Receipts M a) (i) :=
  Chest.bp (B := M.bench i) (battery r i) (aux a i)

private lemma carry (P : PIT.Plate p) (r : Receipts M a) (i) :
    charge p r P i = (bp r i).carry (p i) (fun j => P.cut i (r i j).root) := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [charge, Chest.carry, Cable.cut_le, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  rfl

private structure Deploy (p : Lamps M) (r : Receipts M a)
    (i : I) (f : (M.bench i).Arr (roots r i) (M.value a i)) : Prop where
  diagonal (j) :
    (M.bench i).F.map (incl r i j) ≫ₐ f =
      (M.bench i).A.wr ((r i j).map (a.words i j)) (aux a i j) ≫ₐ
        (M.bench i).F.map (M.orient i ((a i).term j) ≫ₐ M.into i (a i) j)
  push (P : PIT.Plate p) :
    ((p i).eye.map f).push (charge p r P i) = P.claim r i
  damage :
    (p i).damage f =
      ∑ j, (p i).damage ((r i j).map (a.words i j)) * (M.bench i).rank (aux a i j)

private lemma deploy (p : Lamps M) (r : Receipts M a)
    (i : I) (l : (p i).Full)
    (e : ∀ j, deg (a.words i j) = ((a i).term j).g) :
    ∃ f, Deploy p r i f := by
  let d : Dial M i (a i) (a.words i) (aux a i) :=
    ⟨.refl _, fun j => ⟨e j, .refl _⟩⟩
  let c : Chest (M.bench i) (fun j => M.V i (a.words i j)) (aux a i) (M.value a i) :=
    ⟨d.cable⟩
  let g := fun j => (r i j).map (a.words i j)
  refine ⟨(bp r i).broadcast c g, ?_, ?_, (bp r i).damage_broadcast c l g⟩
  · intro j
    rw [M.orient_posture _ (e j)]
    exact (bp r i).diagonal_broadcast c g j
  · intro P
    rw [carry, ((bp r i).signal_broadcast c _ g).push l]
    exact d.cord_cut l.bright P (r i)

/-- Year cost of a charged root array. -/
lemma fee (r : Receipts M a) (P Q : PIT.Plate p)
    (i) (l : (p i).Full) :
    (p i).ν ((charge p r P i).defect (charge p r Q i)) =
      ∑ j, (p i).ν ((P.cut i (r i j).root).defect (Q.cut i (r i j).root)) *
        (M.bench i).rank (aux a i j) := by
  rw [carry,carry]
  exact (bp r i).gap l _ _

private lemma damage_zero {B} (an : Anchor s p B)
    (valid : Receipts.Valid s.U r) (stamp : Floats s x m) (f : Move r)
    (d : ∀ᶠ i in s.U.f, Deploy p r i (f i)) :
    Tendsto (fun i => (p i).damage (f i)) s.U.f (𝓝 0) := by
  obtain ⟨c, bound⟩ := stamp.bound
  obtain ⟨b,b0,big⟩ := exists_gt (max c (0:ℝ)) |>.imp fun _ z =>
    And.intro (lt_of_le_of_lt (le_max_right ..) z)
      (lt_of_le_of_lt (le_max_left ..) z)
  refine tendsto_order.mpr
    ⟨fun _ h => .of_forall fun i => lt_of_lt_of_le h ((p i).damage_nonneg _), ?_⟩
  intro ε ep
  let δ := ε / b
  have dp : 0 < δ := div_pos ep b0
  filter_upwards [d, bound, damage an valid stamp dp] with i di cost est
  rw [di.damage]
  calc
    _ ≤ δ * Stamping.mass s m i := by
      rw [Stamping.mass, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_comm ((M.bench i).rank _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (est j) ((M.bench i).rank_nonneg _)
    _ < δ * b := mul_lt_mul_of_pos_left (cost.trans_lt big) dp
    _ = ε := div_mul_cancel₀ ε b0.ne'

variable [Serre.Available.{0}]

theorem vouches {B} (an : Anchor s p B) (sw : Swarm s x a)
    (exist : ∃ r : Receipts M a, Receipts.Valid s.U r) :
    Vouches s p x a where
  marking := sw.floats
  intact := intact exist.choose_spec
  selectors r m _ _ _ valid stamp pick := by
    obtain ⟨mark,sp,auth⟩ := pick.mark valid stamp an.toAdjusted
    have c := auth.credit mark.allowed sp
    exact ⟨(auth.root an.toAdjusted mark sp).1, auth.fits mark, c, an.clears _ c⟩
  imports r valid := by
    obtain ⟨_,_,e⟩ := sw.width
    have ex := e.mono (fun i hi => deploy p r i (an.full i) (fun j => (hi j).1))
    obtain ⟨f,d⟩ := s.U.eventually_exists.mp ex
    obtain ⟨m,stamp⟩ := sw.floats
    have tiny := damage_zero an valid stamp f d
    refine ⟨f, d.mono fun _ w => w.diagonal, ?_, ?_⟩
    · rw [active, Mor.isIso_iff, Fog.map_monic_iff, Fog.map_epic_iff, haze.cost_eq, haze.cost_eq]
      exact ⟨squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).ker_le_damage _) tiny,
        squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).coker_le_damage _) tiny⟩
    · intro P
      rw [active, ← Fuse.cut_push]
      exact (air s p).cut_congr (d.mono fun _ w => w.push _)

omit [Serre.Available] in
lemma charge_width (r : Receipts M a) (P Q : PIT.Plate p)
    (i) (l : (p i).Full)
    (e : ∀ j, Q.cut i (r i j).root = ((p i).τ.app _).push (P.cut i (r i j).root)) :
    charge p r Q i = ((p i).τ.app _).push (charge p r P i) := by
  rw [carry, carry]
  simp only [e]
  exact (((bp r i).compatible l.wr).push l _).symm

end Split
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
