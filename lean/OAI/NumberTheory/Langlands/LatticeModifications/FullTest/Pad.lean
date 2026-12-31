module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.GildOps
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Pulse foils, fresh early tokens and fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open CategoryTheory.Langlands

open PIT Supply Filter

variable {I : Type} {M : Machine I}

/-! ### New vacuum arrow -/

section

open scoped Ac

private theorem swing {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
    {V} (v : Mor (F (tUnit N)) (F V)) :
    Payload.carry A v (tUnit _) ≫ₐ F.map (tBraid _ _).hom =
      v ≫ₐ F.map (tLUnit _).inv := by
  apply (F.iso (tLUnit V)).hom_isIso.cancel_right.mp
  change _ ≫ₐ F.map (tLUnit _).hom = _ ≫ₐ F.map (tLUnit _).hom
  rw [Payload.carry, tLUnit_tUnit, Mor.seq_assoc, ← F.map_seq (tBraid _ _).hom,
    tBraid_tLUnit, Mor.seq_assoc, A.wr_unit, ← Mor.seq_assoc, ← F.map_seq]
  rw [Mor.seq_assoc v, ← F.map_seq]
  simp

variable {Y : I → Tokens} (g : Pulse M Y) (i : I) (j : M.Mask i)

private def emptyDial (M : Machine I) (i : I) :
    Dial M i (Batch.unit _ i) (fun _ : Unit => ∅) (fun _ => tUnit _) :=
  ⟨Equiv.refl _,fun _ => ⟨by change deg ∅ = 0; simp,.refl _⟩⟩

private def textDial (M : Machine I) (i : I) (Y) :
    Dial M i (Batch.text M Y i) (fun _ : Unit => Y i) (fun _ => tUnit _) :=
  ⟨Equiv.refl _,fun _ => ⟨rfl,.refl _⟩⟩

private theorem shot_ink :
    (emptyDial M i).Ink (textDial M i Y) (fun _ => g i j) ((Pulse.shot g).val i j) := by
  refine ⟨fun _ => ⟨by simp,?_⟩,fun n => (n (Subsingleton.elim ..)).elim⟩
  unfold Posture.write Mat.at MX.val Pulse.shot
  congr 1
  unfold Posture.writeCar Pulse.car
  congr 1
  let F := (M.bench i).F
  change F.map (aid (tUnit _)) ≫ₐ Payload.carry (M.bench i).A (g i j) (tUnit _) ≫ₐ
    F.map ((M.V i (Y i) ◁ₐ aid (tUnit _)) ≫ₐ (tBraid _ _).hom) = _
  simp
  exact swing _ _

end

variable {U : UFrame I} {Y : I → Tokens}

def Ore (U : UFrame I) (g : Pulse M Y) :=
  ∀ᶠ i in U.f, ∀ j, PIT.Mint M i _ (g i j)

theorem Ore.foil {g : Pulse M Y} (h : Ore U g) (n : ∀ᶠ i in U.f, 0 ≤ (Y i).width) :
    Foil U (Pulse.shot g) :=
  (h.and n).mono fun i a j => GildUp.ofInk (fun _ => a.2) (fun _ => a.1 j) (shot_ink g i j)

/-- A fresh pulse in a bank. -/
theorem ore (s : ∀ i, Spigot.Supply (M.bench i).rank) {r : Region M}
    (h : BankZone U r) (Y) :
    ∃ g : Pulse M Y, Ore U g ∧ (Pulse.shot g).Uses U r := by
  let g : Pulse M Y := fun i _ => Classical.epsilon fun v =>
    PIT.Mint M i (Y i) v ∧ (M.bench i).s.Supports (r i) v
  have t : ∀ᶠ i in U.f, ∀ j, PIT.Mint M i _ (g i j) ∧ (M.bench i).s.Supports (r i) (g i j) :=
    h.mono fun i a _ => Classical.epsilon_spec (mint_bank (s i) a _)
  exact ⟨g, t.mono (fun _ a j => (a j).1),
    t.mono fun i a j => (shot_ink g i j).supports (fun _ => (a j).2)⟩

/-- Find a sub-bank avoiding a finite family of arrows. -/
theorem subbank {r : Region M} (h : BankZone U r) {J : Type*} [Finite J]
    {p q : J → Batch M.N} (f : ∀ j : J, MX M (p j) (q j)) :
    ∃ b z : Region M, BankZone U b ∧ b ≤ r ∧
      (∀ᶠ i in U.f, Disjoint (b i) (z i)) ∧ ∀ j, (f j).Uses U z := by
  let := Fintype.ofFinite J
  choose w t k using fun j => MX.tiny (U := U) (f j)
  let z := Finset.univ.sup w
  refine ⟨fun i => r i \ z i,z,h.mono (fun i a => a.sdiff ?_),fun _ => sdiff_le,
    .of_forall fun i => by dsimp; rw [sdiff_eq]; exact disjoint_compl_left.mono_left inf_le_right,
    fun j => (k j).mono (.of_forall
      (Finset.le_sup (f := w) (Finset.mem_univ j)))⟩
  refine Finset.sup_induction (p := fun z : Region M => (M.bench i).S.Tiny (z i))
    (Store.tiny_bot _) (fun _ h _ => Store.tiny_sup _ h) (fun j _ => t j i)

/-! ### Opening lane: fresh at the back -/

variable {F : Face} {l : I → Lane} {y : I → Qty}

/-- Like `Opening.signedAmmo`, with a varying request. -/
theorem earliest {K r A} (h : Opening U K F l) (m : ManyRoles U r)
    (a : RoleSpare U A) (w : Wallet U F l y) :
    ∃ X, Usage U K F r X ∧ ∀ᶠ i in U.f,
      Disjoint (A i) (X i) ∧ (X i).width = y i ∧
      ∀ n : Marker, n.word ⊆ (K i).tokens → (K i).Before (X i) n.word := by
  obtain ⟨_,d,f⟩ := h.fresh m a
  obtain ⟨u,k⟩ := d.ammo w
  refine ⟨_,u,?_⟩
  filter_upwards [h.2,d.role.le,f,k] with i s le dis k
  obtain ⟨t,b,e⟩ := k
  exact ⟨Finset.disjoint_of_subset_right t dis,e,s.before le t b⟩

/-! ### Board-certified fees with wide safety margins -/

open Topology

abbrev Fee (s : Station I) (e : I → Qty) : Prop :=
  Approaches s.U s.F e 0

theorem fee_diff {s : Station I} {x} (h : Approaches s.U s.F y x) :
    Fee s (fun i => y i - x) :=
  ⟨s.F.supports_zero,h.current.mono (fun _ a => a.sub h.supports),
   h.le.mono (fun _ a => sub_nonneg.mpr a),
   (sub_self x) ▸ h.tendsto.sub_const x⟩

variable {s : Station I} {x : Qty} {J : Type*} [Finite J] {e : J → I → Qty}

theorem jumps (a : s.F.supports x) (h : ∀ j, Fee s (e j)) :
    ∃ y : ℕ → Qty, (∀ n, s.F.supports (y n)) ∧ (∀ n, x ≤ y n) ∧
      Tendsto y atTop (𝓝 x) ∧ ∀ n, ∀ᶠ i in s.U.f, ∀ j, x + e j i ≤ y n := by
  obtain ⟨u,-,p,t⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  let z : ℕ → Qty := fun n c => if c ∈ s.F then u n else 0
  refine ⟨fun n => x + z n, fun n => a.add (fun _ k => ite_eq_right k), fun n =>
    le_add_of_nonneg_right (fun _ => ite_nonneg (p n).le le_rfl), ?_,
    fun n => eventually_all.mpr (fun j => ?_)⟩
  · suffices Tendsto z atTop (𝓝 0) by simpa only [add_zero] using this.const_add x
    refine tendsto_pi_nhds.mpr fun c => ?_
    by_cases k : c ∈ s.F
    · simp only [z,ite_eq_left k]
      exact t
    simp only [z,ite_eq_right k]
    exact tendsto_const_nhds
  have w : ∀ᶠ i in s.U.f, ∀ c : s.F, e j i c < u n :=
    eventually_all.mpr fun c => (tendsto_pi_nhds.mp (h j).tendsto _).eventually
      (gt_mem_nhds (p n))
  filter_upwards [w,(h j).current] with i v k
  refine add_le_add le_rfl fun c => ?_
  by_cases d : c ∈ s.F
  · exact (v ⟨c,d⟩).le.trans_eq (ite_eq_left d).symm
  simp [k c d,z,d]

/-- Dominating the deficits on any growing lane. -/
theorem wallet (g : Growing s.U l) (a : s.F.supports x) (h : ∀ j, Fee s (e j)) :
    ∃ y, Approaches s.U s.F y x ∧ Wallet s.U s.F l y ∧
      ∀ j, ∀ᶠ i in s.U.f, x + e j i ≤ y i := by
  obtain ⟨z,u,lz,t,w⟩ := jumps a h
  have : s.U.CI := ⟨_,g⟩
  obtain ⟨k,tk,wk⟩ := s.U.diagonal fun n => (w n).and (g.eventually (u n).aligned)
  have d := wk.mono fun i v => v (k i) le_rfl
  exact ⟨_,⟨a,.of_forall (fun _ => u _),.of_forall (fun _ => lz _),t.comp tk⟩,
    .of_tendsto g (.of_forall (fun _ => u _)) (d.mono fun _ v => v.2) (t.comp tk),
    fun j => d.mono fun _ v => v.1 j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
