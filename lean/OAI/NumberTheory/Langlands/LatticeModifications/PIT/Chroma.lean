module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Eclipse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Coin insertions through horizontal stamping
Chroma is a variant of Gild with a fixed coin. Whiskerings follow Pier.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT
open Supply
open scoped Ac
variable {I D ι : Type} {M : Machine I}
namespace Libration

open CategoryTheory.Langlands

variable {i : I} {p q : Pkt (M.N i) Grade}
 {f : Mat (M.R i) (M.bench i).A p q} {Y : Tokens}

def Chroma (g : EntryCoin M i Y) (f : Mat (M.R i) (M.bench i).A p q) : Prop :=
  ∃ (A B : p.idx → Tokens) (X : p.idx → M.N i)
    (l : Dial M i p A X) (r : Dial M i q B X),
    l.Ink r (fun _ => g) f

variable {g : EntryCoin M i Y}

theorem Chroma.wr (h : Chroma g f) (t : Pkt (M.N i) Grade)
    (ht : ∀ x, deg (word (t.term x)) = (t.term x).g)
    (d : Disjoint (fuel M i t) (fuel M i p ∪ fuel M i q)) : Chroma g (f.wr t) := by
  obtain ⟨A, B, X, a, b, h⟩ := h
  have ea (j k) := (deg_union (d.symm.mono
    ((a.in_fuel j).trans Finset.subset_union_left) (term_fuel _ k))).symm
  have eb (j k) := (deg_union (d.symm.mono
    ((b.in_fuel j).trans Finset.subset_union_right) (term_fuel _ k))).symm
  exact ⟨fun jk => A jk.1 ∪ word (t.term jk.2), fun jk => B jk.1 ∪ word (t.term jk.2),
    _, _, _, h.wr (Dial.basic ht) ea eb⟩

theorem Chroma.wl (h : Chroma g f) (t : Pkt (M.N i) Grade)
    (ht : ∀ x, deg (word (t.term x)) = (t.term x).g)
    (d : Disjoint (fuel M i t) (fuel M i p ∪ fuel M i q)) : Chroma g (f.wl t) := by
  obtain ⟨A, B, X, a, b, h⟩ := h
  have ea (j k) := (deg_union (d.mono (term_fuel _ j)
    ((a.in_fuel k).trans Finset.subset_union_left))).symm
  have eb (j k) := (deg_union (d.mono (term_fuel _ j)
    ((b.in_fuel k).trans Finset.subset_union_right))).symm
  exact ⟨fun jk => word (t.term jk.1) ∪ A jk.2, fun jk => word (t.term jk.1) ∪ B jk.2,
    _, _, _, h.wl (Dial.basic ht) ea eb⟩

def grainDial (c : Grain M.N) (i) :
    Dial M i (c.box i) (fun _ : (c.box i).idx => c.w i) (fun _ => c.aux i) :=
  ⟨.refl _, fun _ => ⟨rfl, .refl _⟩⟩

private theorem payload_sow {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F) (X V : N)
    (g : Mor (F (tUnit _)) (F V)) :
    F.map (aid X) ≫ₐ Payload.carry A g X ≫ₐ F.map ((V ◁ₐ aid X) ≫ₐ (tBraid V X).hom) =
    F.map (tRUnit X).inv ≫ₐ A.wl X g := by
  simp [Active.wl, Payload.carry]
  have e : (tLUnit X).inv = (tRUnit X).inv ≫ₐ (tBraid X (tUnit _)).hom := by
    nth_rw 1 [← Mor.aid_seq ((tLUnit X).inv), ← (tRUnit X).inv_hom]
    rw [← tBraid_tLUnit]
    simp
  rw [e, AF.map_seq, Mor.seq_assoc, tBraid_inv]

theorem Chroma.sow (c : Grain M.N) (x : Aglet I) (g : Coins M x.w)
    (d : Disjoint (c.w i) (x.w i)) :
    Chroma (p := c.box i) (q := (c.plus x).box i) (g i)
    (fun _ _ => (PIT.sow g c (c.ag + x)).val i) := by
  refine ⟨_, _, _, grainDial c i, grainDial (c.plus x) i, fun _ => ⟨(deg_union d).symm, ?_⟩,
     fun h => False.elim (h rfl)⟩
  change (Car.mk ((M.bench i).F.map (aid _) ≫ₐ
    Payload.carry _ (g i) _ ≫ₐ (M.bench i).F.map ((_ ◁ₐ aid _) ≫ₐ _))).regrade _ =
    (seedCar M i (g i) _).adjust _
  rw [Car.adjust, dite_eq_left]
  congr 2
  exact payload_sow _ _ _ _
  change _ = deg (c.w i ∪ x.w i) - deg (c.w i)
  rw [deg_union d, add_sub_cancel_left]

end Libration

theorem Turnip.Sown.chroma {H : Hedge M} {T : Turnip M}
    {a b} {f : Shoot M a b} (s : T.Sown H f) :
    a.width = b.width ∧ weight M a.box = weight M b.box ∧
    ∃ (x : Aglet I) (g : Coins M x.w), T.Nice H x g ∧
    ∀ᶠi in H.st.U.f, Libration.Chroma (p := a.box i) (q := b.box i) (g i) (fun _ _ => f.val i) := by
  cases s with
  | intro x g d n k e =>
    refine ⟨?_, rfl, x, g, n, ?_⟩
    · change _ = a.width + x.width
      rw [n.blank, add_zero]
    · filter_upwards [k, e] with i d e
      rw [e]
      exact .sow _ _ _ d

namespace Playbill
theorem horizontal_chroma [AddCommGroup D] {B : Playbill M D ι}
    (s : B.Setup) (valid : B.edict.head.Valid B.edict.st.F) {T : Turnip M}
    {a b} (f : B.grove.edge a b) (u : T.Sown B.grove.hedge f.shoot)
    (d : D) (p : B.edict.Packet) (ha : B.roll.live (a, d) p) (k : ∀ i, M.Mask i) :
    Libration.Phase B.edict.st B.stamp.mark (B.plate (a, d) p.val) (B.plate (b, d) p.val) ∧
    ∃ (x : Aglet I) (g : Coins M x.w), T.Nice B.grove.hedge x g ∧
    ∀ᶠi in B.edict.st.U.f, Libration.Chroma (g i) ((B.edgeMX (.horizontal f d) p).val i (k i)) := by
  obtain ⟨w, r, x, g, n, ink⟩ := u.chroma
  refine ⟨horizontal_phase s valid f w (by rw [rank, rank, r]) d p ha, x, g, n, ?_⟩
  rw [s.station] at ink
  have fr (x : B.seeds.Obj) : Fresh B.edict.st.U (B.grove.sheet x).box B.stamp.batch := by
    rw [Fresh, Stamp.use]
    exact (s.context x).before.disjoint
  have out (x : B.seeds.Obj) := (s.context x).fresh (s.use x p)
  have tm : Marked B.edict.st B.stamp.mark (B.stamp.sheet D) := s.stamp.1.marked
  have q : B.edict.loom.OK _ := p.ok
  filter_upwards [fr (a, d), fr (b, d), out (a, d), out (b, d), tm.clean, q.clean, ink]
    with i f1 f2 o1 o2 c c' g
  exact (g.wl _ c (Finset.disjoint_union_right.mpr ⟨f1.symm, f2.symm⟩ )).wr _
    c' (Finset.disjoint_union_right.mpr ⟨o1.symm, o2.symm⟩)

end Playbill
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
