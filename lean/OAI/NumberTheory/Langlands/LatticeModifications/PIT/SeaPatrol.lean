module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SeaManifest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Coverage from patrol

A patrol coin of vanishing width is invertible on marked cargo up
to negligible cost in all sea states. Thus coverage follows by
tackle comparison, applied to one-item skiffs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

def Tonnage.marker (s : Station I) (m : I → Marker) : Tonnage I :=
  ⟨s.unit m,fun i => (s.s i).unit_pos _⟩

namespace RigSkiff

open CategoryTheory.Langlands

def solo (M : Machine I) (m : I → Marker) (A : I → Tokens) : RigSkiff M where
  idx _ := .one
  cargo i _ := A i
  ballast _ _ := tUnit _
  mark i _ := m i

variable {A C : I → Tokens} {m : I → Marker} {x : Qty}

set_option backward.isDefEq.respectTransparency.types false in
theorem solo_sum (i) (f : ((solo M m A).idx i) → ℝ) :
    (∑ j, f j * (M.bench i).rank ((solo M m A).ballast i j)) = f () := by
  simp [solo,Fidx.el]

theorem solo_manifest (k : s.Adjusted) (h : Mark s x A m) (sp : RoleSpare s.U C)
    (st : ∀ᶠ i in s.U.f, A i ⊆ C i) :
    (solo M m A).Manifest s (.marker s m) C x where
  bound := by
    refine ⟨1, .of_forall fun i => ?_⟩
    rw [mass,one_mul]
    exact (le_of_eq ((Finset.sum_congr rfl fun _ _ => mul_comm ..).trans (solo_sum i _)))
  spare := sp
  stowed := st.mono fun _ e _ => e
  roll W n g := by
    have e : ∀ᶠ i in s.U.f, A i = W i ∧ m i = n i :=
      g.mono fun _ ⟨_,u⟩ => Prod.mk.inj u
    have sub : ∀ᶠ i in s.U.f, W i ⊆ A i := e.mono fun _ u => u.1.ge
    refine ⟨h.white,h.width.congr_width (e.mono fun _ u => congrArg _ u.1),
      h.allowed.mono sub, ?_, ?_, k.trim _ ((sp.mono st).mono sub)⟩
    · filter_upwards [e,h.marked] with i u b
      rw [← u.1, ← u.2]
      exact b
    · filter_upwards [e,h.gate] with i u b
      rw [← u.2]
      exact b

end RigSkiff

namespace Patrol

open RigSkiff

variable {A B Y : I → Tokens} {g : Coins M Y} {m : I → Marker}
variable {x : Qty} {P : Plate p}

theorem solo (v : Patrol s (RoleSpare s.U) p g) (k : Aboard s p)
    (ha : Mark s x A m) (hb : Mark s x B m)
    (sp : RoleSpare s.U B) (f : Fits s A m Y) (b : ∀ i, A i ∪ Y i = B i)
    (sq : Squeeze s x x P P)
    {u t : ∀ i, Slip M i} (au : Auth s A u) (at_ : Auth s B t) :
    Ble s p m (fun i => P.signed i (B i) (t i))
      (fun i => ((p i).eye.map (put M i (A i) (Y i) (B i) (g i))).push
        (P.signed i (A i) (u i))) := by
  let c := RigSkiff.solo M m B
  let w : Running c := ⟨fun i _ => ⟨A i,Y i,g i⟩⟩
  let a := w.start
  let r : Running a := ⟨fun i _ => u i⟩
  let d : Running c := ⟨fun i _ => t i⟩
  have sub : ∀ᶠ i in s.U.f, A i ⊆ B i := Eventually.of_forall fun i => by
    rw [← b]; exact Finset.subset_union_left
  have ar : r.Valid s := au.mono fun _ h _ => h
  have ad : d.Valid s := at_.mono fun _ h _ => h
  have ra := ar.good (solo_manifest k.toAdjusted ha sp sub) k
  have da := ad.good (solo_manifest k.toAdjusted hb sp (.of_forall fun _ => le_rfl)) k
  have n : w.spar.Natural s B := by
    filter_upwards [f.disj,sub] with i e h
    exact w.square i _ (fun _ => h) (fun _ => le_rfl)
      fun _ => (deg_union e).symm.trans (congrArg deg (b i))
  have l : w.spar.Clear s p (.marker s m) B := by
    intro _ Z st
    have t := v.extended k.toAdjusted ha (sp.mono sub) f (.of_forall b)
      (.of_forall fun _ => le_rfl) st
    refine t.congr fun i => ?_
    dsimp only
    rw [w.damage i (k.full i)]
    apply congrArg₂ (· / ·) _ rfl
    exact (solo_sum (M:=M) (m:=m) (A:=B) i
      (fun j => (p i).damage (w.cost i (Z i) j))).symm
  have h := ra.fills da k.toAdjusted k.full n l sq
  refine Tendsto.congr (fun i => ?_) h
  dsimp only
  rw [d.price i (k.full i),r.price i (k.full i)]
  rw [w.pushes i (k.full i),Chest.gap _ (k.full i),solo_sum]
  change (p i).gap (P.signed i (B i ∪ ∅) (t i))
    (((p i).eye.map (put M i (A i ∪ ∅) _ (B i ∪ ∅) (g i))).push
      (P.signed i (A i ∪ ∅) (u i))) / _ = _
  rw [Finset.union_empty, Finset.union_empty]
  rfl

theorem covered (v : Patrol s (RoleSpare s.U) p g) (k : Aboard s p)
    (a : Allowed s.U s.K s.F Y) (sp : RoleSpare s.U Y)
    (w : Approaches s.U s.F (fun i => (Y i).width) 0)
    (sq : Squeeze s x x P P) :
    Covered s x P g := by
  intro A m h u f B r t ar at_
  have b := h.more f a w (by simpa using h.white) (k.trim _ (u.union sp))
  rw [add_zero] at b
  exact v.solo k h b (u.union sp) f (fun _ => rfl) sq ar at_

end Patrol

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
