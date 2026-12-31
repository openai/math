module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBound
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Running
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Bare fluency

In the bare viewer (depth zero) the plates are top and bottom.
The duplex rates rules are automatic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

namespace Bare

theorem heading (F : Face) : (bareHead F).Valid F where
  finite := inferInstance
  zero := trivial
  add _ _ := trivial
  label_add _ _ _ _ := rfl
  surj z := by
    let x (i : Col) := if h : i ∈ F then z ⟨i,h⟩ else 0
    exact ⟨x,0,fun _ h => dite_eq_right h, funext fun i => dite_eq_left i.property⟩
  live_of_pos {x _} supp pos := by
    have p (i) (h : i ∈ F) : 0 < x i := Rat.cast_pos (K:=ℝ) |>.mp (pos ⟨i,h⟩)
    refine ⟨supp,fun i => ?_,?_⟩
    · by_cases h : i ∈ F
      · exact (p i h).le
      · exact (supp i h).ge
    · intro r h
      obtain ⟨⟨_,k⟩,u,rfl⟩ := Finset.mem_image.mp h
      exact ⟨k,p _ u⟩
  live_add hx hy := white_more hx hy.supports hy.nonneg
  bright h := ⟨h,trivial⟩

end Bare

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

theorem Ble.cheap {m} {X : ∀ i, (p i).C} {U V : ∀ i, Sb (X i)}
    (le : ∀ i, U i ≤ V i) : Ble s p m U V := by
  change Tendsto (fun i => (p i).gap (U i) (V i) / s.unit m i) _ _
  exact tendsto_const_nhds.congr fun i => by rw [(p i).gap_low (le i), zero_div]

theorem OrdLE.cheap {x} {P Q : Plate p}
    (le : ∀ i A, P.cut i A ≤ Q.cut i A) : OrdLE s x P Q :=
  fun _ _ _ => .cheap (fun i => le i _)

namespace Bare.Dock

theorem push (h : Bare.Dock s p) (P : Plate p) : P.push p.τ = ⊥ := by
  funext i A
  change ((p i).τ.app _).push _ = ⊥
  rw [h.depth,Mor.zero_push]

variable {v : Viewer M} (h : Bare.Dock s v.lamp)
include h

theorem lo (a : Idle) : (bareOffice s.F v).duo.lo a = ⊥ :=
  h.push _

theorem free (a : Idle) (b : Bool) (i A) :
    (v.lamp i).Free (((bareOffice s.F v).duo.cut a b).cut i A) := by
  have l := h.aboard.full i
  obtain ⟨w⟩ := l.runs
  cases b
  · exact .top l.rich w
  · change (v.lamp i).Free (((bareOffice s.F v).duo.lo _).cut _ _)
    rw [h.lo]
    exact .bot l.rich w

theorem true_cut (a : Idle) (i A) :
    ((bareOffice s.F v).duo.cut a true).cut i A = ⊥ :=
  congrArg (fun P => P.cut i A) (h.lo a)

theorem blend (x y : Qty) (a b : Idle) (c k : Bool) :
    OrdBlend s x y ((bareOffice s.F v).duo.cut a c) ((bareOffice s.F v).duo.cut b k)
      ((bareOffice s.F v).duo.cut (a+b) (c || k)) := by
  intro A B _ _ _ _ _
  apply Ble.cheap
  intro i
  have l := h.aboard.full i
  obtain ⟨w⟩ := l.runs
  dsimp only [Plate.product]
  cases k
  · cases c
    · exact le_top
    · rw [h.true_cut]
      obtain ⟨_,_,e⟩ := Lamp.Free.rectangle_def l.rich
        (⊥ : (v.lamp i).Cut (M.V i (A i))) (((bareOffice s.F v).duo.cut b false).cut i (B i))
      erw [e,l.bright.wr_bot,Mor.push_bot,Mor.push_bot]
      exact bot_le
  · erw [h.true_cut, ← Mor.range_zero ((v.lamp i).eval (M.V i (B i))),
      Lamp.Free.rectangle_range l.rich w (h.free a c i (A i)),Active.wl_zero,
      Mor.zero_push,Mor.push_bot]
    exact bot_le

theorem bounded (x : Qty) (a : Idle) : (bareOffice s.F v).duo.Bounded s x a := by
  obtain ⟨r,e⟩ := h.aboard.cost_bound x
  intro A m u
  refine ⟨r,(e A m u.toMark).mono fun i t => ?_⟩
  rw [h.lo]
  change (v.lamp i).gap (⊤ : (v.lamp i).Cut (M.V i (A i))) ⊥ / _ ≤ _
  rw [Lamp.gap_bot,Lamp.ν_top_sb]
  exact t

theorem sales : (bareOffice s.F v).duo.Sales s (bareHead s.F) := by
  intro y b u k
  change s.F.White y at u
  exact ⟨fun _ _ hx => white_more hx u.supports u.nonneg,
    fun _ c _ _ _ => .of_forall fun _ => h.free _ c _ _,
    fun _ c => h.blend _ _ _ _ c k⟩

theorem fluent : (bareOffice s.F v).Fluent s (bareHead s.F) where
  aboard := h.aboard
  heading := heading _
  regular := {
    white := id
    zone := id
    low _ := .cheap fun _ _ => le_top
    anti _ _ _ _ := .cheap fun _ _ => le_rfl
    kill _ := .cheap fun _ _ => le_rfl
    bounded _ := h.bounded _ _
    stretch := by
      intro x a _ y u _
      refine ⟨u, ?_⟩
      intro c
      cases c
      · exact .top
      · change Squeeze s x y ((bareOffice s.F v).duo.lo a) _
        rw [h.lo]
        exact .bot
    sales := h.sales
  }

end Bare.Dock

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
