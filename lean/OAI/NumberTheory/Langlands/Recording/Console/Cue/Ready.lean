module

public import OAI.NumberTheory.Langlands.Recording.Console.Windup
public import OAI.NumberTheory.Langlands.Recording.Console.Play.Patchbay

/-! Star transport in the workspace. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Cue

open Loom

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {X Y A X' Y' A' W : Room I C}

def Ready (u : Cue X Y A) (m : Motion I C) (ε : ℝ) (a : Plug A W A') : Prop :=
  ∃ (D E : Room I C) (x : Plug X W D) (y : Plug Y W E), (u.patch x y a).Star m ε

variable {m : Motion I C} {ε L δ : ℝ} {u : Cue X Y A}
    {x : Plug X W X'} {y : Plug Y W Y'} {a : Plug A W A'}

theorem Ready.pre {V B} {b : Plug A' V B} (h : (u.patch x y a).Ready m ε b) :
    u.Ready m ε (a.thenPlug b) := by
  obtain ⟨_,_,_,_,g⟩ := h
  rw [patch_patch] at g
  exact ⟨_,_,_,_,g⟩

variable [Abel C] [Measured C]

theorem Ready.post (h : u.Ready m ε a) (z : Play m L δ A')
    {V B} (b : Plug A' V B) (hv : V.Pos) : u.Ready m ε (a.thenPlug b) := by
  obtain ⟨_,_,_,_,g⟩ := h
  have k := g.patch z (Plug.cast ..) (Plug.cast ..) b hv
  rw [patch_patch] at k
  exact ⟨_,_,_,_,k⟩

variable [TensorMeasured C] [QLinear C]

theorem Ready.pull (z : Play m L δ A) (pw : W.Pos) {K : Type} [Fintype K]
    {d : Cue A A A} {r} (c : Nat.card K * 528 * r ≤ ε)
    (h : (d.patch a a a).Star m r)
    {e f : K → A.End}
    (l : ∀ j, u.Sends d (e j)) (p : ∀ j, d.Sends u (f j)) (eq : ∑ j, e j ≫ₛ f j = A.id)
    (le : ∀ j, m.shear _ (e j) ≤ r) (lf : ∀ j, m.shear _ (f j) ≤ r) :
    u.Ready m ε a := by
  let x := Plug.cast X W
  let y := Plug.cast Y W
  refine ⟨_,_,x,y,Star.less (h.pull (z.patch a pw) (J := K)
    (fun j => (l j).patch x y a a a a) (fun j => (p j).patch a a a x y a) ?_ ?_ ?_) c⟩
  · simp only [Plug.patch_chain, ← Plug.patch_sum,eq,Plug.patch_id]
  · exact fun j => (z.patch_shear a pw _).trans_le (le j)
  · exact fun j => (z.patch_shear a pw _).trans_le (lf j)

theorem ports_paid (z : Play m L δ A) (x y : Harness X A) :
    m.shear _ (x.out ≫ₛ y.inc) ≤ 16 * δ := by
  rw [Harness.out,Harness.inc,knot_chain]
  exact z.knot_bound ..

theorem ready_wound (z : Play m L δ A) {J : Type} [Fintype J] [Nonempty J] {r : ℝ}
    (c : Nat.card (J × J) * 528 * r ≤ ε) (cheap : 16 * δ ≤ r)
    {h : Harness X (space A J)} {i : Harness Y (space A J)}
    {s : Harness A (space A J)}
    {d : Plug (space A J) W A'} (pw : W.Pos)
    (w : ((u.insert h i s).patch d d d).Star m r) :
    u.Ready m ε ((place A J).thenPlug d) := by
  have p := z.patch (place A J) box_pos
  refine Ready.pre (x := place X J) (y := place Y J)
    (Ready.pull p pw c w
    (fun k => (reel u k).chain (u.enter h i s))
    (fun k => (u.leave h i s).chain (wind u k))
    ?_ (fun k => (ports_paid p _ _).trans cheap)
    (fun k => (ports_paid p _ _).trans cheap))
  rw [← Loom.total]
  exact Finset.sum_congr rfl fun _ _ => by rw [assoc, ← assoc s.inc,s.loop,id_chain]

end Cue

end OAI.NumberTheory.Langlands.Recording.Console
