module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Running
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SeaBulk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Running cost for an individual coin

Patrol holds also over loaded states. Thus the coin arm of a receipt
costs negligibly in marker units at every state.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {A B C Y Z : I → Tokens} {x w : Qty} {m : I → Marker}

theorem Credit.approaches {g : Coins M Y} (h : Credit s g) :
    Approaches s.U s.F (fun i => (Y i).width) 0 :=
  (Approaches.const (fun _ _ => rfl)).congr (h.zero.mono fun _ e => e.symm)

theorem Foundation.clears (k : Foundation s p) (g : Coins M Y) (h : Credit s g) :
    Vacant s p g :=
  k.vacant h.allowed h.approaches h.mint

theorem SeaNow.approaches (h : SeaNow s C w Z) :
    Approaches s.U s.F (fun i => (Z i).width) w :=
  (Approaches.const h.supp).congr (h.width.mono fun _ e => e.symm)

theorem Patrol.damage {g : Coins M Y}
    (v : Patrol s (RoleSpare s.U) p g)
    (h : Mark s x A m) (sp : RoleSpare s.U A) (f : Fits s A m Y)
    (e : ∀ᶠ i in s.U.f, A i ∪ Y i = B i) :
    Tendsto (fun i => (p i).damage (put M i (A i) (Y i) (B i) (g i)) / s.unit m i)
      s.U.f (𝓝 0) := by
  obtain ⟨a,b⟩ := v A m h sp f
  rw [← add_zero (0:ℝ)]
  refine (Tendsto.add a b).congr' ?_
  filter_upwards [e] with i g
  rw [← g,Lamp.damage, add_div]
  rfl

theorem Patrol.extended {g : Coins M Y} (v : Patrol s (RoleSpare s.U) p g)
    (k : s.Adjusted)
    (h : Mark s x A m) (sp : RoleSpare s.U A) (f : Fits s A m Y)
    (e : ∀ᶠ i in s.U.f, A i ∪ Y i = B i) (st : ∀ᶠ i in s.U.f, B i ⊆ C i)
    (n : SeaNow s C w Z) :
    Tendsto (fun i => (p i).damage (put M i (A i ∪ Z i) (Y i) (B i ∪ Z i) (g i))
        / s.unit m i) s.U.f (𝓝 0) := by
  have sub : ∀ᶠ i in s.U.f, A i ⊆ C i ∧ Y i ⊆ C i := by
    filter_upwards [e,st] with i t u
    rw [← t] at u
    exact Finset.union_subset_iff.mp u
  have a := h.more (n.fits h (sub.mono fun _ g => g.1)) n.allowed n.approaches
    (white_more h.white n.supp n.nonneg) (k.trim _ (sp.union n.spare))
  apply v.damage a (sp.union n.spare)
  · refine ⟨?_,f.before⟩
    filter_upwards [sub,n.fresh,f.disj] with i d j u
    exact Finset.disjoint_union_left.mpr ⟨u,j.symm.mono_right d.2⟩
  · filter_upwards [e] with i b
    rw [← b, Finset.union_assoc,Finset.union_comm (Z i),Finset.union_assoc]

theorem Auth.extended {r : ∀ i, Slip M i} (e : Auth s B r)
    (k : Foundation s p) (h : Mark s x B m) (sp : RoleSpare s.U B)
    (st : ∀ᶠ i in s.U.f, B i ⊆ C i) (n : SeaNow s C w Z) :
    Tendsto (fun i => (p i).damage
        (put M i ((r i).root ∪ Z i) _ (B i ∪ Z i) (r i).fee) / s.unit m i)
      s.U.f (𝓝 0) := by
  obtain ⟨a,b⟩ := e.root k.toAdjusted h sp
  have c := k.clears _ (e.credit h.allowed sp)
  have v : Patrol s (RoleSpare s.U) p (fun i => (r i).fee) :=
    fun _ _ h _ f => c.kick_mark h f
  exact v.extended k.toAdjusted a.toMark b (e.fits h) e.join st n

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
