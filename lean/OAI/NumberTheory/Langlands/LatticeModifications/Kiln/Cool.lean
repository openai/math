module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Flue
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Span

/-!
# Cooling bare cube tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Fire Cube Mirror
open scoped Ac

variable {S : Shelf} {n : ℕ} {T : Finset ℕ} {A : Vtx n → Badges} {Y : Fin n → Badges}

lemma axis_sub (h : Hand S T A Y) (j) : Y j ⊆ S.inventory :=
  let t := Function.update (⊥ : Vtx n) j true
  have e : Cube.Step ⊥ t j := ⟨rfl,Function.update_self ..,fun _ w => (Function.update_of_ne w ..).symm⟩
  (h.step _ _ _ e).right.trans (h.sub t)

lemma hand_load (h : Hand S T A Y) (v) : Load S (A ⊥) (A v) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases w : ∃ j, v j = true
    · obtain ⟨j,hj⟩ := w
      let s := Function.update v j false
      have e : Cube.Step s v j := ⟨Function.update_self ..,hj,fun _ hk => Function.update_of_ne hk ..⟩
      have l : s < v := lt_of_le_of_ne e.edge.le (fun eq => e.ne (congrFun eq j))
      rw [← (h.step _ _ _ e).2]
      exact (ih s l).grow (axis_sub h _) (h.lag _)
    · rw [show v = ⊥ from funext fun j => Bool.eq_false_iff.mpr (fun e => w ⟨j,e⟩)]
      exact .refl (h.sub _)

namespace Stove
variable (s : Stove)

def Seen (S : Shelf) (M : s.Press) :=
  ∀ {X}, X ⊆ S.inventory → M.View _ (s.ker X) (s.view X)

def triple (A : Vtx n → Badges) (k) := s.errors A k + s.errors A k + s.errors A k

def Cool (A : Vtx n → Badges) (Y : Fin n → Badges) :=
  ∀ {m} {x}, Wind s.g.book s.G.rank m Y x →
    ∃ y : ∀ i, Mixer (fun j => (s.h i).book.v (Y j)),
      (∀ᶠ i in s.V.f, Wind (s.h i).book (s.c i).rank m Y (y i)) ∧
      ∀ k, Under s.V (s.triple A)
        (fun _ => presses s.G.counter s.g.book A x k)
        (fun i => presses (s.c i).counter (s.h i).book A (y i) k)

end Stove

def Cooling :=
  ∀ {S n T A} {Y : Fin n → Badges} {s : Stove} {M : s.Press},
    Hand S T A Y → s.Burns S → Rings s.G → s.Seen S M → s.Cool A Y

variable {I : Type} {U : UFrame I} {p : I → Stove} {r : I → RateCard}

lemma Soot.tiny (b : Soot U S r p) {X Y} (q : Load S X Y) :
    Tiny U p r X (fun w => w.error Y) :=
  Tiny.load (b.small q.sub) q (fun x => b.speed x)

lemma Soot.triple (b : Soot U S r p) (h : Hand S T A Y) :
    Tiny U p r (A ⊥) (fun w => w.stove.triple A w.2) :=
  have t := Tiny.sum (fun j => b.tiny (hand_load h j))
  Cap.add_zero (Cap.add_zero t t) t

theorem Cooling.flue (h : Cooling) : Flue := by
  constructor
  intro I U S r p d b ashes n T A Y hand card m ε hm he
  have tiny := Cap.bound (b.triple hand) (fun _ => scale_pos _) (half_pos he)
  have charge := ashes _ _ _ hand card m _ hm (half_pos he)
  filter_upwards [b.burns,b.rings,b.press,U.eventually_bind.mp tiny,U.eventually_bind.mp charge]
    with i hb ring p' small charged
  obtain ⟨M,hm⟩ := p'
  intro x hx k
  obtain ⟨y,w,g⟩ := h hand hb ring (M := M) hm hx
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨j,u,s,c,v⟩ := ((g k δ hd).and (small.and (charged.and w))).exists
  refine u.trans (add_le_add_left ?_ δ)
  exact (add_le_add (c _ v k) s).trans (by change _ + ε/2 * (r i).unit (A ⊥) ≤ _; apply le_of_eq; ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
