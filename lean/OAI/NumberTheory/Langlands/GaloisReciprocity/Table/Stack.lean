module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.TableConcert
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.World

/-!
# Trees of fusion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {t : Terrain} {d e : Desk t} {I J : Type}

def forks {e' j : Desk t} (u : I → d.Push e) (v : J → d.Push e')
    (f : e.Push j) (g : e'.Push j) : I ⊕ J → d.Push j :=
  Sum.elim (fun i => f.comp (u i)) (fun k => g.comp (v k))

/-- A tree, recorded only through the pushes of its leaves. -/
inductive Stack : {I : Type} → {e : Desk t} → (I → d.Push e) → Prop where
  | one {e : Desk t} (u : d.Push e) (rich : e.Rich) : Stack (fun _ : Unit => u)
  | fork {I J : Type} {e e' j : Desk t} {u : I → d.Push e} {v : J → d.Push e'} {f : e.Push j} {g : e'.Push j}
    (hu : Stack u) (hv : Stack v) (F : Desk.Fusion f g) (rich : j.Rich) :
    Stack (forks u v f g)
  | relabel {I : Type} {e : Desk t} {u : I → d.Push e} (hu : Stack u) {J : Type} (a : J ≃ I) :
    Stack (fun j => u (a j))

namespace Stack
variable {u : I → d.Push e}

lemma finite (h : Stack u) : Finite I := by
  induction h with
  | one => infer_instance
  | fork => infer_instance
  | relabel _ a => exact Finite.of_equiv _ a.symm

lemma via {v : J → d.Push e} (h : Stack u) (a : J ≃ I) (k : ∀ j, v j = u (a j)) :
    Stack v := by
  rw [funext k]
  exact h.relabel a

lemma push {j} (h : Stack u) (f : e.Push j) (rich : j.Rich) :
    Stack (fun i => f.comp (u i)) := by
  induction h with
  | one => exact one _ rich
  | fork hu hv F =>
    refine (fork hu hv (F.push f) rich).via (.refl _) ?_
    rintro (_|_) <;> rfl
  | relabel _ a ih => exact (ih f).relabel a

/-- Different leaves. -/
lemma apart (h : Stack u) {i k} (ne : i ≠ k) : Desk.Fusion (u i) (u k) := by
  induction h with
  | one => exact (ne (Subsingleton.elim ..)).elim
  | @fork _ _ _ _ _ u v _ _ _ _ F _ l r =>
    cases i <;> cases k
    · exact (l (fun h => ne (congrArg Sum.inl h))).push _
    · exact F.pull (u _) (v _)
    · exact F.symm.pull (v _) (u _)
    · exact (r (fun h => ne (congrArg Sum.inr h))).push _
  | relabel _ a ih => exact ih (fun e => ne (a.injective e))

lemma nest {b : Desk t} {v : J → b.Push d} (h : Stack u) (k : Stack v) :
    Stack (fun p : I × J => (u p.1).comp (v p.2)) := by
  induction h with
  | one u rich => exact (k.push u rich).relabel (.punitProd _)
  | fork _ _ F rich l r =>
    refine (fork l r F rich).via (.sumProdDistrib ..) ?_
    rintro ⟨(_|_),_⟩ <;> rfl
  | relabel _ a ih => exact ih.relabel (.prodCongr a (.refl _))

end Stack

/-- Stack above a kiosk. -/
structure Rack (I : Type) {W : Campus t} (d : W.Kiosk) where
  e : W.Kiosk
  leg : I → d.Push e
  stack : Stack leg

namespace Rack
variable {W : Campus t} (d : W.Kiosk)

@[simps] def nest (x : Rack J d) (y : Rack I x.e) : Rack (I × J) d :=
  ⟨y.e,_,y.stack.nest x.stack⟩

variable (w : W.World)
include w

lemma finite (n : ℕ) (hn : 0 < n) : Nonempty (Rack (Fin n) d) := by
  have o := Stack.one (.id d.toDesk) (w.rich d)
  induction n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl|h
    · exact ⟨d,_,o.relabel (Fintype.equivOfCardEq (by simp))⟩
    obtain ⟨x⟩ := ih (Nat.pos_of_ne_zero h)
    obtain ⟨j,f,g,F,_⟩ := w.fusion x.e d
    exact ⟨j,_,(x.stack.fork o F (w.rich j)).relabel (Fintype.equivOfCardEq (by simp))⟩

lemma exists_rack (I : Type) [Finite I] [Nonempty I] : Nonempty (Rack I d) := by
  let := Fintype.ofFinite I
  obtain ⟨x⟩ := finite d w (Fintype.card I) Fintype.card_pos
  exact ⟨x.e,_,x.stack.relabel (Fintype.equivFin I)⟩

end Rack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
