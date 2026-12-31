module

public import OAI.NumberTheory.Langlands.RawPP.Shows

/-!
# Exactness under codes
-/

namespace OAI.NumberTheory.Langlands.RawPP.Model.Code

universe u

variable {C : Ac.{u}} {S : RawPP C} {M : Model.{u,u} S}
  {X Y Z : C} {A : S.Box X} {B : S.Box Y} {D : S.Box Z}
  {E : M.Code A} {F : M.Code B} {G : M.Code D}

private def ShowsSet (E : M.Code A) (p : S.pred X) (P : E.El → Prop) : Prop :=
  ∀ x, M.mem p x ↔ ∃ u, E.rep x u ∧ P u

namespace ShowsSet

variable {p q : S.pred X} {P Q : E.El → Prop}

private theorem iff_rep (h : E.ShowsSet p P) {x u} (hx : E.rep x u) :
    M.mem p x ↔ P u :=
  (h x).trans ⟨fun ⟨_,he,k⟩ => E.unique he hx ▸ k, fun k => ⟨_,hx,k⟩⟩

private theorem eq_iff (h : E.ShowsSet p P) (k : E.ShowsSet q Q) :
    p = q ↔ ∀ u, P u ↔ Q u := by
  constructor
  · rintro rfl u
    obtain ⟨_,hx⟩ := E.surj u
    exact (h.iff_rep hx).symm.trans (k.iff_rep hx)
  · intro e
    rw [M.eq_iff]
    intro x
    simp only [h x, k x, e]

private theorem hi : E.ShowsSet A.hi (fun _ => True) := by intro x; simp [E.dom]

private theorem lo : E.ShowsSet A.lo (· = 0) := by intro x; simp [E.ker]

end ShowsSet

namespace Shows

variable {r : S.pred (bip X Y)} {f : E.El → F.El} (h : E.Shows F r f)

include h

private theorem ker : E.ShowsSet (S.ker r) (fun u => f u = 0) := by
  intro x
  rw [M.mem_ker, h]
  exact exists_congr fun u => and_congr Iff.rfl
    ⟨fun e => F.unique e F.zero, fun e => by rw [e]; exact F.zero⟩

private theorem ran : F.ShowsSet (S.ran r) (fun v => ∃ u, f u = v) := by
  intro y
  rw [M.mem_ran]
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨u,_,hy⟩ := (h ..).mp e
    exact ⟨_,hy,u,rfl⟩
  · rintro ⟨_,hy,u,rfl⟩
    obtain ⟨x,hx⟩ := E.surj u
    exact ⟨x,(h.iff_rep hx).mpr hy⟩

public theorem ran_iff {y v} (hy : F.rep y v) :
    M.mem (S.ran r) y ↔ ∃ u, f u = v :=
  h.ran.iff_rep hy

public theorem exact_iff {s g} (k : F.Shows G s g) :
    (∀ v, g v = 0 ↔ ∃ u, f u = v) ↔ S.ker s = S.ran r :=
  (k.ker.eq_iff h.ran).symm

public theorem surjective_iff : Function.Surjective f ↔ S.ran r = B.hi := by
  rw [h.ran.eq_iff ShowsSet.hi]
  simp [Function.Surjective]

public theorem injective_iff : Function.Injective f ↔ S.ker r = A.lo := by
  rw [h.ker.eq_iff ShowsSet.lo]
  constructor
  · intro hi u
    rw [← h.map_zero, hi.eq_iff]
  · intro e u v huv
    have := h.map_add (u-v) v
    rw [sub_add_cancel, huv] at this
    exact sub_eq_zero.mp ((e _).mp (by simpa using this.symm))

end Shows

end OAI.NumberTheory.Langlands.RawPP.Model.Code
