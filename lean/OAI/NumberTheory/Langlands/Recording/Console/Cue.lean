module

public import OAI.NumberTheory.Langlands.Recording.Console.Chain
public import OAI.NumberTheory.Langlands.Recording.Console.Hiss

/-! Existential linear cues and their low-cost selectors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {X Y A X' Y' A' W : Room I C}

/-- Conceptually, the relation of pairs `(p x, q x)` for `x` in the kernel of `g`. -/
structure Cue (X Y A : Room I C) where
  g : X.Arr Y
  p : X.Arr A
  q : X.Arr A

namespace Cue

def patch (u : Cue X Y A) (x : Plug X W X') (y : Plug Y W Y') (a : Plug A W A') :
    Cue X' Y' A' :=
  ⟨x.patch y u.g, x.patch a u.p,x.patch a u.q⟩

theorem patch_patch {X'' Y'' A'' V} (u : Cue X Y A)
    (x : Plug X W X') (y : Plug Y W Y') (a : Plug A W A')
    (x' : Plug X' V X'') (y' : Plug Y' V Y'') (a' : Plug A' V A'') :
    (u.patch x y a).patch x' y' a' =
      u.patch (x.thenPlug x') (y.thenPlug y') (a.thenPlug a') := by
  simp [patch,Plug.patch_patch]

/-- A wire sends the cue to the next. -/
def Sends (u : Cue X Y A) (v : Cue X' Y' A') (e : A.Arr A') :=
  ∃ x y, u.g ≫ₛ y = x ≫ₛ v.g ∧ u.p ≫ₛ e = x ≫ₛ v.p ∧ u.q ≫ₛ e = x ≫ₛ v.q

variable {u : Cue X Y A} {v : Cue X' Y' A'}

theorem Sends.chain {X'' Y'' A''} {w : Cue X'' Y'' A''} {e f}
    (h : u.Sends v e) (k : v.Sends w f) : u.Sends w (e ≫ₛ f) := by
  obtain ⟨x,y,g,p,q⟩ := h
  obtain ⟨x',y',g',p',q'⟩ := k
  refine ⟨x ≫ₛ x', y ≫ₛ y',?_,?_,?_⟩
  · rw [← assoc,g,assoc,g',assoc]
  · rw [← assoc,p,assoc,p',assoc]
  · rw [← assoc,q,assoc,q',assoc]

theorem Sends.patch {e} (h : u.Sends v e) {D E F D' E' F'}
    (x : Plug X W D) (y : Plug Y W E) (a : Plug A W F)
    (x' : Plug X' W D') (y' : Plug Y' W E') (a' : Plug A' W F') :
    (u.patch x y a).Sends (v.patch x' y' a') (a.patch a' e) := by
  obtain ⟨k,l,g,p,q⟩ := h
  refine ⟨x.patch x' k, y.patch y' l,?_⟩
  simp [Cue.patch,Plug.patch_chain,g,p,q]

/-- `s` maps into the witness space, preserving the first observation over the domain
up to a specified target. -/
def Response (u : Cue X Y A) (e : A.End) (s : A.Arr X) : Prop :=
  s ≫ₛ u.g = 0 ∧ ∃ t, u.p ≫ₛ e = u.p ≫ₛ s ≫ₛ u.p + u.g ≫ₛ t

theorem Response.patch {e s} (h : u.Response e s) (x : Plug X W X')
    (y : Plug Y W Y') (a : Plug A W A') :
    (u.patch x y a).Response (a.patch a e) (a.patch x s) := by
  obtain ⟨g,t,p⟩ := h
  refine ⟨?_,y.patch a t,?_⟩
  · simp [Cue.patch,Plug.patch_chain,g,Plug.patch_zero]
  · simp [Cue.patch,Plug.patch_chain,p,Plug.patch_add]

theorem Response.pull {e f s} (h : v.Response A'.id s) (a : u.Sends v e) (b : v.Sends u f) :
    ∃ r, u.Response (e ≫ₛ f) r ∧
      r ≫ₛ u.p = e ≫ₛ (s ≫ₛ v.p) ≫ₛ f ∧ r ≫ₛ u.q = e ≫ₛ (s ≫ₛ v.q) ≫ₛ f := by
  obtain ⟨x,y,g,p,_⟩ := a
  obtain ⟨x',_,g',p',q'⟩ := b
  obtain ⟨z,t,k⟩ := h
  refine ⟨e ≫ₛ s ≫ₛ x', ⟨?_,y ≫ₛ t ≫ₛ f, ?_⟩,?_,?_⟩
  · rw [assoc,assoc, ← g', ← assoc s,z,zero_chain,chain_zero]
  · have w := congrArg (fun d => x ≫ₛ d ≫ₛ f) k
    rw [chain_id,add_chain,chain_add] at w
    simp only [← assoc, ← p, ← g] at w
    simp only [assoc,p'] at w
    simp only [assoc]
    exact w
  · simp only [assoc,p']
  · simp only [assoc,q']

theorem Response.sum {J : Type} [Fintype J] {e : J → A.End} {s : J → A.Arr X}
    (h : ∀ j, u.Response (e j) (s j)) : u.Response (∑ j, e j) (∑ j, s j) := by
  choose t k using fun j => (h j).2
  refine ⟨?_,∑ j, t j, ?_⟩
  · simp [sum_chain,(h _).1]
  · simp [sum_chain,chain_sum,k,Finset.sum_add_distrib]

variable {m : Motion I C} {L δ ε : ℝ}

def Star (u : Cue X Y A) (m : Motion I C) (ε : ℝ) : Prop :=
  ∃ s, u.Response A.id s ∧ m.shear _ (s ≫ₛ u.p) ≤ ε ∧ m.shear _ (s ≫ₛ u.q) ≤ ε

variable [Abel C] [Measured C]

theorem Star.patch (h : u.Star m ε) (z : Play m L δ A)
    (x : Plug X W X') (y : Plug Y W Y') (a : Plug A W A') (hw : W.Pos) :
    (u.patch x y a).Star m ε := by
  obtain ⟨s,r,g,k⟩ := h
  refine ⟨a.patch x s, by simpa using r.patch x y a, ?_⟩
  simpa [Cue.patch,Plug.patch_chain,z.patch_shear a hw] using And.intro g k

omit [Abel C] [Measured C] in
theorem Star.less {a : ℝ} (h : u.Star m a) (l : a ≤ ε) : u.Star m ε := by
  obtain ⟨s,r,p,q⟩ := h
  exact ⟨s,r,p.trans l,q.trans l⟩

theorem Star.pull [TensorMeasured C] [QLinear C] {J : Type} [Fintype J]
    {d : Cue A A A} (h : d.Star m ε) (z : Play m L δ A)
    {e f : J → A.End}
    (a : ∀ j, u.Sends d (e j)) (b : ∀ j, d.Sends u (f j)) (eq : ∑ j, e j ≫ₛ f j = A.id)
    (le : ∀ j, m.shear _ (e j) ≤ ε) (lf : ∀ j, m.shear _ (f j) ≤ ε) :
    u.Star m (Nat.card J * 528 * ε) := by
  obtain ⟨s,r,p,q⟩ := h
  choose t v g k using fun j => r.pull (a j) (b j)
  rw [mul_assoc]
  refine ⟨∑ j, t j, eq ▸ Response.sum v, ?_,?_⟩
  · rw [sum_chain]
    refine z.sum_bound fun j => ?_
    rw [g]
    exact (z.pay (le j) (z.pay p (lf j))).trans_eq (by ring)
  · rw [sum_chain]
    refine z.sum_bound fun j => ?_
    rw [k]
    exact (z.pay (le j) (z.pay q (lf j))).trans_eq (by ring)

end Cue

end OAI.NumberTheory.Langlands.Recording.Console
