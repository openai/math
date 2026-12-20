module
public import OAI.NumberTheory.RankCircuits.Rich.Optimization
public import OAI.NumberTheory.RankCircuits.Rich.Tactic
public import OAI.NumberTheory.RankCircuits.Rich.Minimax

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.StableMin

set_option autoImplicit false
variable {G : Scale}

set_option linter.unusedSectionVars false
variable {α : Type*} {S : Space} [Law α S] {U : RSpace} [RLaw α U]
variable {I : Obj.{3}} [Testable I]

def Minimum (f : I → α → G.R) :=
  ∃ x : I → α, Legal x ∧ ∀ i y, f i (x i) ≤ f i y

variable (w : G.R → α → α → α)

structure Bend (f : I → α → G.R) : Prop where
  convex : ∀ i, JConv w (f i)
  legal : Legal f

/-- Base: costs yield penalties on rich families. -/
structure Cost (f : I → α → G.R) : Prop extends Bend w f where
  penalty : PenaltyOn f

/-- All positive combinations with basic costs admit minima. -/
structure Stable (f : I → α → G.R) : Prop extends Bend w f where
  min : Legal w → Stocked (fun _ : I => α) →
    ∀ (J : Obj.{3}) [Testable J] (u : J → I) (_ : IsInternal u)
      (c : J → G.R) (_ : Legal c) (_ : ∀ j, 0 ≤ c j)
      (k : J → α → G.R) (_ : Cost w k),
      Minimum (fun j a => c j * f (u j) a + k j a)

variable {w} {f g : I → α → G.R} {c : I → G.R}

theorem Bend.both (hf : Bend w f) (hg : Bend w g) :
    Bend w (fun i a => max (f i a) (g i a)) := by
  have := hf.legal; have := hg.legal
  refine ⟨fun i _ l u x y => max_le ((hf.convex i l u x y).trans ?_)
      ((hg.convex i l u x y).trans ?_),by legal⟩
  all_goals
    gcongr
    all_goals first | apply le_max_left | apply le_max_right

variable {J : Obj.{3}} [Testable J]

theorem Bend.affine (hf : Bend w f) (hg : Bend w g) (l : Legal c) (n : ∀ i, 0 ≤ c i) :
    Bend w (fun i a => c i*f i a + g i a) := by
  have := hf.legal; have := hg.legal
  refine ⟨fun i _ p q x y => ?_,by legal⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf.convex i p q x y) (n i))
    (hg.convex i p q x y)).trans_eq (by ring)

theorem Bend.pull (hf : Bend w f) {u : J → I} (h : IsInternal u) :
    Bend w (fun j => f (u j)) :=
  ⟨fun _ => hf.convex _,by
    have lf : Legal f := hf.legal
    have lu : Legal u := h.legal
    legal⟩

theorem Cost.pull (hf : Cost w f) {u : J → I} (h : IsInternal u) :
    Cost w (fun j => f (u j)) :=
  ⟨hf.toBend.pull h, fun _ v e x r => hf.penalty _ (fun k => u (v k)) (h.comp e) x r⟩

theorem Cost.affine (hf : Cost w f) (hg : Cost w g) (l : Legal c) (n : ∀ i, 0 ≤ c i) :
    Cost w (fun i a => c i*f i a + g i a) := by
  refine ⟨hf.toBend.affine hg.toBend l n,fun _ v e x r => ?_⟩
  exact ((hf.penalty _ v e x r).mul_left (l.petit.pull v e).global (fun _ => n _)).add
    (hg.penalty _ v e x r)

theorem Cost.stable (hf : Cost w f) : Stable w f :=
  ⟨hf.toBend,fun _ s _ _ u h _ l n _ k =>
    (s.pull u h).min _ ((hf.pull h).affine k l n).penalty⟩

theorem Stable.minimum (hf : Stable w f) (l : Legal w) (s : Stocked (fun _ : I => α)) :
    Minimum f := by
  have z : Cost w (fun _ : I => fun _ => 0) :=
    ⟨⟨fun _ _ _ _ _ _ => by simp,by legal⟩,fun _ _ _ _ _ => by rich⟩
  simpa only [one_mul,add_zero] using hf.min l s I (fun i => i) (by is_internal)
    (fun _ => 1) (by legal) (fun _ => zero_le_one) _ z

def blend (f g : I → α → G.R) (p : I ×ᵢ MeshIndex) (x : α) :=
  G.probeDial (isnd p)*f (ifst p) x + (1-G.probeDial (isnd p))*g (ifst p) x

private theorem via (f : I → α → G.R) (l : Legal f) {T : Obj} [Testable T] [Nonempty T]
    (cand : I → T → α) (e : Legal cand) (p : ∀ i, ∃ t, ∀ a, f i (cand i t) ≤ f i a) :
    Minimum f := by
  have h : Legal (fun q : I ×ᵢ T => -f (ifst q) (cand (ifst q) (isnd q))) := by legal
  obtain ⟨t,b⟩ := Reward.which_max (f:=fun i t => -f i (cand i t)) inferInstance
    h.petit.global.reward
  refine ⟨fun i => cand i (t i),by legal,fun i a => ?_⟩
  obtain ⟨s,m⟩ := p i
  exact (neg_le_neg_iff.mp (b i s)).trans (m a)

theorem Bend.mix (hf : Bend w f) (hg : Bend w g) (l : Legal w)
    (h : Minimum (blend f g)) :
    Minimum (fun i a => max (f i a) (g i a)) := by
  obtain ⟨x,e,p⟩ := h
  have := hf.legal; have := hg.legal
  obtain ⟨m⟩ := (inferInstance : Nonempty MeshIndex)
  have : Nonempty (MeshIndex ×ᵢ MeshIndex ×ᵢ MeshIndex) := ⟨ipair m (ipair m m)⟩
  apply via _ (by legal) (T:= MeshIndex ×ᵢ (MeshIndex ×ᵢ MeshIndex))
    (fun i t => w (G.probeDial (ifst t)) (x (ipair i (ifst (isnd t))))
      (x (ipair i (isnd (isnd t))))) (by legal)
  intro i
  obtain ⟨j,k,m,a⟩ := segment_min (hf.convex i) (hg.convex i)
    (fun t => x (ipair i t)) (by legal) (fun t y => by simpa [blend] using p (ipair i t) y)
  exact ⟨ipair m (ipair j k), by simpa using a⟩

/-- Stable minimization of a list of costs. -/
theorem Cost.join (hf : Cost w f) (hg : Stable w g) :
    Stable w (fun i a => max (f i a) (g i a)) := by
  refine ⟨hf.toBend.both hg.toBend, ?_⟩
  intro l s P _ u h c e n k b
  let F j a := c j * f (u j) a + k j a
  let H j a := c j * g (u j) a + k j a
  have q : (fun j a => c j * max (f (u j) a) (g (u j) a) + k j a)
       = fun j a => max (F j a) (H j a) := by
    funext j a
    rw [mul_max_of_nonneg _ _ (n j), max_add_add_right]
  rw [q]
  apply Bend.mix (f:=F) (g:=H) ((hf.toBend.pull h).affine b.toBend e n)
    ((hg.toBend.pull h).affine b.toBend e n) l

  let d (p : P ×ᵢ MeshIndex) := G.probeDial (isnd p)
  have de : Legal d := by unfold d; legal
  let r p a := (d p * c (ifst p))*f (u (ifst p)) a + k (ifst p) a
  have q : blend F H = fun p a =>
      ((1-d p) * c (ifst p))*g (u (ifst p)) a + r p a := by
    funext p a; unfold blend F H r d; ring
  rw [q]
  have ui : IsInternal (fun p : P ×ᵢ MeshIndex => u (ifst p)) := h.comp (by is_internal)
  exact hg.min l s _ _ ui _ (by legal)
    (fun p => mul_nonneg (sub_nonneg.mpr (G.probeDial_bounds _).2) (n _)) r
    ((hf.pull ui).affine (b.pull (u:=ifst) (by is_internal)) (c:=fun p => d p * c (ifst p)) (by legal)
      (fun p => mul_nonneg (G.probeDial_bounds _).1 (n _)))

end OAI.NumberTheory.RankCircuits.NSA.StableMin
