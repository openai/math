module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber

/-!
# Relative singular (co)chains

`relCochain A u` for `u : C(D, X)` is the fiber of restriction. Thus
a relative cochain is a pair (x,y) where y has degree one less.
Differential (dx, res x - dy). Connecting map in cohomology from D
is represented by y ↦ (0,-y), to agree with the lift-and-differentiate
boundary in the kernel model.

* Use `Cx.fiber` API directly, e.g. `.les (pull A u)`, `.δ`, `.π`.
* `relPull` pullback for maps of pairs. `relPost` for coefficients.
* `Frame.cone` duality for the fiber construction.
  `relFrame u` specializes to relative singular cochains.
  `relChainMk u c b` is a relative chain built from c upstairs and b
  on D one degree lower, with boundary (∂c + push b, -∂b).
  Thus b is *minus* the boundary lift in the cycle case.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.fiber

variable {X : Cx} {Y : Cx} {f : X ⟶ₖ Y} {R S : Type*} [Ring R] [Ring S] {i : ℤ}
  [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] [X.Scalar S] [Y.Scalar S] [Fact (f.Linear S)]

instance [SMulCommClass R S (X.E i)] [SMulCommClass R S (Y.E (i-1))] :
    SMulCommClass R S ((fiber f).E i) :=
  (inferInstance : SMulCommClass R S (X.E i × Y.E (i-1)))

instance [SMul R S] [IsScalarTower R S (X.E i)] [IsScalarTower R S (Y.E (i-1))] :
    IsScalarTower R S ((fiber f).E i) :=
  (inferInstance : IsScalarTower R S (X.E i × Y.E (i-1)))

end OAI.NumberTheory.Transcendence.Cx.fiber

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {R S : Type*} [Ring R] [Ring S] {i j : ℤ}

namespace SS

variable {X Y : SSet.{0}}

instance [Module R A] (f : X ⟶ Y) : Fact ((pull A f).Linear R) := ⟨pull_linear R f⟩

end SS

section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
  {D D' D'' : Type} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace D'']

/-- Relative singular cochains, for an arbitrary continuous arrow of spaces. -/
abbrev relCochain (A : Type) [AddCommGroup A] (u : C(D, X)) : Cx.{0} :=
  Cx.fiber (pull A u)

/-- Relative singular cohomology. -/
abbrev relCohom (A : Type) [AddCommGroup A] (u : C(D, X)) (k : ℤ) :
    AddCommGrpCat.{0} :=
  (relCochain A u).H k

section

variable (u : C(D, X)) (v : C(D', Y))
  (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g)

/-- Pullback for relative singular cochains. -/
abbrev relPull (A : Type) [AddCommGroup A] (u : C(D, X)) (v : C(D', Y))
    (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g) :
    relCochain A v ⟶ₖ relCochain A u :=
  Cx.fiber.map (pull A f) (pull A g) (by rw [← pull_comp, w, pull_comp])

@[simp] lemma relPull_id :
    relPull A u u (.id X) (.id D) rfl = Cx.Hom.id _ := by
  ext <;> simp

lemma relPull_comp (t : C(D'', Z))
    (f' : C(Y, Z)) (g' : C(D', D'')) (w' : f'.comp v = t.comp g') :
    (relPull A u v f g w).comp (relPull A v t f' g' w') =
      relPull A u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) := by
  ext <;> simp

variable (R) in
@[simp] lemma relPull_linear [Module R A] : (relPull A u v f g w).Linear R :=
  Cx.fiber.linear_map _ _ _ (pull_linear R f) (pull_linear R g)

lemma relPull_δ (h : i+1=j) (a : cohom A D' i) :
    (relPull A u v f g w).H j (Cx.fiber.δ _ h a) =
      Cx.fiber.δ _ h ((pull A g).H i a) :=
  (Cx.fiber.naturality ..).symm

lemma relPull_qiso (hf : (pull A f).Qiso) (hg : (pull A g).Qiso) :
    (relPull A u v f g w).Qiso :=
  Cx.fiber.qiso_map _ hf hg

lemma relPull_bijective (hf : IsHomeomorph f) (hg : IsHomeomorph g) :
    Function.Bijective ((relPull A u v f g w).f i) :=
  (pull_bijective f hf).prodMap (pull_bijective g hg)

/-- Change of coefficients for relative singular cochains. -/
abbrev relPost (φ : A →+ B) :
    relCochain A u ⟶ₖ relCochain B u :=
  Cx.fiber.map (post X φ) (post D φ) rfl

@[simp] lemma relPost_id :
    relPost u (AddMonoidHom.id A) = Cx.Hom.id _ := rfl

@[simp] lemma relPost_comp (φ : B →+ C) (ψ : A →+ B) :
    relPost u (φ.comp ψ) = (relPost u φ).comp (relPost u ψ) := rfl

@[simp] lemma relPost_zero :
    relPost u (0 : A →+ B) = 0 := rfl

@[simp] lemma relPost_add (φ ψ : A →+ B) :
    relPost u (φ + ψ) = relPost u φ + relPost u ψ := rfl

lemma relPost_relPull (φ : A →+ B) :
    (relPost u φ).comp (relPull A u v f g w) =
      (relPull B u v f g w).comp (relPost v φ) := rfl

lemma relPost_δ (φ : A →+ B) (h : i+1=j) (a : cohom A D i) :
    (relPost u φ).H j (Cx.fiber.δ _ h a) =
      Cx.fiber.δ _ h ((post D φ).H i a) :=
  (Cx.fiber.naturality ..).symm

lemma relPost_smul [Module R A] (r : R) :
    relPost u (DistribSMul.toAddMonoidHom A r) = (relCochain A u).smulMap r := rfl

lemma relPost_semilinear [Module R A] [Module S B]
    (φ : A →+ B) (σ : R →+* S) (hφ : ∀ r : R, ∀ a, φ (r • a) = σ r • φ a) :
    (relPost u φ).Semilinear σ :=
  Cx.fiber.semilinear_map _ _ _ (post_semilinear φ σ hφ) (post_semilinear φ σ hφ)

variable (R) in
lemma relPost_linear [Module R A] [Module R B]
    (φ : A →+ B) (hφ : ∀ r : R, ∀ a, φ (r • a) = r • φ a) :
    (relPost u φ).Linear R :=
  relPost_semilinear u φ (RingHom.id R) hφ

lemma rel_isGE : (relCochain A u).IsGE 0 :=
  Cx.fiber.isGE isGE isGE

lemma rel_acyclic_of_homeo (hu : IsHomeomorph u) : (relCochain A u).Acyclic :=
  Cx.fiber.acyclic_iff.mpr (pull_qiso_of_homeo _ hu)

lemma fiberπ_bijective [IsEmpty D] :
    Function.Bijective ((Cx.fiber.π (pull A u)).f i) :=
  ⟨fun _ _ h => Cx.fiber.ext h (Subsingleton.elim ..),
    fun x => ⟨Cx.fiber.mk x 0, rfl⟩⟩

lemma fiberπ_qiso [IsEmpty D] :
    (Cx.fiber.π (pull A u)).Qiso :=
  Cx.Hom.qiso_of_bijective _ (fun _ => fiberπ_bijective u)

end

end

/-! ## Cone of frames -/

namespace Frame

open Cx.fiber

variable {F G F' G' : Frame} (f : F ⟶ G)

def coneEval :
    (Cx.fiber (f.pull A)).E i ≃+ (G.gen i ⊕ F.gen (i-1) → A) where
  toFun x := Sum.elim (G.eval (fst x)) (F.eval (snd x))
  invFun l := Cx.fiber.mk (G.eval.symm (l ∘ Sum.inl)) (F.eval.symm (l ∘ Sum.inr))
  left_inv x := by ext <;> simp [Function.comp_def]
  right_inv l := by funext s; cases s <;> simp
  map_add' x y := by funext s; cases s <;> simp

/-- Frame on cochains given by the fiber of a map of cochains. -/
abbrev cone : Frame where
  cochain A _ := Cx.fiber (f.pull A)
  post φ := Cx.fiber.map (G.post φ) (F.post φ) (f.naturality φ).symm
  gen i := G.gen i ⊕ F.gen (i-1)
  eval := coneEval f
  eval_post φ x s := by
    cases s with
    | inl s => exact G.eval_post φ (fst x) s
    | inr s => exact F.eval_post φ (snd x) s

namespace cone

@[simp] lemma eval_inl (x : ((cone f).cochain A).E i) (s : G.gen i) :
    (cone f).eval x (.inl s) = G.eval (fst x) s := rfl

@[simp] lemma eval_inr (x : ((cone f).cochain A).E i) (s : F.gen (i-1)) :
    (cone f).eval x (.inr s) = F.eval (snd x) s := rfl

instance [Module R A]
    [(F.cochain A).Scalar R] [(G.cochain A).Scalar R]
    [Fact ((f.pull A).Linear R)] [F.Compatible R A] [G.Compatible R A] :
    (cone f).Compatible R A where
  eval_smul r x := by
    funext s; cases s with
    | inl s => exact congrFun (G.eval_smul r (fst x)) s
    | inr s => exact congrFun (F.eval_smul r (snd x)) s

/-- Canonical map to a cone. -/
abbrev inclusion : G ⟶ cone f where
  pull A _ := π (f.pull A)
  naturality _ := rfl

abbrev map (f' : F' ⟶ G') (g : G ⟶ G') (h : F ⟶ F') (w : f ≫ g = h ≫ f') :
    cone f ⟶ cone f' where
  pull A _ := Cx.fiber.map (g.pull A) (h.pull A)
    (congrArg (fun m => m.pull A) w)
  naturality φ := by
    ext i x
    · exact g.post_pull φ (fst x)
    · exact h.post_pull φ (snd x)

/-- A cone chain from its two components. -/
def chainMk (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) : (cone f).gen i →₀ A :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, b)

lemma exists_chainMk (d : (cone f).gen i →₀ A) : ∃ c b, chainMk f c b = d := by
  obtain ⟨⟨c, b⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective d
  exact ⟨c, b, rfl⟩

@[simp] lemma chainMk_inl (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) (s : G.gen i) :
    chainMk f c b (.inl s) = c s := rfl

@[simp] lemma chainMk_inr (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) (s : F.gen (i-1)) :
    chainMk f c b (.inr s) = b s := rfl

@[simp] lemma chainMk_zero : chainMk f (0 : G.gen i →₀ A) 0 = 0 := map_zero _

@[simp] lemma chainMk_add (c c' : G.gen i →₀ A) (b b' : F.gen (i-1) →₀ A) :
    chainMk f (c+c') (b+b') = chainMk f c b + chainMk f c' b' :=
  map_add _ (c, b) (c', b')

@[simp] lemma chainMk_eq_zero (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    chainMk f c b = 0 ↔ c = 0 ∧ b = 0 := by
  rw [chainMk, AddEquiv.map_eq_zero_iff, Prod.ext_iff]; rfl

@[simp] lemma chainMk_single_left (s : G.gen i) (a : A) :
    chainMk f (.single s a) 0 = .single (.inl s) a := by
  classical
  apply Finsupp.ext
  rintro (t|t) <;> simp [chainMk, Finsupp.single_apply]

@[simp] lemma chainMk_single_right (s : F.gen (i-1)) (a : A) :
    chainMk f 0 (.single s a) = .single (.inr s) a := by
  classical
  apply Finsupp.ext
  rintro (t|t) <;> simp [chainMk, Finsupp.single_apply]

lemma adj_chainMk (x : (Cx.fiber (f.pull (A →+ B))).E i)
    (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).adj x (chainMk f c b) = G.adj (fst x) c + F.adj (snd x) b := by
  have hl : _ := chainMk_add f c 0 0 b
  rw [add_zero, zero_add] at hl
  rw [hl, map_add]
  clear hl
  congr 1
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' h g => rw [← add_zero (0 : _ →₀ A), chainMk_add, map_add, h, g, map_add]
    | single => rw [chainMk_single_left, adj_single, adj_single]; rfl
  · induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' h g => rw [← add_zero (0 : _ →₀ A), chainMk_add, map_add, h, g, map_add]
    | single => rw [chainMk_single_right, adj_single, adj_single]; rfl

@[simp] lemma pair_chainMk (p : A →+ B →+ C) (x : (Cx.fiber (f.pull A)).E i)
    (c : G.gen i →₀ B) (b : F.gen (i-1) →₀ B) :
    (cone f).pair p x (chainMk f c b) = G.pair p (fst x) c + F.pair p (snd x) b :=
  adj_chainMk f (((cone f).post p).f i x) c b

lemma inclusion_push (c : G.gen i →₀ A) :
    (inclusion f).push c = chainMk f c 0 := by
  apply adj_ext
  intros
  rw [Hom.adj_push, adj_chainMk, map_zero, add_zero]; rfl

@[simp] lemma map_push (f' : F' ⟶ G') (g : G ⟶ G') (h : F ⟶ F') (w : f ≫ g = h ≫ f')
    (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (map f f' g h w).push (chainMk f c b) = chainMk f' (g.push c) (h.push b) := by
  apply adj_ext
  intros
  rw [Hom.adj_push, adj_chainMk, adj_chainMk, Hom.adj_push, Hom.adj_push]; rfl

@[simp] lemma coeff_chainMk (φ : A →+ B)
    (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).coeff φ (chainMk f c b) =
      chainMk f (G.coeff φ c) (F.coeff φ b) := by
  apply Finsupp.ext
  rintro (_|_) <;> rfl

lemma boundary_chainMk (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).boundary (sub_add_cancel i 1) (chainMk f c b) =
      chainMk f (G.boundary (sub_add_cancel i 1) c + f.push b)
        (-F.boundary (sub_add_cancel _ 1) b) := by
  apply adj_ext
  intro B _ x
  rw [adj_boundary, adj_chainMk, adj_chainMk, map_add, map_neg, adj_boundary, adj_boundary,
    Hom.adj_push, fst_d, snd_d]
  rw [Cx.reindex_refl, map_sub, AddMonoidHom.sub_apply, add_assoc, ← sub_eq_add_neg]

@[simp] lemma isCycle_chainMk (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).IsCycle (chainMk f c b) ↔
      G.boundary (sub_add_cancel i 1) c + f.push b = 0 ∧ F.IsCycle b := by
  rw [IsCycle, boundary_chainMk, chainMk_eq_zero, neg_eq_zero]; rfl

/-- Evaluation on the connecting map: minus evaluation on the second component. -/
lemma cycleEval_δ (p : A →+ B →+ C)
    {c : G.gen i →₀ B} {b : F.gen (i-1) →₀ B}
    (h : (cone f).IsCycle (chainMk f c b)) (a : (F.cochain A).H (i-1)) :
    (cone f).cycleEval p (chainMk f c b) (δ (f.pull A) (sub_add_cancel i 1) a) =
      -F.cycleEval p b a := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj a
  rw [δ_cl (sub_add_cancel i 1) hx, cycleEval_cl _ _ h (cycle_δ_mk (sub_add_cancel i 1) hx), pair_chainMk,
    cycleEval_cl _ _ ((isCycle_chainMk ..).mp h).2 hx]
  simp

end cone
end Frame

/-! ## Relative singular chains -/

variable {X Y Z D D' D'' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace D'']
  (u : C(D, X)) (v : C(D', Y)) (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g)

/-- Frame for relative singular (co)chains.

We write `SS.frameMap (singMap _)` here instead of `frameMap` so
the cochain map is reducibly `pull`. -/
abbrev relFrame : Frame :=
  Frame.cone (SS.frameMap (singMap u))

example [Module R A] : (relFrame u).Compatible R A := inferInstance

abbrev absToRelFrame : frame X ⟶ relFrame u :=
  Frame.cone.inclusion _

abbrev relFrameMap (u : C(D, X)) (v : C(D', Y))
    (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g) :
    relFrame u ⟶ relFrame v :=
  Frame.cone.map _ _ (SS.frameMap (singMap f)) (SS.frameMap (singMap g)) (by
    rw [← SS.frameMap_comp, ← SS.frameMap_comp, ← singMap_comp, ← singMap_comp, w])

lemma relFrameMap_pull : (relFrameMap u v f g w).pull A = relPull A u v f g w := rfl

@[simp] lemma relFrameMap_id : relFrameMap u u (.id X) (.id D) rfl = 𝟙 _ :=
  Frame.hom_ext fun _ => relPull_id u

lemma relFrameMap_comp (t : C(D'', Z))
    (f' : C(Y, Z)) (g' : C(D', D'')) (w' : f'.comp v = t.comp g') :
    relFrameMap u v f g w ≫ relFrameMap v t f' g' w' =
      relFrameMap u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) :=
  Frame.hom_ext fun _ => relPull_comp u v f g w t f' g' w'

lemma absToRelFrame_relFrameMap :
    absToRelFrame u ≫ relFrameMap u v f g w =
      frameMap f ≫ absToRelFrame v := rfl

abbrev relChainMk (c : (frame X).gen i →₀ A) (b : (frame D).gen (i-1) →₀ A) :
    (relFrame u).gen i →₀ A :=
  Frame.cone.chainMk (SS.frameMap (singMap u)) c b

lemma isCycle_relChainMk (c : (frame X).gen i →₀ A) (b : (frame D).gen (i-1) →₀ A) :
    (relFrame u).IsCycle (relChainMk u c b) ↔
      (frame X).boundary (sub_add_cancel i 1) c + (frameMap u).push b = 0 ∧
      (frame D).IsCycle b :=
  Frame.cone.isCycle_chainMk _ _ _

lemma push_relChainMk (c : (frame X).gen i →₀ A) (b : (frame D).gen (i-1) →₀ A) :
    (relFrameMap u v f g w).push (relChainMk u c b) =
      relChainMk v ((frameMap f).push c) ((frameMap g).push b) :=
  Frame.cone.map_push ..

end OAI.NumberTheory.Transcendence.Betti
