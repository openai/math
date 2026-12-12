module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.Frame

/-!
# Singular chains

As for singular cochains, we also work with chains on simplicial sets.
Here we install frames for both cases. In particular

* `chain A X`, `SS.chain A K` are the chain complexes with coefficients
  in the additive group `A`, in **cohomological indexing**.
* `chainGen n (by omega) s a` (resp. `SS.mk`) is the chain (in degree
  negating n) formed from an n-simplex s and coefficient a.
* `push A f`, `SS.push A f` are the chain maps.
* Use the frame API for duality; e.g. `(frame X).pairH p` for the
  evaluation on (co)homology via a pairing p of coefficients.

When mixing frame and more concrete APIs, projections of frames are
transparent by design for rewriting. This means the simplifier can
unfold them and lose syntactic matches. Try `rw` or `simp -proj`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {i j : ℤ} {n : ℕ}

namespace SS

variable {K L M : SSet.{0}}

-- A named equivalence here keeps the simplifier from losing
-- the identification when it reduces projections of `frame`.
def genEval : (cochain A K).E i ≃+ (Gen K i → A) :=
  AddEquiv.refl _

abbrev frame (K : SSet.{0}) : Frame where
  cochain A _ := cochain A K
  post := post K
  gen := Gen K
  eval := genEval
  eval_post _ _ _ := rfl

abbrev frameMap (f : K ⟶ L) : frame K ⟶ frame L where
  pull A _ := pull A f
  naturality _ := rfl

@[simp] lemma frameMap_id : frameMap (𝟙 K) = 𝟙 _ := by
  apply Frame.hom_ext
  intro A _
  exact pull_id

@[simp] lemma frameMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    frameMap (f ≫ g) = frameMap f ≫ frameMap g := by
  apply Frame.hom_ext
  intro A _
  exact pull_comp _ _

/-! ### Generators -/

def gen (n : ℕ) (h : (n : ℤ) = i) : K _⦋n⦌ ≃ (frame K).gen i := by
  subst i; exact Equiv.refl _

lemma exists_gen (s : (frame K).gen i) :
    ∃ (n : ℕ) (h : (n : ℤ) = i) (t : K _⦋n⦌), gen n h t = s := by
  cases i with
  | ofNat n => exact ⟨n, rfl, s, rfl⟩
  | negSucc => exact isEmptyElim s

@[simp] lemma eval_gen (h : (n : ℤ) = i) (x : (cochain A K).E i) (s : K _⦋n⦌) :
    (frame K).eval x (gen n h s) = eval n h x s := by
  subst i; rfl

@[simp] lemma push_gen (f : K ⟶ L) (h : (n : ℤ) = i) (s : K _⦋n⦌) (a : A) :
    (frameMap f).push (.single (gen n h s) a) =
      .single (gen n h (f.app _ s)) a := by
  subst i
  rw [Frame.Hom.push_single]
  exact (frame L).eval_universal (gen n rfl (f.app _ s)) a

lemma boundary_gen (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) = j)
    (s : K _⦋n + 1⦌) (a : A) :
    (frame K).boundary g (.single (gen (n + 1) h s) a) =
      altSum fun l => Finsupp.single (gen n (by omega) (K.δ l s)) a := by
  rw [Frame.boundary_single, eval_gen, eval_d]
  refine (map_altSum (AddMonoidHom.eval (N := (frame K).gen i →₀ A) a) _).trans ?_
  congr 1
  funext l
  rw [← eval_gen]
  exact Frame.eval_universal ..

lemma boundary_zero (g : i + 1 = j) (h : 0 = j)
    (c : (frame K).gen j →₀ A) : (frame K).boundary g c = 0 := by
  obtain rfl : i = Int.negSucc 0 := by omega
  exact Finsupp.ext (fun s => isEmptyElim s)

/-! ### Chains -/

abbrev chain (A : Type) [AddCommGroup A] (K : SSet.{0}) : Cx :=
  (frame K).chain A

lemma chain_isLE : (chain A K).IsLE 0 := by
  intro i hi
  refine ⟨fun _ _ => Finsupp.ext fun s => ?_⟩
  obtain ⟨n, h, _, _⟩ := exists_gen s
  omega

/-- Chain of an individual simplex. The index equality is due to
using cohomological indexing on chains. -/
def mk (n : ℕ) (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) :
    A →+ (chain A K).E i :=
  Finsupp.singleAddHom (gen n (by omega : (n : ℤ) = -i) s)

@[simp] lemma chainEq_mk (g : j + i = 0) (h : (n : ℤ) + i = 0)
    (s : K _⦋n⦌) (a : A) :
    (frame K).chainEq j g (mk n h s a) = Finsupp.single (gen n (by omega) s) a := by
  obtain rfl : j = -i := by omega
  rfl

lemma d_mk (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) + i = 0)
    (s : K _⦋n + 1⦌) (a : A) :
    (chain A K).d g (mk (n + 1) h s a) =
      altSum fun l => mk n (by omega) (K.δ l s) a :=
  boundary_gen (i := -j) (j := -i) (by omega) (by omega) s a

lemma chain_d_zero (g : i + 1 = j) (h : i = 0) (c : (chain A K).E i) :
    (chain A K).d g c = 0 :=
  (chain_isLE _ (by omega)).allEq _ _

@[elab_as_elim]
lemma induction {motive : (chain A K).E i → Prop} (c : (chain A K).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (mk : ∀ (n : ℕ) (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) (a : A), motive (mk n h s a)) :
    motive c := by
  refine Finsupp.induction_linear (motive := motive) c zero add ?_
  intro s a
  obtain ⟨n, h, t, rfl⟩ := exists_gen s
  exact mk n (by omega) t a

@[elab_as_elim]
lemma inductionAt (n : ℕ) (h : (n : ℤ) + i = 0) {motive : (chain A K).E i → Prop}
    (c : (chain A K).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (mk : ∀ (s : K _⦋n⦌) (a : A), motive (mk n h s a)) :
    motive c := by
  refine induction c zero add ?_
  intro m hm
  obtain rfl : m = n := by omega
  exact mk

section

variable {D : Type*} [AddCommGroup D]

def liftAt (n : ℕ) (h : (n : ℤ) + i = 0) (f : K _⦋n⦌ → A →+ D) :
    (chain A K).E i →+ D :=
  Finsupp.liftAddHom fun s => f ((gen n (by omega : (n : ℤ) = -i)).symm s)

@[simp] lemma liftAt_mk (h : (n : ℤ) + i = 0) (f : K _⦋n⦌ → A →+ D)
    (s : K _⦋n⦌) (a : A) :
    liftAt n h f (mk n h s a) = f s a := by
  let e := gen (K := K) n (by omega : (n : ℤ) = -i)
  exact (Finsupp.liftAddHom_apply_single (fun t => f (e.symm t)) (e s) a).trans
    (by rw [e.symm_apply_apply])

def lift (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → K _⦋n⦌ → A →+ D) :
    (chain A K).E i →+ D :=
  if h : i ≤ 0 then
    liftAt (-i).toNat (by omega) (f _ (by omega))
  else 0

@[simp] lemma lift_mk (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → K _⦋n⦌ → A →+ D)
    (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) (a : A) :
    lift f (mk n h s a) = f n h s a := by
  obtain rfl : n = (-i).toNat := by omega
  rw [lift, dite_eq_left (by omega), liftAt_mk]

end

/-- The chain map of a simplicial map. -/
def push (A : Type) [AddCommGroup A] (f : K ⟶ L) : chain A K ⟶ₖ chain A L :=
  (frameMap f).chainMap A

@[simp] lemma push_id : push A (𝟙 K) = Cx.Hom.id _ := by
  rw [push, frameMap_id, Frame.Hom.id_chainMap]

@[simp] lemma push_comp (f : K ⟶ L) (g : L ⟶ M) :
    push A (f ≫ g) = (push A g).comp (push A f) := by
  rw [push, frameMap_comp, Frame.Hom.comp_chainMap]
  rfl

@[simp] lemma push_mk (f : K ⟶ L) (h : (n : ℤ) + i = 0)
    (s : K _⦋n⦌) (a : A) :
    (push A f).f i (mk n h s a) = mk n h (f.app _ s) a :=
  push_gen f (by omega : (n : ℤ) = -i) s a

@[simp] lemma chainPost_mk (f : A →+ B) (h : (n : ℤ) + i = 0)
    (s : K _⦋n⦌) (a : A) :
    ((frame K).chainPost f).f i (mk n h s a) = mk n h s (f a) :=
  (frame K).coeff_single f (gen n (by omega : (n : ℤ) = -i) s) a

end SS

/-! ## Singular chains -/

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev frame (X : Type) [TopologicalSpace X] := SS.frame (sing X)

def frameMap (f : C(X, Y)) : frame X ⟶ frame Y := SS.frameMap (singMap f)

@[simp] lemma frameMap_pull (f : C(X, Y)) : (frameMap f).pull A = pull A f := rfl

@[simp] lemma frameMap_id : frameMap (ContinuousMap.id X) = 𝟙 _ :=
  SS.frameMap_id

@[simp] lemma frameMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    frameMap (g.comp f) = frameMap f ≫ frameMap g :=
  SS.frameMap_comp (singMap f) (singMap g)

/-- Generator of the frame of singular chains. -/
def gen (n : ℕ) (h : (n : ℤ) = i) : C(simplex n, X) ≃ (frame X).gen i :=
  SS.gen (K := sing X) n h

lemma exists_gen (s : (frame X).gen i) :
    ∃ (n : ℕ) (h : (n : ℤ) = i) (t : C(simplex n, X)), gen n h t = s :=
  SS.exists_gen s

@[simp] lemma eval_gen (h : (n : ℤ) = i) (x : (cochain A X).E i) (s : C(simplex n, X)) :
    (frame X).eval x (gen n h s) = eval n h x s :=
  SS.eval_gen h x s

@[simp] lemma push_gen (f : C(X, Y)) (h : (n : ℤ) = i)
    (s : C(simplex n, X)) (a : A) :
    (frameMap f).push (.single (gen n h s) a) =
      .single (gen n h (f.comp s)) a :=
  SS.push_gen (singMap f) h s a

lemma boundary_gen (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) = j)
    (s : C(simplex (n + 1), X)) (a : A) :
    (frame X).boundary g (.single (gen (n + 1) h s) a) =
      altSum fun l => Finsupp.single (gen n (by omega) (s.comp (face l))) a :=
  SS.boundary_gen (K := sing X) g h s a

/-- Singular chains in cohomological indexing (degrees negated). -/
abbrev chain (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] : Cx :=
  SS.chain A (sing X)

/-- Singular homology (ordinary indexing, extended over the integers). -/
abbrev homology (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (i : ℤ) :=
  (chain A X).H (-i)

/-- Generator of singular chains. -/
def chainGen (n : ℕ) (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) :
    A →+ (chain A X).E i :=
  SS.mk (K := sing X) n h s

lemma chain_isLE : (chain A X).IsLE 0 := SS.chain_isLE

@[simp] lemma chainEq_chainGen (g : j + i = 0) (h : (n : ℤ) + i = 0)
    (s : C(simplex n, X)) (a : A) :
    (frame X).chainEq j g (chainGen n h s a) =
      Finsupp.single (gen n (by omega) s) a :=
  SS.chainEq_mk (K := sing X) g h s a

lemma d_chainGen (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) + i = 0)
    (s : C(simplex (n + 1), X)) (a : A) :
    (chain A X).d g (chainGen (n + 1) h s a) =
      altSum fun l => chainGen n (by omega) (s.comp (face l)) a :=
  SS.d_mk (K := sing X) g h s a

lemma chain_d_zero (g : i + 1 = j) (h : i = 0) (c : (chain A X).E i) :
    (chain A X).d g c = 0 := SS.chain_d_zero g h c

@[elab_as_elim]
lemma chainInduction {motive : (chain A X).E i → Prop} (c : (chain A X).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (gen : ∀ (n : ℕ) (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) (a : A),
      motive (chainGen n h s a)) :
    motive c :=
  SS.induction (motive := motive) c zero add gen

@[elab_as_elim]
lemma chainInductionAt (n : ℕ) (h : (n : ℤ) + i = 0) {motive : (chain A X).E i → Prop}
    (c : (chain A X).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (gen : ∀ (s : C(simplex n, X)) (a : A), motive (chainGen n h s a)) :
    motive c :=
  SS.inductionAt (motive := motive) n h c zero add gen

section

variable {D : Type*} [AddCommGroup D]

def chainLift (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → C(simplex n, X) → A →+ D) :
    (chain A X).E i →+ D :=
  SS.lift (K := sing X) f

@[simp] lemma chainLift_chainGen (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → C(simplex n, X) → A →+ D)
    (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) (a : A) :
    chainLift f (chainGen n h s a) = f n h s a :=
  SS.lift_mk (K := sing X) f h s a

def chainLiftAt (n : ℕ) (h : (n : ℤ) + i = 0) (f : C(simplex n, X) → A →+ D) :
    (chain A X).E i →+ D :=
  SS.liftAt (K := sing X) n h f

@[simp] lemma chainLiftAt_chainGen (h : (n : ℤ) + i = 0) (f : C(simplex n, X) → A →+ D)
    (s : C(simplex n, X)) (a : A) :
    chainLiftAt n h f (chainGen n h s a) = f s a :=
  SS.liftAt_mk (K := sing X) h f s a

end

/-- Pushforward of singular chains. -/
def push (A : Type) [AddCommGroup A] (f : C(X, Y)) : chain A X ⟶ₖ chain A Y :=
  SS.push A (singMap f)

lemma push_def (f : C(X, Y)) : push A f = (frameMap f).chainMap A := rfl

@[simp] lemma push_id : push A (ContinuousMap.id X) = Cx.Hom.id _ := SS.push_id

@[simp] lemma push_comp (g : C(Y, Z)) (f : C(X, Y)) :
    push A (g.comp f) = (push A g).comp (push A f) :=
  SS.push_comp (singMap f) (singMap g)

@[simp] lemma push_chainGen (f : C(X, Y)) (h : (n : ℤ) + i = 0)
    (s : C(simplex n, X)) (a : A) :
    (push A f).f i (chainGen n h s a) = chainGen n h (f.comp s) a :=
  SS.push_mk (singMap f) h s a

@[simp] lemma chainPost_chainGen (f : A →+ B) (h : (n : ℤ) + i = 0)
    (s : C(simplex n, X)) (a : A) :
    ((frame X).chainPost f).f i (chainGen n h s a) = chainGen n h s (f a) :=
  SS.chainPost_mk (K := sing X) f h s a

end OAI.NumberTheory.Transcendence.Betti
