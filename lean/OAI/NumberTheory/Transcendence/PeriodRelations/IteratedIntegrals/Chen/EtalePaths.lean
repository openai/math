module

public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.PathQuotient
public import OAI.NumberTheory.Transcendence.Arith.Galois
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-!
# Étale paths and conjugation

For semantics of displacement in Paper 5, we back the
identification of path Cell arithmetic with usual Galois
action on paths.

Here, definitions: for the arithmetic comparison over some
model over a number field. Geometric étale paths over qbar.
No background theorems assumed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.Et

open CategoryTheory AlgebraicGeometry Curves

variable {X : SchFT qbar}

structure Cover (X : SchFT qbar) where
  V : SchFT qbar
  f : V ⟶ X
  [fin : IsFinite f.hom]
  [et : Etale f.hom]

attribute [instance] Cover.fin Cover.et

namespace Cover

def Fiber (C : Cover X) (x : X.ratPt) := {u : C.V.ratPt // C.f.pt u = x}

variable {C D : Cover X} {x : X.ratPt}

def Fiber.val (u : C.Fiber x) : C.V.ratPt := u.1

lemma Fiber.eq (u : C.Fiber x) : C.f.pt u.val = x := u.2

lemma Fiber.ext {u v : C.Fiber x} (e : u.val = v.val) : u = v := Subtype.ext e

instance : TopologicalSpace (C.Fiber x) := ⊥
instance : DiscreteTopology (C.Fiber x) := ⟨rfl⟩

def push (g : C.V ⟶ D.V) (e : g ≫ D.f = C.f) (u : C.Fiber x) : D.Fiber x :=
  ⟨g.pt u.val, by rw [← SFT.pt_comp, e, u.eq]⟩

end Cover

/-- An étale path over qbar, between qbar points. -/
@[ext] structure Trail (x y : X.ratPt) where
  tr (C : Cover X) : C.Fiber x ≃ C.Fiber y
  natural {C D : Cover X} (g : C.V ⟶ D.V) (e : g ≫ D.f = C.f) (u : C.Fiber x) :
    tr D (Cover.push g e u) = Cover.push g e (tr C u)

variable {x y z : X.ratPt}

def Trail.trans (p : Trail x y) (q : Trail y z) : Trail x z where
  tr C := (p.tr C).trans (q.tr C)
  natural g e u := by simp only [Equiv.trans_apply, p.natural, q.natural]

def Trail.coord (p : Trail x y) (C : Cover X) : C.Fiber x → C.Fiber y := p.tr C

instance : TopologicalSpace (Trail x y) := .induced Trail.coord inferInstance

/-- Polynomial of degree < n (function on étale paths). -/
def DegreeLT {M : Type*} [AddCommGroup M] : ℕ → (Trail x y → M) → Prop
  | 0, f => ∀ p, f p = 0
  | n+1, f => ∀ q : Trail x x, DegreeLT n (fun p => f (q.trans p) - f p)

/-! ## Comparison with topological paths -/

abbrev paths (s : qbar →+* ℂ) (x y : X.ratPt) :=
  πpath (X.ratMap (Sp.pt s) x) (X.ratMap (Sp.pt s) y)

abbrev completion (s : qbar →+* ℂ) (x y : X.ratPt) :=
  ProPath (X.ratMap (Sp.pt s) x) (X.ratMap (Sp.pt s) y)

def Cover.inc (C : Cover X) (s : qbar →+* ℂ) (u : C.Fiber x) :
    ↥(C.f.pt ⁻¹' {X.ratMap (Sp.pt s) x}) :=
  ⟨C.V.ratMap (Sp.pt s) u.val, by rw [Set.mem_preimage, SFT.pt_ratMap, u.eq]; rfl⟩

/-- The path assignment to ordinary paths matches covering
monodromy. Unique when the covering and bijectivity hypotheses
hold. -/
def ByMonodromy (s : qbar →+* ℂ) (inc : paths s x y → Trail x y) : Prop :=
  ∀ (C : Cover X) (h : IsCoveringMap (C.f.pt : C.V.pt (Sp.pt s) → _))
    (u : C.Fiber x) (p : paths s x y),
    h.monodromy p (C.inc s u) = C.inc s ((inc p).tr C u)

/-- Comparison holds for X, embedding s. -/
def Compare (X : SchFT qbar) (s : qbar →+* ℂ) : Prop :=
  (∀ (C : Cover X), IsCoveringMap (C.f.pt : C.V.pt (Sp.pt s) → _) ∧
    ∀ x : X.ratPt, Function.Bijective (C.inc (x := x) s)) ∧
  ∀ x y : X.ratPt, ∃ e : completion s x y ≃ₜ Trail x y,
    ByMonodromy s (e ∘ ProPath.of)

/-! ## Galois -/

/-- Specify a number-field model. -/
structure Model (K : IntermediateField ℚ ℂ) [NumberField K] (X : SchFT qbar) where
  Y : SchFT K
  cart : SFT.Cart (Sp.map (inclQbar K).toRingHom) X Y

namespace Model

variable {K : IntermediateField ℚ ℂ} [NumberField K] (M : Model K X)

def Rational (x : X.ratPt) : Prop :=
  ∃ a : M.Y.ratPt, (SFT.Cart.base _).Comm M.cart (X.ratEquiv x) (M.Y.ratEquiv a)

abbrev Twist (g : GQ) (A B : SchFT qbar) :=
  SFT.Cart (Sp.map g.toAlgHom.toRingHom) B A

/-- The canonical identification X ≅ X^g over M, as a base change diagram. -/
def Canonical {g : GQ} (e : Twist g X X) : Prop :=
  e.hom ≫ M.cart.hom = M.cart.hom

/-- Square for conjugate points. -/
abbrev Match {A B : SchFT qbar} {g : GQ} (e : Twist g A B) (a : A.ratPt) (b : B.ratPt) :=
  (SFT.Cart.base _).Comm e (B.ratEquiv b) (A.ratEquiv a)

/-- q is the g-image of p if transport is compatible with
conjugating covers. (x,y defined over M.) -/
def Conjugate (g : GK K) (p q : Trail x y) : Prop :=
  ∀ (e : Twist g.1 X X), M.Canonical e →
  ∀ (C D : Cover X) (d : Twist g.1 C.V D.V), d.Comm e D.f C.f →
  ∀ (u : C.Fiber x) (v : D.Fiber x), Match d u.val v.val →
    Match d (p.tr C u).val (q.tr D v).val

/-- Backing for conjugation semantics. -/
def Action (x y : X.ratPt) : Prop :=
  ∀ (g : GK K),
    (∃! e : Twist g.1 X X, M.Canonical e) ∧
    (∀ e : Twist g.1 X X, M.Canonical e →
      Match e x x ∧ Match e y y ∧
      (∀ C : Cover X, ∃ (D : Cover X) (d : Twist g.1 C.V D.V), d.Comm e D.f C.f) ∧
      ∀ (C D : Cover X) (d : Twist g.1 C.V D.V), d.Comm e D.f C.f →
        ∀ (z : X.ratPt), Match e z z →
          ∃ iso : C.Fiber z ≃ D.Fiber z, ∀ u v, iso u = v ↔ Match d u.val v.val) ∧
    (∀ p : Trail x y, ∃! q, M.Conjugate g p q)

end Model

/-! ## Some topology -/

namespace Trail

open Topology

lemma coord_injective : Function.Injective (coord : Trail x y → _) :=
  fun _ _ h => by ext C u; exact congrFun (congrFun h C) u

lemma embedding : IsEmbedding (coord : Trail x y → _) :=
  ⟨⟨rfl⟩,coord_injective⟩

instance : T2Space (Trail x y) := embedding.t2Space

lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (f : Z → Trail x y) :
    Continuous f ↔ ∀ C u, Continuous fun z => (f z).tr C u := by
  rw [embedding.continuous_iff, continuous_pi_iff]
  exact forall_congr' fun _ => continuous_pi_iff

lemma continuous_tr (C) (u) : Continuous (fun p : Trail x y => p.tr C u) :=
  (continuous_iff id).mp continuous_id _ _

lemma continuous_trans :
    Continuous (fun p : Trail x y × Trail y z => p.1.trans p.2) := by
  rw [continuous_iff]
  intro C u
  change Continuous (fun p : Trail x y × Trail y z => p.2.tr C (p.1.tr C u))
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply (((continuous_tr C (p.1.tr C u)).comp continuous_snd).continuousAt).congr
  filter_upwards [((continuous_tr C u).comp continuous_fst).continuousAt.eventually
    (eventually_nhds_iff.mpr ⟨{p.1.tr C u},fun _ h => h,
      isOpen_discrete _, rfl⟩)] with q h
  exact congrArg (q.2.tr C) (Eq.symm h)

end Trail

lemma ByMonodromy.unique {s : qbar →+* ℂ} (hc : Compare X s)
    {f g : paths s x y → Trail x y} (hf : ByMonodromy s f) (hg : ByMonodromy s g) :
    f = g := by
  ext p C u
  have h := (hc.1 C).1
  exact ((hc.1 C).2 y).1 ((hf C h u p).symm.trans (hg C h u p))

lemma ByMonodromy.dense {s : qbar →+* ℂ} (hc : Compare X s)
    {f : paths s x y → Trail x y} (hf : ByMonodromy s f) : DenseRange f := by
  obtain ⟨e,he⟩ := hc.2 x y
  rw [hf.unique hc he]
  exact e.surjective.denseRange.comp ProPath.denseRange_of e.continuous

lemma ByMonodromy.trans {s : qbar →+* ℂ} (hc : Compare X s)
    {f : paths s x y → Trail x y} (hf : ByMonodromy s f)
    {g : paths s y z → Trail y z} (hg : ByMonodromy s g)
    {d : paths s x z → Trail x z} (hd : ByMonodromy s d)
    (p q) : (f p).trans (g q) = d (p.trans q) := by
  ext C u
  apply ((hc.1 C).2 z).1
  change C.inc s ((g q).tr C ((f p).tr C u)) = _
  have h := (hc.1 C).1
  rw [← hg C h, ← hf C h, ← hd C h]
  exact (Covering.action h).act_trans p q (C.inc s u) |>.symm

section poly
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M] [IsTopologicalAddGroup M]

lemma closed_degreeLT (n : ℕ) :
    IsClosed {f : Trail x y → M | DegreeLT n f} := by
  induction n with
  | zero =>
    simp only [DegreeLT, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_eq (continuous_apply p) continuous_const
  | succ n ih =>
    simp only [DegreeLT, Set.ofPred_forall]
    refine isClosed_iInter fun q =>
      ih.preimage (f := fun (f : Trail x y → M) p => f (q.trans p) - f p) ?_
    exact continuous_pi fun p => (continuous_apply _).sub (continuous_apply p)

lemma degreeLT_iff {s : qbar →+* ℂ} (hc : Compare X s)
    {inc : paths s x y → Trail x y} (hi : ByMonodromy s inc)
    (n : ℕ) {f : Trail x y → M} (hf : Continuous f) :
    DegreeLT n f ↔ TruncatedPath.DegreeLT n (f ∘ inc) := by
  induction n generalizing f with
  | zero =>
    rw [DegreeLT, TruncatedPath.DegreeLT]
    exact ⟨fun h _ => h _, fun h p => hi.dense hc |>.induction_on p
      (isClosed_eq hf continuous_const) h⟩
  | succ n ih =>
    rw [DegreeLT, TruncatedPath.DegreeLT]
    obtain ⟨g, hg⟩ : ∃ g : paths s x x → Trail x x, ByMonodromy s g :=
      by obtain ⟨e,h⟩ := hc.2 x x; exact ⟨_, h⟩
    have e (q : paths s x x) :
        DegreeLT n (fun p => f ((g q).trans p) - f p) ↔
          TruncatedPath.DegreeLT n (fun p => (f ∘ inc) (q.trans p) - (f ∘ inc) p) := by
      rw [ih (f := fun p => f ((g q).trans p) - f p) ((hf.comp (Trail.continuous_trans.comp
        (continuous_const.prodMk continuous_id))).sub hf)]
      simp only [Function.comp_def, hg.trans hc hi hi]
    refine ⟨fun h q => (e q).mp (h _), fun h q => ?_⟩
    refine (hg.dense hc).induction_on q ?_ (fun q => (e q).mpr (h q))
    exact (closed_degreeLT n).preimage
      (f := fun (q : Trail x x) p => f (q.trans p) - f p) (continuous_pi fun _ =>
        (hf.comp (Trail.continuous_trans.comp
          (continuous_id.prodMk continuous_const))).sub continuous_const)

end poly

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.Et
