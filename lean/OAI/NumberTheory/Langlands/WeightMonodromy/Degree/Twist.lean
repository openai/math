module

public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic

/-!
# Agreement of twisted labels
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}

/-- Abbreviation for the reference hypotheses. -/
structure HY (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
    (E : IntermediateField ℚ (AlgClosure ℚ)) : Prop where
  ok : X.TraceOK
  recd : ∃ β, X.Recognized ι E β

def twist (ι : AlgClosure ℚ →+* QpBar p) (σ : Gal(AlgClosure ℚ/E)) :
    AlgClosure ℚ →+* QpBar p :=
  ι.comp σ.toAlgHom.toRingHom

/-- The match of a label under Galois action. -/
structure Pair (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
    (σ : Gal(AlgClosure ℚ/E)) (V W : FRep (QpBar p) (AbsGal F)) : Prop where
  left : X.TensorGenerated V
  right : X.TensorGenerated W
  trace : V.SameTrace ι W (twist ι σ)

/-- Compatibility of two Galois actions on traces at a given element. -/
def Agree (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
    (σ τ : Gal(AlgClosure ℚ/E)) (g : AbsGal F) : Prop :=
  ∀ ⦃V W Z⦄, Pair X ι σ V W → Pair X ι τ V Z → W.char g = Z.char g

/-- Good Frobenius (including conjugates). -/
def Good (X : FRep (QpBar p) (AbsGal F)) (g : AbsGal F) : Prop :=
  ∃ v, X.BigGood v ∧ ∃ a, g = a * v.aFrob * a⁻¹

theorem Good.roots {g : AbsGal F} (hg : Good X g) (h : HY X ι E) :
    RootsOver ι E (X.roots g) := by
  obtain ⟨v, hv, a, rfl⟩ := hg
  rw [roots_conj]
  exact h.recd.choose_spec.roots hv

theorem twist_eq (σ : Gal(AlgClosure ℚ/E)) {x} (hx : x ∈ E) : twist ι σ x = ι x :=
  congrArg ι (σ.commutes (⟨x,hx⟩ : E))

theorem Pair.iso {Y : FRep (QpBar p) (AbsGal F)}
    (p : Pair X ι σ V W) (e : X.Iso Y) : Pair Y ι σ V W :=
  ⟨e.symm.tensorGenerated.trans p.left, e.symm.tensorGenerated.trans p.right, p.trace⟩

theorem Agree.iso {Y : FRep (QpBar p) (AbsGal F)} {g}
    (a : Agree X ι σ τ g) (e : X.Iso Y) : Agree Y ι σ τ g :=
  fun _ _ _ b c => a (b.iso e.symm) (c.iso e.symm)

variable [TraceTheorem]

theorem HY.matchTwist (h : HY X ι E) (σ : Gal(AlgClosure ℚ/E)) :
    X.JordanMatch ι X (twist ι σ) :=
  LabelTheorem.compareLabels h.ok h.ok h.recd.choose_spec
    ((h.recd.choose_spec.traceField h.ok.finitelyRamified).sameTrace_of_agree
      (fun _ hx => twist_eq σ hx))

theorem HY.tok (h : HY X ι E) : X.TensorOK := (h.matchTwist 1).left

theorem HY.pair (h : HY X ι E) (σ : Gal(AlgClosure ℚ/E)) (v : X.TensorGenerated V) :
    ∃ W, Pair X ι σ V W := by
  obtain ⟨W,w,a⟩ := (h.matchTwist σ).forth v
  exact ⟨W,v,w,a⟩

theorem Pair.unique {V' W' : FRep (QpBar p) (AbsGal F)}
    (a : Pair X ι σ V W) (h : HY X ι E) (b : Pair X ι σ V' W') (e : V.Iso V') :
    W.Iso W' :=
  h.tok.unique a.right b.right ((a.trace.congr e (.refl _)).symm.trans b.trace)

theorem Pair.read (a : Pair X ι σ V W) (h : HY X ι E)
    {g} (hg : Good X g) (n : ℕ) :
    ∃ t, V.char (g^n) = ι t ∧ W.char (g^n) = ι (σ t) := by
  obtain ⟨v,hv,b,rfl⟩ := hg
  rw [← V.sum_roots, ← W.sum_roots, roots_pow, roots_pow, roots_conj, roots_conj]
  exact (((h.matchTwist σ).jordan a.left a.right a.trace v hv hv).roots.pow n).sum

variable {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)

theorem HY.res (h : HY X ι E) : HY (X.galRes f) ι E :=
  ⟨h.ok.galRes f, _, RecognitionTheorem.galRes h.ok h.recd.choose_spec f⟩

theorem Pair.res (a : Pair X ι σ V W) (h : HY X ι E) :
    Pair (X.galRes f) ι σ (V.galRes f) (W.galRes f) :=
  ⟨a.left.comp _, a.right.comp _, a.trace.galRes f
    (h.tok.ok a.left).2 (h.tok.ok a.right).2⟩

theorem agree_pull (h : HY X ι E) {g} (a : Agree (X.galRes f) ι σ τ g) :
    Agree X ι σ τ (f.galMap g) :=
  fun _ _ _ b c => a (b.res f h) (c.res f h)

/-- Labels descend from extension. -/
def Descend (X : FRep (QpBar p) (AbsGal F)) (f : ClosureHom F K) : Prop :=
  ∀ ⦃V⦄, (X.galRes f).TensorGenerated V →
    ∃ U, X.TensorGenerated U ∧ V.Iso (U.galRes f)

theorem agree_push (h : HY X ι E) (hf : Descend X f)
    {g} (a : Agree X ι σ τ (f.galMap g)) : Agree (X.galRes f) ι σ τ g := by
  intro V W Z b c
  obtain ⟨U,u,e⟩ := hf b.left
  obtain ⟨W',b'⟩ := h.pair σ u
  obtain ⟨Z',c'⟩ := h.pair τ u
  rw [(b.unique (h.res f) (b'.res f h) e).char, (c.unique (h.res f) (c'.res f h) e).char]
  exact a b' c'
