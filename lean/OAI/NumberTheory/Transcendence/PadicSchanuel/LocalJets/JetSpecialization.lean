module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.Specialization
public import OAI.RingTheory.TruncatedJet

/-!
# Specializing truncated jets

A jet specializes at a place when each coefficient of its truncated
representative polynomial specializes. For a finite set of variables and a
fixed truncation degree, any such jet can be represented by a corresponding
sequence of polynomials.
-/

@[expose] public noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags RZ Filter

variable {ι F σ κ : Type*} {r : ℕ} {u : Ultrafilter ι} [Field F]

/-- Coefficientwise through a place. -/
def MapsJetSeq (p : Place (UltraGerm u ℂ) F) (x : ι → Jet σ r ℂ) (a : Jet σ r F) : Prop :=
  ∀ d, MapsSeq p (fun i => Jet.coeff d (x i)) (Jet.coeff d a)

lemma maps_jetResidue (p : Place (UltraGerm u ℂ) F) (X : Jet σ r (sequenceRing p)) :
    MapsJetSeq p (fun i => Jet.map (sequenceEval p i) X) (Jet.map (sequenceResidue p) X) := by
  intro d
  simp only [Jet.coeff_map]
  exact maps_sequenceResidue p (Jet.coeff d X)

variable {p : Place (UltraGerm u ℂ) F}

lemma MapsPolySeq.mk {f : ι → MvPolynomial σ ℂ} {g : MvPolynomial σ F}
    (h : MapsPolySeq p f g) (r : ℕ) :
    MapsJetSeq p (fun i => Jet.mk r (f i)) (Jet.mk r g) := by
  intro d
  by_cases hd : d.degree ≤ r
  · simpa only [Jet.coeff_mk hd] using h d
  · simp only [Jet.coeff_eq_zero hd]
    exact MapsSeq.zero p

namespace MapsJetSeq

variable {x y : ι → Jet σ r ℂ} {a b : Jet σ r F}

lemma unique (h : MapsJetSeq p x a) (k : MapsJetSeq p x b) : a = b :=
  Jet.ext fun d _ => (h d).unique (k d)

lemma congr (h : MapsJetSeq p x a) (e : x =ᶠ[u] y) : MapsJetSeq p y a :=
  fun d => (h d).congr <| e.mono fun _ hi => congrArg _ hi

lemma of_distance (h : MapsJetSeq p x a)
    (k : MapsJetSeq p (fun i => y i - x i) 0) : MapsJetSeq p y a := by
  intro d
  apply (h d).of_distance
  simpa only [map_sub, map_zero] using k d

lemma constant (h : MapsJetSeq p x a) :
    MapsSeq p (fun i => Jet.constant (x i)) (Jet.constant a) := by
  simpa only [Jet.coeff_zero] using h 0

lemma zero : MapsJetSeq p (fun _ => 0) (0 : Jet σ r F) := by
  simpa only [map_zero] using maps_jetResidue p (0 : Jet σ r (sequenceRing p))

lemma one : MapsJetSeq p (fun _ => 1) (1 : Jet σ r F) := by
  simpa only [map_one] using maps_jetResidue p (1 : Jet σ r (sequenceRing p))

lemma neg (h : MapsJetSeq p x a) : MapsJetSeq p (fun i => -x i) (-a) := by
  intro d
  simp only [map_neg]
  exact (h d).neg

lemma add (h : MapsJetSeq p x a) (k : MapsJetSeq p y b) :
    MapsJetSeq p (fun i => x i + y i) (a + b) := by
  intro d
  simp only [map_add]
  exact (h d).add (k d)

lemma sub (h : MapsJetSeq p x a) (k : MapsJetSeq p y b) :
    MapsJetSeq p (fun i => x i - y i) (a - b) := by
  intro d
  simp only [map_sub]
  exact (h d).sub (k d)

lemma smul {z : ι → ℂ} {c : F} (h : MapsJetSeq p x a) (hz : MapsSeq p z c) :
    MapsJetSeq p (fun i => z i • x i) (c • a) := by
  intro d
  simp only [map_smul, smul_eq_mul]
  exact hz.mul (h d)

lemma scalar {z : ι → ℂ} {c : F} (hz : MapsSeq p z c) :
    MapsJetSeq p (fun i => algebraMap ℂ _ (z i)) (algebraMap F (Jet σ r F) c) := by
  obtain ⟨z₀, rfl, rfl⟩ := hz.lift
  simpa only [Jet.map_algebraMap] using maps_jetResidue p (algebraMap (sequenceRing p) (Jet σ r (sequenceRing p)) z₀)

lemma var (j : σ) : MapsJetSeq p (fun _ => Jet.X r j) (Jet.X r j) := by
  simpa only [Jet.map_X] using maps_jetResidue p (Jet.X r j)

lemma expCoordinate [CharZero F] {z : ι → σ → ℂ} {w : σ → F} {t : ι → ℂ} {τ : F}
    (ht : MapsSeq p t τ) (hz : ∀ j, MapsSeq p (fun i => z i j) (w j))
    (r : ℕ) (j : σ) :
    MapsJetSeq p (fun i => Jet.expCoordinate r (t i) (z i) j) (Jet.expCoordinate r τ w j) := by
  obtain ⟨t₀, rfl, rfl⟩ := ht.lift
  obtain ⟨z₀, rfl, rfl⟩ := MapsSeq.lift_family hz
  let _ := sequenceAlgebra p
  simpa only [Jet.map_expCoordinate, Function.comp_def] using maps_jetResidue p (Jet.expCoordinate r t₀ z₀ j)

variable [Finite σ]

lemma repr (h : MapsJetSeq p x a) :
    MapsPolySeq p (fun i => Jet.repr (x i)) (Jet.repr a) := by
  intro d
  simpa only [Jet.coeff_repr] using h d

lemma of_mem (h : ∀ d, seqGerm u (fun i => Jet.coeff d (x i)) ∈ p.dom) :
    ∃ a, MapsJetSeq p x a := by
  have h' : ∀ d, seqGerm u (fun i => (Jet.repr (x i)).coeff d) ∈ p.dom := by
    simpa only [Jet.coeff_repr] using h
  obtain ⟨g, hg⟩ := MapsPolySeq.of_mem (fun i => Jet.totalDegree_repr (x i)) h'
  exact ⟨Jet.mk r g, by simpa only [Jet.mk_repr] using hg.mk r⟩

lemma lift (h : MapsJetSeq p x a) :
    ∃ X, x = (fun i => Jet.map (sequenceEval p i) X) ∧ a = Jet.map (sequenceResidue p) X := by
  obtain ⟨P, -, hx, ha⟩ := h.repr.lift (fun i => Jet.totalDegree_repr (x i))
  refine ⟨Jet.mk r P, funext fun i => ?_, ?_⟩
  · rw [Jet.map_mk, ← congrFun hx i, Jet.mk_repr]
  · rw [Jet.map_mk, ← ha, Jet.mk_repr]

lemma lift_family {x : ι → κ → Jet σ r ℂ} {a : κ → Jet σ r F}
    (h : ∀ j, MapsJetSeq p (fun i => x i j) (a j)) :
    ∃ X : κ → Jet σ r (sequenceRing p),
      x = (fun i j => Jet.map (sequenceEval p i) (X j)) ∧
      a = fun j => Jet.map (sequenceResidue p) (X j) := by
  choose X hx ha using fun j => (h j).lift
  exact ⟨X, funext fun i => funext fun j => congrFun (hx j) i, funext ha⟩

lemma mul (h : MapsJetSeq p x a) (k : MapsJetSeq p y b) :
    MapsJetSeq p (fun i => x i * y i) (a * b) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  obtain ⟨Y, rfl, rfl⟩ := k.lift
  simpa only [map_mul] using maps_jetResidue p (X * Y)

lemma pow (h : MapsJetSeq p x a) (n : ℕ) :
    MapsJetSeq p (fun i => x i ^ n) (a ^ n) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  simpa only [map_pow] using maps_jetResidue p (X ^ n)

lemma rename (h : MapsJetSeq p x a) (f : σ → κ) :
    MapsJetSeq p (fun i => Jet.rename f (x i)) (Jet.rename f a) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  simpa only [Jet.map_rename] using maps_jetResidue p (Jet.rename f X)

lemma subst [Finite κ] {z : ι → σ → Jet κ r ℂ} {w : σ → Jet κ r F}
    (h : MapsJetSeq p x a) (hz : ∀ j, MapsJetSeq p (fun i => z i j) (w j))
    (hz₀ : ∀ i j, Jet.constant (z i j) = 0) (hw₀ : ∀ j, Jet.constant (w j) = 0) :
    MapsJetSeq p (fun i => Jet.subst (z i) (hz₀ i) (x i)) (Jet.subst w hw₀ a) := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  obtain ⟨Z, rfl, rfl⟩ := lift_family hz
  have hZ (j) : Jet.constant (Z j) = 0 := by
    refine sequenceEval_ext p (fun i => ?_)
    rw [← Jet.constant_map, map_zero]
    exact hz₀ i j
  simpa only [Jet.map_subst] using maps_jetResidue p (Jet.subst Z hZ X)

end MapsJetSeq
end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
