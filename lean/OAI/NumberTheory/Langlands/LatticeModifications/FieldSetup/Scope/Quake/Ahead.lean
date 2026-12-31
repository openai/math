module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Loupe
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Box

/-!
# Accuracy paid for by a cone margin

API. For boxes defined by the intrinsic `Loupe` tests, we want:

* ahead: owner's predecessor stays fixed through a depth strictly greater
  than any coordinate on the panel;
* exact representation of each panel relative to the fixed pivot,
  readable through that greater depth (`Writes`);
* contact with intrinsic string boxes in either order;
* equality with native string boxes for native readings with coordinates
  tied panel-by-panel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (q : l.Quake) {r : S.Reading}

/-- Tilt field used for axes. -/
abbrev Grain (p : Nat.Primes) := Tilt p (Cp p)

/-- Ordinary, or adjacent swap costing at most `c`. -/
def Toll (c : ℝ) : Prop :=
  0 ≤ c ∧ (q.shape.Ordinary ∨ ∃ i j, q.shape.Adjacent i j ∧
    ∃ t, Exchange.Separates (q.tag (.inl i)) (q.tag (.inl j)) t ∧ -Real.log ‖t‖ ≤ c)

/-- Axis spread of vertex depths on a given side (ignore initial vertex). -/
def outDepth (s : Bool) (d : (q.profile s).BoxIdx → ℝ) (i : S.clock.Osc) :=
  d ((q.profile s).outIdx ((q.arr s).panelEquiv.symm i.1))

variable {q}

namespace Loupe

/-- Sample in the shell, attaining every coordinate valuation exactly. -/
structure ExactDepth (X : q.Loupe r) (y : q.Pair) (z : S.clock.Osc → ℝ) : Prop where
  mem : y ∈ X.shell z
  upper (i) {t} (h : X.Hits y i t) : t ≤ z i

lemma ExactDepth.hits_iff {X : q.Loupe r} {y : q.Pair} {z}
    (h : X.ExactDepth y z) (i t) : X.Hits y i t ↔ t ≤ z i :=
  ⟨h.upper i, (h.mem.2 i).mono⟩

/-- Represent a modification exactly in an input frame fixed through `d`.
The shear coordinates also test intrinsic hits through that depth, and at
an attained strict-valued threshold agree with a scaled unit modulo the tag. -/
structure Writes (X : q.Loupe r) (y : q.Pair) (j : S.clock.Panel)
    (d : ℝ) (a : (q.shape.mark r j).UpperIdx → Ainf p) : Prop where
  pivot : ∃ f, Gauge.Congr (Tags.depth p (Grain p) d) (X.frame j) f ∧
    Coset.mk (Ainf p) f = y.prev r j ∧
    Coset.mk (Ainf p) ((q.shape.mark r j).ink f a *
      (q.shape.mark r j).diag (q.readTag r j)) = y.post r j
  hits (k) {t} (ht : 0 < t) (hd : t ≤ d) :
    X.Hits y ⟨j,k⟩ t ↔
      a (q.shape.markCoord r j k) ∈
        Ideal.span {(q.tag j).α} ⊔ Tags.integralDepth p (Grain p) t
  unit (k) {t : ℝ} (ht : 0 < t) (hd : t < d)
    (h : ∀ s, X.Hits y ⟨j,k⟩ s ↔ s ≤ t)
    (b : unitBall (Grain p)) (hb : ‖b‖ = Real.exp (-t)) :
    ∃ u : (Ainf p)ˣ, (q.tag j).α ∣ a (q.shape.markCoord r j k) - WittVector.teichmuller p b * u

lemma Writes.pre {X : q.Loupe r} {y j d a} (h : X.Writes y j d a) :
    Coset.Close (Tags.depth p (Grain p) d) (X.center.prev r j) (y.prev r j) := by
  obtain ⟨_, hc, hp, _⟩ := h.pivot
  rw [← hp, ← X.pre]
  exact Coset.close_mk_of_congr hc

end Loupe

variable (q)

/-- Accuracy and contact laws. -/
structure Ahead : Prop where
  ahead {c} (hc : q.Toll c) {r : S.Reading} {X : q.Loupe r} {y z} {g : ℝ} (hg : 0 ≤ g)
    (hz : q.shape.Clear r p ((p : ℝ) * c + g) z)
    (hy : y ∈ X.shell z) (i : S.clock.Osc) :
    ∃ a, X.Writes y i.1 (z i + g) a

  owned {r : S.Reading} {X : q.Loupe r} {y z} (hy : y ∈ X.shell z)
    (j : S.clock.Panel) {t : ℝ} (ht : 0 < t) (hz : ∀ k, t ≤ z ⟨j,k⟩) :
    Coset.Close (Tags.depth p (Grain p) t) (X.center.post r j) (y.post r j)

  coarse {c} (hc : q.Toll c) {r : S.Reading} {X : q.Loupe r} {y z}
    (hz : q.shape.Clear r p ((p : ℝ) * c) z)
    (hy : y ∈ X.shell z) (s : Bool) {t : ℝ} (ht : 0 < t) (hle : ∀ i, t + c ≤ z i) :
    Tags.String.Box (Tags.depth p (Grain p)) (fun _ ↦ t)
      (X.center.string s) (y.string s)

  terminal {c} (hc : q.Toll c) {r : S.Reading} {X : q.Loupe r} {y z}
    (hy : y ∈ X.shell z) (s : Bool)
    (hs : ∀ i j, q.shape.Adjacent i j → r (.inl (if s then j else i)) = s)
    {d} (hd : (q.profile s).Native p d)
    (hle : ∀ i, q.outDepth s d i + c ≤ z i) :
    Tags.String.Box (Tags.depth p (Grain p)) d (X.center.string s) (y.string s)

  native (s : Bool) (X : q.Loupe (fun _ ↦ s)) (y)
    {d} (hd : (q.profile s).Native p d) :
    y ∈ X.shell (q.outDepth s d) ↔
      Tags.String.Box (Tags.depth p (Grain p)) d (X.center.string s) (y.string s)
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
