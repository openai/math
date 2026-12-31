module

public import OAI.AlgebraicGeometry.Langlands.Ban
public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.MerEdge
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Canopies

Bookkeeping for arcs after a chain of reordering moves. Frames and lattices
are literal, pointwise. Even the moving meromorphic frames only have to
satisfy pointwise conditions, alongside admitting analytic lifts.

A canopy for a family of strings consists of reference meromorphic frames,
plus an optional path from the closing lattice (the spur). Accent of an arc
asserts the existence of nearby analytic meromorphic frames and a short
further path ending at an integral frame. The two bounds are the budget
`P` for all poles, and `r` for the relative errors and final path;
they can be decoupled, e.g. a plain arc through a reordered chamber can pay
a fixed budget for the poles but still have `r = 0`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open AlgebraicGeometry.Langlands

set_option autoImplicit false
open _root_.OAI.NumberTheory.Langlands.Witt

abbrev K (p : Nat.Primes) := Tilt p (Cp p)

structure Sheet (p : Nat.Primes) where
  A : Type
  [ring : NormedCommRing A]
  [alg : NormedAlgebra (K p) A]
  [ultra : IsUltrametricDist A]
  [complete : CompleteSpace A]
  [aff : Affinoid (K p) A]
  [nontriv : Nontrivial A]

attribute [instance] Sheet.ring Sheet.alg Sheet.ultra Sheet.complete Sheet.aff Sheet.nontriv

variable {p : Nat.Primes}

namespace Sheet
variable (X : Sheet p)

abbrev of (A : Type) [NormedCommRing A] [NormedAlgebra (K p) A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid (K p) A] [Nontrivial A] :
    Sheet p := ⟨A⟩

abbrev Pt := X.A →ₐ[K p] K p
abbrev coeff := MF p (Ban (K p) X.A)

def eval (z : X.Pt) : X.coeff →+* MF p (K p) :=
  MF.map _ (Ban.eval z).toRingHom (Ban.norm_eval_le z)

end Sheet

variable {D : Type} {X : Sheet p}
variable {n : ℕ} {E : Type}

abbrev Lat (p : Nat.Primes) (n : ℕ) (E : Type) :=
  Coset n E (WittVector p (unitBall (K p))) (Frame p (K p))

abbrev Mer (p : Nat.Primes) (n : ℕ) (E : Type) := Gauge n E (MF p (K p))

def Sheet.Analytic (X : Sheet p) (f : X.Pt → Mer p n E) :=
  ∃ g : Gauge n E X.coeff, ∀ z, Gauge.map (X.eval z) g = f z

structure Stroke (p : Nat.Primes) (n : ℕ) (E D : Type) where
  step : Step n E
  tag : StringTag p
  src : D → Lat p n E
  dst : D → Lat p n E
  mer : D → Mer p n E

namespace Stroke

variable (a : Stroke p n E D)

def voltage (d : D) := a.step.voltage a.tag (a.mer d)

structure Good (P : ℝ) : Prop where
  modifies (d) : a.step.Modifies a.tag.z (a.src d) (a.dst d)
  clean (d) : (a.mer d).Clean P
  renders (d) : a.step.Renders a.tag (a.mer d) (a.src d) (a.dst d)

def Trace (X : Sheet p) (P r : ℝ) (f : X.Pt → D) (ξ : X.Pt → ℝ) : Prop :=
  ∃ g : X.Pt → Mer p n E, X.Analytic g ∧
    ∀ z,
      (g z).Clean P ∧
      a.step.Renders a.tag (g z) (a.src (f z)) (a.dst (f z)) ∧
      a.step.Twin a.tag (a.mer (f z)) (g z) r ∧
      a.step.voltage a.tag (g z) = a.voltage (f z) + ξ z

end Stroke

def Walk : (D → Lat p n E) → List (Stroke p n E D) → (D → Lat p n E) → Prop
  | x, [], y => x = y
  | x, a :: l, y => x = a.src ∧ Walk a.dst l y

def Port (X : Sheet p) (r : ℝ) (N : ℕ) (x : X.Pt → Lat p n E) : Prop :=
  ∃ l : List (Stroke p n E X.Pt), l.length ≤ N ∧
    (∀ a ∈ l, a.Good r ∧ X.Analytic a.mer) ∧
    ∃ g : X.Pt → Gauge n E (Frame p (K p)),
      X.Analytic (fun z => Gauge.map MF.of (g z)) ∧ Walk x l (fun z => Coset.mk _ (g z))

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {l : S.Scope p}
  {q : l.Quake} {s : Bool}

/-- Reference data (pointwise); spur metadata fixed across the domain. -/
structure Canopy (_x : D → q.String s) where
  panel : (i : (q.profile s).Panel) → D → Mer p ((q.profile s).size i) ((q.profile s).Factors i)
  spur : List (Stroke p S.n S.Emb D)
  port : D → Lat p S.n S.Emb

namespace Canopy

variable {x : D → q.String s} (c : Canopy x)

def face (i : (q.profile s).Panel) :
    Stroke p ((q.profile s).size i) ((q.profile s).Factors i) D where
  step := (q.profile s).step i
  tag := q.tag ((q.arr s).panelEquiv i)
  src d := (x d).prev i
  dst d := (x d).post i
  mer := c.panel i

def volt (d : D) (i : S.clock.Panel) :=
  (c.face ((q.arr s).panelEquiv.symm i)).voltage d

structure Good (P : ℝ) (N : ℕ) : Prop where
  face (i) : (c.face i).Good P
  spur (a) : a ∈ c.spur → a.Good P
  walk : Walk (fun d => (x d).lat (Fin.last _)) c.spur c.port
  bound : c.spur.length ≤ N

structure Accent (X : Sheet p) (P r : ℝ) (N : ℕ) (f : X.Pt → D)
    (ξ : X.Pt → S.clock.Panel → ℝ) : Prop where
  face (i) : (c.face i).Trace X P r f fun z => ξ z ((q.arr s).panelEquiv i)
  spur (a) : a ∈ c.spur → ∃ v, a.Trace X P r f v
  arrival : Port X r N (c.port ∘ f)

end Canopy

variable {P P' r r' : ℝ} {N N' : ℕ} {a : Stroke p n E D}

lemma Stroke.Good.mono (h : a.Good P) (hp : P ≤ P') : a.Good P' :=
  ⟨h.modifies, fun d => ⟨(h.clean d).balanced, (h.clean d).pole.mono hp⟩, h.renders⟩

lemma Stroke.Trace.mono {f ξ} (h : a.Trace X P r f ξ) (hp : P ≤ P') (hr : r ≤ r') :
    a.Trace X P' r' f ξ := by
  obtain ⟨g, an, hg⟩ := h
  refine ⟨g, an, fun z => ?_⟩
  obtain ⟨cl, rend, ⟨e, eq, pole⟩, volt⟩ := hg z
  refine ⟨⟨cl.balanced, cl.pole.mono hp⟩, rend, ⟨e, eq, fun u i j ht => ?_⟩, volt⟩
  exact ⟨(pole _ _ _ ht).1.trans (Real.exp_le_exp.mpr hr),
    (pole _ _ _ ht).2.trans (Real.exp_le_exp.mpr hr)⟩

lemma Port.mono {x : X.Pt → Lat p n E} (h : Port X r N x) (hr : r ≤ r') (hn : N ≤ N') :
    Port X r' N' x := by
  obtain ⟨l, len, good, endpt⟩ := h
  exact ⟨l, len.trans hn, fun _ ha => ⟨(good _ ha).1.mono hr, (good _ ha).2⟩, endpt⟩

variable {x : D → q.String s} {c : Canopy x}

lemma Canopy.Good.mono (h : c.Good P N) (hp : P ≤ P') (hn : N ≤ N') : c.Good P' N' :=
  ⟨fun _ => (h.face _).mono hp, fun _ ha => (h.spur _ ha).mono hp, h.walk, h.bound.trans hn⟩

lemma Canopy.Accent.mono {f ξ} (h : c.Accent X P r N f ξ)
    (hp : P ≤ P') (hr : r ≤ r') (hn : N ≤ N') : c.Accent X P' r' N' f ξ :=
  ⟨fun _ => (h.face _).mono hp hr, fun _ ha => (h.spur _ ha).imp fun _ ht => ht.mono hp hr,
    h.arrival.mono hr hn⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
