module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.DetectorAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Rack

/-!
# Testing disjointness at neighborhoods

A probe tests a scalar value of a reduced lift on a neighborhood,
with disjointness for lifts from disjoint columns. Thus we can
speak of a vector of probe values, and consider coordinatewise
disjointness. This doesn't use any weights or measurement technology;
it's defined directly on the diagram.

Having enough probes to separate weights of presented lifts on
total-column neighborhoods yields the lattice detector property
(see `Displays`).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Forms Sites Filter Topology

variable {k : Type} [Field k] [Points k] {D : Display k}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : Type} [AddCommGroup V] [Module ℝ V] [Lattice V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (U : Setup D V) (h : H →ₗ[ℝ] Γₘ U.family.O)
  (wT : PSquare ℝ H →L[ℝ] W) (wP : V →ₗ[ℝ] W)


/-- Tensor entry at a test. -/
abbrev ticket (X : D.Test) : PSquare ℝ H →ₗ[ℝ] VAt U.ts X :=
  (Γₘ.eval X).comp (U.family.pattern h)

omit [AddCommGroup V] [Module ℝ V] [Lattice V] in
lemma ticket_nat {X Y} (f : X ⟶ Y) (t) :
    resm _ f (U.ticket h Y t) = U.ticket h X t := Γₘ.natural ..

variable {U h} {C : Rack D} {ξ : C.whole.base.space}

/-- Actual presentation. -/
def Raw {X} (x : VAt (U.Lo h) X) : Prop :=
  U.ext.Presented (U.ticket h X x.val.1.1) x.val.1.2 x.val.2

lemma raw_res {X Y} (f : X ⟶ Y) {x : VAt (U.Lo h) Y} (hx : Raw x) :
    Raw (resm _ f x) := by
  unfold Raw at *
  rw [← ticket_nat U h f]
  exact hx.res f

lemma locally_raw {Y} (x : VAt (U.Lo h) Y) :
    Locally Y (fun _ f => Raw (resm _ f x)) :=
  ((U.red.mem_lsub _).mp x.property).mono fun _ f hx => by
    rw [Raw,← ticket_nat U h f]
    exact hx.1


open Rack
variable (U h)

/-- Probe at a seat. -/
structure Probe (l : C.Seat ξ) where
  test : VAt (U.Lo h) l.X →ₗ[ℝ] ℝ
  disjoint {i j} (hi : i ≤ l) (hj : j ≤ l) :
    Disjoint i.S.val j.S.val →
    ∀ x y, test (resm _ (edge hi) x) = 0 ∨ test (resm _ (edge hj) y) = 0

/-- Probe separation condition at a seat. -/
def Separating (l : C.Seat ξ) : Prop :=
  ∀ x, Raw x → (∀ p : U.Probe h l, p.test x = 0) → wT x.val.1.1 = wP x.val.1.2

/-- Eventual disjointness. -/
def relation (i : C.Seat ξ) (x y : VAt (U.Lo h) i.X) : Prop :=
  ∀ᶠ l in atTop, ∀ (hi : i ≤ l) (p : U.Probe h l),
    p.test (resm _ (edge hi) x) = 0 ∨ p.test (resm _ (edge hi) y) = 0


lemma res_twice {i j l : C.Seat ξ} (a : i ≤ j) (b : j ≤ l) (x : VAt (U.Lo h) i.X) :
    resm _ (edge b) (resm _ (edge a) x) = resm _ (edge (a.trans b)) x := by
  rw [edge_trans a b,resm_comp_apply]


lemma relation_res {i j : C.Seat ξ} (a : i ≤ j) (x y) :
    U.relation h j (resm _ (edge a) x) (resm _ (edge a) y) ↔
    U.relation h i x y := by
  apply eventually_congr
  filter_upwards [eventually_ge_atTop j] with l b
  constructor
  · intro H _ p
    have t := H b p
    rw [res_twice,res_twice] at t; exact t
  · intro H _ p
    rw [res_twice,res_twice]
    exact H _ p

variable (ξ) [IsSite D]

/-- Column relation. -/
def perp : Hyper.Perp (C.columns ξ) (U.loSys h) where
  rel := U.relation h
  zero i y := Eventually.of_forall (fun _ _ p => Or.inl (by rw [map_zero,map_zero]))
  symm h := Eventually.mono h (fun _ hl a p => (hl a p).symm)
  add h h' := Eventually.mp h (Eventually.mono h' (fun _ hl' hl a p => by
    rw [map_add,map_add]
    rcases hl a p with hv | hv
    · rw [hv,zero_add]; exact hl' a p
    · exact .inr hv))
  smul r h := Eventually.mono h (fun _ hl a p => by
    rw [map_smul,map_smul]
    exact (hl a p).imp_left (by intro hv; rw [hv,smul_zero]))
  refine := U.relation_res h
  disjoint a b d x y := Eventually.of_forall (fun _ e p => by
    change p.test (resm _ _ (resm _ (edge a) x)) = 0 ∨ p.test (resm _ _ (resm _ (edge b) y)) = 0
    rw [res_twice,res_twice]
    exact p.disjoint _ _ d x y)


/-- Lattice detector, expressed on representatives.

Take as real vector lattice germs of probe values (modulo eventual
equality in `l`, tested on all probes there). A lift at `i` gives
a germ by taking the values on the restricted lift whenever `i ≤ l`,
i.e., eventually. Thus linear with refinement compatibility; disjointness
means precisely `relation` and holds for disjoint columns. The property
says that zero germ implies weight zero.
-/
def Displays : Prop :=
  ∀ i : C.Seat ξ, ∀ x, U.relation h i x x → wT x.val.1.1 = wP x.val.1.2

variable {U h wT wP}

lemma displays
    (hp : ∀ i : C.Seat ξ, i.S = Sect.total → U.Separating h wT wP i) :
    U.Displays (C := C) h wT wP ξ := by
  intro i x hx
  have : Nonempty (C.Seat ξ) := ⟨i⟩
  obtain ⟨j,a,_,raw⟩ := refine_local (i := i) (locally_raw x)
  obtain ⟨k,hx⟩ := eventually_atTop.mp hx
  obtain ⟨l,b,c,e⟩ := common_total j k

  have hr := raw_res (edge b) raw
  rw [res_twice] at hr
  exact hp l e _ hr (fun p => or_self_iff.mp (hx l c _ p))

variable (U h wT)

/-- Tool for `Detective` with literal vector-valued detector formulation. -/
structure Illuminates (Y : D.Test) : Prop where
  forms : Function.Injective (U.family.atO h Y)
  patterns : Function.Injective (U.family.pattern h)
  displays (wP : V →ₗ[ℝ] W) : U.Alibi Y h wT wP → U.Displays (C := C) h wT wP ξ

variable {U h wT ξ}

lemma Illuminates.detective {Y}
    (l : U.Illuminates h wT (C := C) ξ Y) : U.Detective Y h wT :=
  ⟨l.forms, l.patterns, fun wP ha => ⟨_,U.perp h ξ,l.displays wP ha⟩⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
