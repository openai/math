module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Torsor
public import OAI.NumberTheory.Langlands.FiniteFrob
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Closed points and their Euler factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


open Function

/-- Periodic orbit. -/
abbrev Cycle {α : Type*} (f : α → α) :=
  {s : Set α // ∃ x, 0 < minimalPeriod f x ∧ s = Set.range fun n => f^[n] x}

namespace Cycle

variable {α : Type*} {f : α → α} (c : Cycle f)

def degree : ℕ := minimalPeriod f c.2.choose

lemma pos : 0 < c.degree := c.2.choose_spec.1

lemma nonempty : c.val.Nonempty := by
  rw [c.2.choose_spec.2]
  exact Set.range_nonempty _

variable {c}

lemma degree_eq {x} (hx : x ∈ c.val) : c.degree = minimalPeriod f x := by
  rw [c.2.choose_spec.2] at hx
  rcases hx with ⟨n,rfl⟩
  exact (minimalPeriod_apply_iterate
    ⟨_, c.2.choose_spec.1, isPeriodicPt_minimalPeriod ..⟩ n).symm

lemma card (c : Cycle f) : Nat.card c.val = c.degree := by
  obtain ⟨x,h,e⟩ := c.2
  have hx : x ∈ c.val := by rw [e]; exact ⟨0,rfl⟩
  let g (i : Fin (minimalPeriod f x)) : c.val :=
    ⟨f^[i.val] x, by rw [e]; exact ⟨i.val,rfl⟩⟩
  have b : Bijective g := by
    constructor
    · exact fun i j h => Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
        (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      rw [e] at hy
      obtain ⟨n,rfl⟩ := hy
      exact ⟨⟨_, Nat.mod_lt n h⟩,Subtype.ext iterate_mod_minimalPeriod_eq⟩
  rw [degree_eq hx, ← Nat.card_congr (Equiv.ofBijective g b), Nat.card_fin]

instance finite (c : Cycle f) : Finite c.val :=
  Nat.finite_of_card_ne_zero (by rw [c.card]; exact c.pos.ne')


lemma range_eq {x} (hx : x ∈ c.val) : c.val = Set.range (fun n => f^[n] x) := by
  let d : Cycle f := ⟨_, x, degree_eq hx ▸ c.pos, rfl⟩
  have h : d.val ⊆ c.val := by
    rintro _ ⟨n,rfl⟩
    rw [c.2.choose_spec.2] at hx ⊢
    obtain ⟨m,hx⟩ := hx
    exact ⟨n+m, by dsimp only at *; rw [iterate_add_apply, hx]⟩
  have e : Nat.card d.val = Nat.card c.val := by
    have hx' : x ∈ d.val := ⟨0,rfl⟩
    rw [d.card,c.card,degree_eq hx,degree_eq hx']
  exact (Set.eq_of_subset_of_ncard_le h (by simpa using e.symm.le)).symm

end Cycle

namespace Special

variable {k : Type} [Field k]

abbrev Point (Ω : Type) [Field Ω] [Algebra k Ω] (X : Var k) :=
  Over.mk (sp (algebraMap k Ω)) ⟶ X.obj

variable {Ω : Type} [Field Ω] [Algebra k Ω] {X : Var k}

def act (σ : Ω ≃ₐ[k] Ω) (x : Point Ω X) : Point Ω X :=
  Over.homMk (sp σ ≫ x.left) (by
    erw [Category.assoc, Over.w]
    change sp _ ≫ sp _ = sp _
    rw [← sp_comp, show (σ : Ω →+* Ω).comp (algebraMap k Ω) = algebraMap k Ω from
      RingHom.ext σ.commutes])

variable [Finite k] [Algebra.IsAlgebraic k Ω]

def frob (x : Point Ω X) : Point Ω X := act (finiteFrob k Ω)⁻¹ x


lemma iterate (x : Point Ω X) (n : ℕ) :
    frob^[n] x = act ((finiteFrob k Ω)⁻¹ ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ']; rfl

lemma iterate_comp {Y : Var k} (x : Point Ω X) (f : X.obj ⟶ Y.obj) (n : ℕ) :
    frob^[n] (x ≫ f) = frob^[n] x ≫ f := by
  rw [iterate,iterate]; rfl

end Special
open Special

variable {k : Type} [Field k]
variable {Ω : Type} [Field Ω] [Algebra k Ω]

namespace Datum
variable (P : Datum k ℂ)

def π : P.total.obj ⟶ P.X.obj := Over.homMk P.T.π rfl

lemma over (g) : P.right g ≫ P.π = P.π := Over.OverMorphism.ext (P.T.over g)

lemma lift [IsAlgClosed Ω] (x : Point Ω P.X) : ∃ y, y ≫ P.π = x := by
  obtain ⟨y,e⟩ := P.T.fibers.lift x.left
  refine ⟨Over.homMk y ?_, Over.OverMorphism.ext e⟩
  change y ≫ P.T.π ≫ _ = _
  erw [← Category.assoc, e, Over.w]

lemma transport [IsAlgClosed Ω] (y z : Point Ω P.total) (e : y ≫ P.π = z ≫ P.π) :
    ∃! g, y ≫ P.right g = z := by
  obtain ⟨g,h,u⟩ := P.T.fibers.transport y.left z.left (congrArg Over.Hom.left e)
  exact ⟨g, Over.OverMorphism.ext h, fun a ha => u a (congrArg Over.Hom.left ha)⟩


variable [Finite k] [Algebra.IsAlgebraic k Ω]

/-- Possible Frobenius in G at the closed point, with choices of
its representative and a geometric lift. -/
def AtCycle (c : Cycle (frob (Ω:=Ω) (X:=P.X))) (g : P.G) : Prop :=
  ∃ y : Point Ω P.total, (y ≫ P.π) ∈ c.val ∧ frob^[c.degree] y = y ≫ P.right g

lemma exists_atCycle [IsAlgClosed Ω] (c) : ∃ g, P.AtCycle (Ω:=Ω) c g := by
  obtain ⟨x,hx⟩ := c.nonempty
  obtain ⟨y,rfl⟩ := P.lift x
  have h : y ≫ P.π = frob^[c.degree] y ≫ P.π := by
    rw [← iterate_comp, Cycle.degree_eq hx]
    exact (isPeriodicPt_minimalPeriod ..).eq.symm
  obtain ⟨g,hg,_⟩ := P.transport _ _ h
  exact ⟨g,y,hx,hg.symm⟩

end Datum

namespace CoeffSystem

variable [Finite k] (L : CoeffSystem k ℂ) [Algebra.IsAlgebraic k Ω]

variable (Ω) in
abbrev ClosedIndex := Σ i, Cycle (frob (Ω:=Ω) (X:=(L.obj i).X))

variable (Ω) in
def EulerFactor (c : L.ClosedIndex Ω) (p : Polynomial ℂ) : Prop :=
  ∃ g, (L.obj c.1).AtCycle c.2 g ∧
    p = (((L.obj c.1).U.ρ g).charpoly.reverse.comp (Polynomial.X ^ c.2.degree))

lemma exists_eulerFactor [IsAlgClosed Ω] (c) : ∃ p, L.EulerFactor Ω c p := by
  obtain ⟨g,hg⟩ := (L.obj c.1).exists_atCycle c.2
  exact ⟨_, g,hg,rfl⟩

end CoeffSystem

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
