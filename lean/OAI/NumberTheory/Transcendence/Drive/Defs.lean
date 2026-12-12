module

public import OAI.NumberTheory.Transcendence.Drive.AGL
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# A path-drive interface

Gate to translate by an integral vector in arbitrary polynomial registers.
This interface unifies the loop/path analytic inputs used by the circuits.

* `Vertex`: a matrix of periods and an integral Galois action.
* `Deck`: auxiliary labels required for accurate arithmetic simulation of
  translations in period coordinates. Includes a frame modulo `n` and local
  lifts of offsets to small tiles.
* `Gate`: transfer estimates from the path construction. Ideal simulation at
  the distinguished embedding; at much higher accuracy, localization into
  tiles with small rank loss. Galois equivariance permits using localized
  simulations at many embeddings.
* `Vertex.Ready`: existence with the scalability we need (the analytic
  proof uses an explicit-precision version of Cauchy matrices). This includes
  uniformity as all the finite parameters vary. As in the circuit methods,
  constants depending on *fixed* paths/vertices are harmless here.

Throughout, matrices act on columns and `P` sends Betti coordinates to de Rham.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

/-- A period matrix and an integral Galois action.
Continuity can be carried separately as `Continuous gal`. -/
@[ext]
structure Vertex (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] where
  P : GL ι ℂ
  gal : GK K →* GL ι ZHat

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The action mod n. -/
def Vertex.galMod (V : Vertex K ι) (n : ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal

/-- Transport to dR coordinates. -/
def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))

lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]

/-- The auxiliary sheets and labels, common to several gates. -/
structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ

attribute [instance] Deck.decEq Deck.fin Deck.ne

variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]

/-- Bounds on the polynomial representation used in a gate.
Variables include the inverse, so e.g. duals cause no difficulty here. -/
structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j

/-- Allowed integral translation vectors. -/
def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}

instance {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

namespace Deck

variable (D : Deck K ι n)

/-- Center of the tile. -/
def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h

structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b

/-- Sheets + jets + representation coordinates. -/
abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J

variable {m : ℕ}

/-- Galois covariance, formulated entrywise. -/
def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)

variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)

def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0

/-- After conjugation by the tile gauges, identity on the representation factor,
and preserving the center. -/
def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j

end Deck

/-- An arithmetic translation gate for `ρ`.
Parameters:
* `k` arbitrary fixed reference precision multiplier
* `c` cost constant
* `A` max localization/rank budget; also bounds translations
* `B` localization scales up to `A`; translation limited to `B` there
* `d` bounds representation
* `m` jet length -/
structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M

/-- `D` is a good deck enabling all the required gates. -/
structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)

/-- `c` works as cost constant at precision multiplier `k`. -/
def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A

/-- Drive readiness; if `Q`, quantitative thresholds. -/
def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c

variable {Q Q' : Prop}

lemma Vertex.HasDecks.mono {V : Vertex K ι} {k c : ℕ} (hv : V.HasDecks Q k c)
    (h : Q' → Q) : V.HasDecks Q' k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  exact ⟨D, { hd with quant := hd.quant ∘ h }⟩

lemma Vertex.Ready.mono {V : Vertex K ι} (hv : V.Ready Q)
    (h : Q' → Q) : V.Ready Q' := by
  intro k
  obtain ⟨c, hc, hv'⟩ := hv k
  exact ⟨c, hc, hv'.mono h⟩

end OAI.NumberTheory.Transcendence.Drive
