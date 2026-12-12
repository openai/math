module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame

/-!
# Naturality statements

*Arithmetic estimates* H.4. Coordinates change by relabeling; tensor factors.
Also ingredients for WindingLayout relabeling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
open MarkedSystems Matrix Equiv
open scoped Kronecker Matrix.Norms.L2Operator

variable {A G R U : Type} [CommRing A] [Group G] [Fintype G] [CommRing R]
  [Fintype U] [DecidableEq U]

section

variable (C : PuncturedLineData A) (T : Torsor C.B G)

/-- Laws at a point and in its Taylor expansions. -/
structure Live (f : Kit C T) (σ : qbar →+* R) (x : T →+* R) : Prop where
  sound : f.Sound (price σ x)
  deck (g) : f.Deck g (price σ x) (price σ (T.push g x))
  cut_ok (s : R) : f.Sound (cut C T σ x s)
  cut_deck (g) (s : R) :
    f.Deck g (cut C T σ x s) (cut C T σ (T.push g x) s)

variable {C T}

theorem Ready.live [Algebra ℚ A] {f : Kit C T} {b : A →+* qbar} {v : Bool}
    (h : Ready C T f b v) {σ : qbar →+* R} {x : T →+* R} (hx : LinesUp C T b v σ x) :
    Live C T f σ x :=
  ⟨(h _ _ hx).1, (h _ _ hx).2, h.sound_cut hx, h.deck_cut hx⟩

/-- A square frame as a Kit. -/
def Square.kit (s : Square T) : Kit C T where
  I := Unit
  mark := ()
  F _ g := [(1, s.F g)]
  F' _ g := [(1, s.F' g)]

@[simp] lemma Square.fee (s : Square T) (σ : qbar →+* R) (x : T →+* R) (i) (g) :
    price σ x (s.kit.F i g) = x (s.F g) := by simp [price, kit]

@[simp] lemma Square.fee' (s : Square T) (σ : qbar →+* R) (x : T →+* R) (i) (g) :
    price σ x (s.kit.F' i g) = x (s.F' g) := by simp [price, kit]

lemma Square.sound (s : Square T) (σ : qbar →+* R) (x : T →+* R) :
    s.kit.Sound (price σ x) := by
  classical
  have : Unique s.kit.I := inferInstanceAs (Unique Unit)
  exact {
    prod g := by simp [← map_mul, ← map_sum, s.prod, apply_ite x]
    aug i := by simp [← map_sum, s.aug, Subsingleton.elim i s.kit.mark]
    aug' i := by simp [← map_sum, s.aug', Subsingleton.elim i s.kit.mark]
  }

lemma Square.turns (s : Square T) (σ : qbar →+* R) (x : T →+* R) (g) :
    s.kit.Deck g (price σ x) (price σ (T.push g x)) := by
  constructor <;> intros <;> simp only [fee, fee', MarkedSystems.Torsor.push_apply, deck, deck']

lemma Square.live (s : Square T) (σ : qbar →+* R) (x : T →+* R) :
    Live C T s.kit σ x where
  sound := s.sound σ x
  deck := s.turns σ x
  cut_ok _ := s.sound ..
  cut_deck _ _ := by rw [cut, cut, slide_push]; apply s.turns

end

/-- Suppress size displays: tensor with the identity on modes. -/
def modes {V : Type} (d : ℕ) (M : Matrix U V R) : Matrix (U × Fin d) (V × Fin d) R :=
  M ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)

/-- Re-expression of a matrix when input coordinates change by
a and output coordinates change by b. -/
def turn (a b : Perm U) (d : ℕ) (M : Matrix (U × Fin d) (U × Fin d) R) :=
  reindex (b.prodCongr (.refl _)) (a.prodCongr (.refl _)) M

variable (C : PuncturedLineData A) (T : Torsor C.B G)

/-- Change laws for a step. -/
structure Moves (f : Kit C T) (σ : qbar →+* R) (x y : T →+* R)
    (n : Bool) (d m : ℕ) (ρ : G →* Perm U) : Prop where
  /-- Change of lift / spectator relabeling. -/
  pull (g h) (τ : Perm U) (hτ : ∀ k, τ * ρ k = ρ k * τ)
    (hx : Live C T f σ x) (hy : Live C T f σ y) :
    step C T f σ ρ (T.push g x) (T.push h y) n d m * modes d ((ρ g * τ).pmat R) =
      modes d ((ρ h * τ).pmat R) * step C T f σ ρ x y n d m
  /-- Deck law as reindexing. -/
  push (g h) (hx : Live C T f σ x) (hy : Live C T f σ y) :
    step C T f σ ρ (T.push g x) (T.push h y) n d m =
      turn (ρ g) (ρ h) d (step C T f σ ρ x y n d m)
  /-- Naturality. In particular, adding spectator labels (intertwine by
  inclusion into an individual spectator label). -/
  intertwine {V : Type} [Fintype V] [DecidableEq V]
    (θ : G →* Perm V) (P : Matrix V U R)
    (h : ∀ g, (θ g).pmat R * P = P * (ρ g).pmat R) :
    step C T f σ θ x y n d m * modes d P =
      modes d P * step C T f σ ρ x y n d m
  /-- Block identity criterion: suppose a factor carries a trivial
  action, expressed by injections I and projections P onto the other factor
  and matrix units I k * P j commuting with ρ.
  (Even allows splitting off just a summand.) Then the same matrix block
  appears at every diagonal position k, and off-diagonal blocks vanish. -/
  factor {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (I : W → Matrix U V R) (P : W → Matrix V U R)
    (split : ∀ i k, P i * I k = if i = k then 1 else 0)
    (comm : ∀ k j g, (ρ g).pmat R * (I k * P j) = I k * P j * (ρ g).pmat R)
    (i k j : W) :
    let M := step C T f σ ρ x y n d m
    modes d (P i) * M * modes d (I k) =
      if i = k then modes d (P j) * M * modes d (I j) else 0
  trivial (hx : Live C T f σ x) (hy : Live C T f σ y)
    (h : ∀ g, ρ g = 1) (l : d ≤ m) : step C T f σ ρ x y n d m = 1

structure Change : Prop where
  moves {A G R U : Type} [CommRing A] [Group G] [Fintype G] [CommRing R]
    [Fintype U] [DecidableEq U]
    {C : PuncturedLineData A} {T : Torsor C.B G} {f : Kit C T} {σ : qbar →+* R}
    {x y : T →+* R} {n : Bool} {d m : ℕ} {ρ : G →* Perm U} :
    Moves C T f σ x y n d m ρ
  /-- Short accuracy can equally be read after relabeling at both endpoints. -/
  norm_turn {U : Type} [Fintype U] [DecidableEq U]
    (a b : Perm U) (d : ℕ) (M : Matrix (U × Fin d) (U × Fin d) ℂ) :
    ‖turn a b d M - modes d ((b * a⁻¹).pmat ℂ)‖ = ‖M - 1‖

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
