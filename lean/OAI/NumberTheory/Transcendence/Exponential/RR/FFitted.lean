module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FPorts
public import OAI.NumberTheory.Transcendence.Exponential.RR.SSmart
public import OAI.NumberTheory.Transcendence.Exponential.RR.KSmart

/-!
# Engine and packets with optional selectors

A small packaging device to allow the arch construction to run
unchanged on either the basic or the smart kit.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open Filter

structure KitPair where
  packet : K.Selector
  good : packet.Good
  gate : S.Selector

section
variable {Y : Type} (o : Option KitPair)

/-- Optional selection: requesting a witness, or requiring the specified witness. -/
def Select (f : KitPair → Y) (P : Y → Prop) : Prop :=
  match o with
  | none => ∃ y, P y
  | some k => P (f k)

lemma Select.push {f g : KitPair → Y} {P Q : Y → Prop}
    (h : Select o f P) (he : ∀ k ∈ o, f k = g k) (hp : ∀ y, P y → Q y) :
    Select o g Q := by
  cases o with
  | none => obtain ⟨y,p⟩ := h; exact ⟨_, hp y p⟩
  | some k =>
    change Q (g k)
    rw [← he _ rfl]
    exact hp _ h
end

open S in
/-- Common interface definitionally either `S.Engine` or `S.Selector.Good`. -/
def Fitted (o : Option KitPair) : Prop :=
  ∀ (special : Scene) (γ : πpath special.x special.x),
    ∀ (menu : Set Scene), menu.Finite →
    ∀ (Δ : qbar) (ε : ℝ), 0 < ε →
    ∀ c : ℕ, ∀ᶠ c' : ℕ in atTop, ∀ᶠ P : ℝ in atTop,
    ∀ (R : ℝ), 2 ≤ R →
    ∀ (σ₀ : qbar →+* ℂ) (i : qbar), σ₀ i = Complex.I →
    ∀ (K : Subfield qbar), i ∈ K →
    ∀ {V H : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype H],
      Width V P → Width H P →
    ∀ (F : Port V H qbar), Light K P R c F → Prepared K P R c F.d →
    ∀ (e : Extension P special (F.map σ₀)),
    ∀ L : ℕ, P ≤ L →
    Select o (fun p => p.gate.run σ₀ K V H F L (e.target γ)) fun I =>
      Instruction K σ₀ (e.target γ) R c' I ∧
      (∀ s ∈ menu, ∀ (σ : qbar →+* ℂ)
          {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
          (C : Coord (W × U) V ℂ), C.Small P → ∀ τ, 0 ≤ τ →
          Comparison P R c s (F.map σ) C τ →
            Sensitive P R c' L (I.map σ) C τ) ∧
      Shiftable menu Δ ε K P R c c' F I

variable {k α : Type} [Field k] [NumberField k] [Algebra k qbar]
  {l : Line k} {A : Cover l} {T : Tower A} {a : Point k A}
  [Fintype α] {D I : Type}
  [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
  {M : α → Matrix I I k} {r : ℕ}

lemma select_packet [CurveTopo] [CurveConn] [K.Kit]
    (o : Option KitPair) (geo : GeoConn k A) (a b : Point k A) :
    ∀ᶠ c : ℕ in atTop, ∀ T : Tower A, GaloisCover T.Y a →
      ∀ (D : Type) (_ : D ≃ Sheet T.Y a) (r : ℕ),
      ∃ w : K.Packet T.Z (A.z a) (A.z b) (R D r ^ c),
        ∀ s ∈ o, w.seed = s.packet.run l (A.z a) T.Z := by
  cases o with
  | none =>
    filter_upwards [Tower.eventually_packet geo a b] with c hc T gal D i r
    exact ⟨(hc T gal D i r).some, by simp⟩
  | some s =>
    obtain ⟨C,h⟩ := s.good l _ _ (regular_z a) (regular_z b) A.deg
    filter_upwards [eventually_pow_R geo a C] with c hc T gal D i r
    let e := T.Z.tensorChange qbar
    simpa using (h T.Z (T.cohesive e gal) (T.rich geo gal e)
      (.inl (T.point gal)) _ (hc T gal D i r)).2

/-- Same port expression depending only on the seed. -/
def recipe (ω : α → Ω[A⁄k]) (h : Stops M r)
    (e : D ≃ Sheet T.Y a) (w : K.Seed T.Z) : S.Port (D × I) (w.I × I) qbar where
  a := slots e w.f ⊗ₖ h.back ω (a.extend (algebraMap k qbar))
  b := (slots e w.g)ᵀ ⊗ₖ h.fore ω (a.extend (algebraMap k qbar))
  d := K.scal (A.z a) w.D

def recipeGate (ω : α → Ω[A⁄k]) (h : Stops M r)
    (e : D ≃ Sheet T.Y a)
    {σ : k →+* ℂ} (v : Sol σ qbar) (γ : Loops a σ) (L : ℕ)
    (p : KitPair) : Gate (D × I) L qbar :=
  p.gate.run v.toRingHom (split T.Y {a}) _ _
    (recipe ω h e (p.packet.run l (A.z a) T.Z)) L (monodromy ω M e v γ)

end OAI.NumberTheory.Transcendence.Exponential.RR.F
