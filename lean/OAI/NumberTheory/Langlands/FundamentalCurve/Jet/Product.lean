module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Flag

/-!
# A product bound from model grades

Application: M-stability and slot-fusion. X is an A-slot, C a B-tape, m the rank of a tiny
slot. L in C⊗X a jet with model grades; Q the quotient by L.
For U'≤U cuts in X, B in C, want rank in Q of
`I = (C⊗U') ∨ image(B⊗U)` at least `m |U| − r|U/U'|`.
Here r bounds rank of quotient of translated tiny slot by B.
The same bound after specialization holds in evaluated length units if r bounds
depth derivative there.

Write H(U)=image(B⊗U); the needed model assumptions are:
* image capacity through model y grows at least m on the full cylinder R;
* on every interval, after including H, remaining capacity at most r.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

variable {S M : Type*} [Lattice S] [Lattice M]

namespace Scale

structure Charge (C : Scale S M) (H : S → M) (m r : ℝ) (y : M) : Prop where
  full : ∀ u v, u ≤ v → m * (C.s v - C.s u) ≤ C.r.gap (C.R v) (C.R u ⊔ y)
  after : ∀ u v, u ≤ v → C.r.gap (C.R v) (C.R u ⊔ y ⊔ H v) ≤ r * (C.s v - C.s u)

def bill (C : Scale S M) (m r : ℝ) (u v a : S) :=
  m * C.s (v ⊓ a) - r * (C.s (v ⊓ a) - C.s (u ⊓ a))

variable {C : Scale S M} {H : S → M} {m r : ℝ} {y : M} {a b u v : S}

theorem Charge.gr_gap (h : C.Charge H m r y) (hH : Monotone H) (hr : ∀ t, H t ≤ C.R t)
    (hab : a ≤ b) (huv : u ≤ v) :
    C.bill m r u v b - C.bill m r u v a ≤
      C.r.gap (C.gr a b (C.R u ⊔ H v)) (C.gr a b y) := by
  let E := C.gr a b (C.R u ⊔ H v)
  let T := C.R a ⊔ y
  let V := v ⊓ b
  let U := u ⊓ b ⊔ v ⊓ a
  have huv' : U ≤ V := sup_le (inf_le_inf huv le_rfl) (inf_le_inf le_rfl hab)
  have h1 : m * (C.s (v ⊓ b) - C.s (v ⊓ a)) ≤ C.r.gap (C.R V) T := by
    have p := h.full a (V ⊔ a) le_sup_right
    have e := C.s.mod (v ⊓ b) a
    rw [inf_assoc, inf_of_le_right hab] at e
    rw [show C.s (V ⊔ a) - C.s a = C.s (v ⊓ b) - C.s (v ⊓ a) by linarith,
      C.sup, C.r.gap_eq, sup_assoc, ← sup_assoc (C.R a), sup_idem, ← C.r.gap_eq] at p
    exact p
  have h2 : C.r.gap (C.R V) (E ⊔ T) ≤
      r * (C.s (v ⊓ b) - C.s (u ⊓ b) - (C.s (v ⊓ a) - C.s (u ⊓ a))) := by
    have p := h.after U V huv'
    have e := C.s.mod (u ⊓ b) (v ⊓ a)
    rw [inf_inf_inf_comm, inf_of_le_left huv, inf_of_le_right hab] at e
    rw [show C.s V - C.s U =
      C.s (v ⊓ b) - C.s (u ⊓ b) - (C.s (v ⊓ a) - C.s (u ⊓ a)) by dsimp [U, V]; linarith] at p
    have hru : C.R U ≤ E := by
      unfold U
      rw [C.sup, C.inf]
      exact sup_le_sup (inf_le_inf le_sup_left le_rfl) (C.mono inf_le_right)
    have hv : H V ≤ E := (le_inf ((hH inf_le_left).trans le_sup_right)
      ((hr V).trans (C.mono inf_le_right))).trans le_sup_left
    exact le_trans (C.r.gap_mono le_rfl
      (sup_le (sup_le_sup hru le_sup_right) (hv.trans le_sup_left))) p
  suffices C.bill m r u v b - C.bill m r u v a ≤ C.r.gap E T from
    this.trans (C.r.gap_mono le_rfl (sup_le (inf_le_left.trans le_sup_right) le_sup_left))
  have g := C.r.gap_triangle (C.R V) (E ⊔ T) T
  rw [C.r.gap_of_ge le_sup_right, ← C.r.gap_eq] at g
  unfold bill
  linarith only [h1, h2, g]

end Scale

open Profile Filter Topology Function

variable [IsModularLattice M] {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
variable {C : Scale S M} {x : M} {y : TimeGroup G → M} {A : Flag G S}

/-- Testing any cut I against x. The price lower bound on each model grade gives a lower
bound on gap, by superadditivity. -/
theorem Approx.gap_grade (h : Approx C x y A) {p q : Profile G}
    (hp : A.D p) (hq : A.D q) (hpq : p ≤ q)
    (I : M) (c : S → ℝ)
    (hc : ∀ z ∈ tsupport (q - p), ∀ a b, a ≤ b →
      c b - c a ≤ C.r.gap (C.gr a b I) (C.gr a b (y z))) :
    c (A.F p) - c (A.F q) ≤ C.r.gap (C.gr (A.F q) (A.F p) I) (C.gr (A.F q) (A.F p) x) := by
  rw [← sub_nonpos]
  refine le_zero_of_mul (s := C.s (A.F p) - C.s (A.F q)) (fun ε hε =>
    A.splits.induction_edge_on hp hq hpq (fun u v =>
      c (A.F u) - c (A.F v) -
        C.r.gap (C.gr (A.F v) (A.F u) I) (C.gr (A.F v) (A.F u) x) ≤
        ε * (C.s (A.F u) - C.s (A.F v))) ?_ ?_ ?_)
  · simp [C.r.gap_nonneg]
  · intro u v w hu hv hw huv hvw f g
    unfold Scale.gr at *
    linarith [C.r.gap_grCut_add (C.mono (A.anti hv hw hvw)) (C.mono (A.anti hu hv huv)) I x]
  · intro z hz
    filter_upwards [edge_valid A.D z, h z ε hε] with i hi hh
    have low := hc z hz _ _ (A.anti hi.1 hi.2.1 hi.2.2)
    linarith [C.r.gap_triangle (C.gr (A.F i.2) (A.F i.1) I)
      (C.gr (A.F i.2) (A.F i.1) x) (C.gr (A.F i.2) (A.F i.1) (y z))]

theorem Approx.product [BoundedOrder S] {m r : ℝ} (h : Approx C x y A)
    {p q : Profile G} (hp : A.D p) (hq : A.D q) (hpq : p ≤ q)
    (hp' : A.F p = ⊤) (hq' : A.F q = ⊥) {H : S → M}
    (hH : Monotone H) (hr : ∀ t, H t ≤ C.R t)
    (hc : ∀ z ∈ tsupport (q - p), C.Charge H m r (y z))
    {u v : S} (huv : u ≤ v) :
    m * (C.s v - C.s ⊥) - r * (C.s v - C.s u) ≤
      C.r.gap (C.R u ⊔ H v) x := by
  have g := h.gap_grade hp hq hpq _ _ (fun z hz _ _ hab => (hc z hz).gr_gap hH hr hab huv)
  rw [hp', hq'] at g
  simp only [Scale.bill, inf_top_eq, inf_bot_eq] at g
  unfold Scale.gr at g
  have hg := g.trans (C.r.gap_grCut_le ..)
  simp only [C.r.gap_self] at hg
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
