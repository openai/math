module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket

/-!
# Propagation certificates to carry through a change of station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {X Y : RatSlot}

/-- A test with a bound, invariantly affordable under changes
through small extension factors. -/
structure StableFee (g : X.Act → ℝ) (K : ℝ) : Prop extends TestLaw g where
  mass (A) : g A ≤ K * (X.P I).mass A
  diff {A B C} : X.Act.ext A B C → |g A - g B| ≤ g C

def Tests.Trusted (q : Tests X) (K : ℝ) : Prop :=
  ∀ {η g}, 0 ≤ η → q η g → StableFee g K

/-- Narrow test class (slightly broader to facilitate limits). -/
def Near (X : RatSlot) (p : ℝ) (A : X.Act) : Prop :=
  ∃ r : ℝ, r < 9/128 ∧ (X.P I).Icc (p-r) (p+r) A

def Passes (S : X.Act ⥤ Y.Act) (err : ℝ → X.Act → ℝ)
    (q : Tests Y) (K D : ℝ) : Prop :=
  ∀ {A p}, Near X p A →
  ∀ {f}, activeFloor p f →
  0 ≤ err f A ∧
  ∀ τ g, 0 ≤ τ → q τ g →
    g (S.obj A) ≤ K * err f A + τ * (D * (X.P I).mass A)

/-- Error of missing rank on an arrow, at base price. -/
def shortfall {T U : X.Act ⥤ X.Act} (β : T ⟶ U) (f : ℝ) (A : X.Act) : ℝ :=
  miss (X.P I) f (β.app A)


/-- A regular attaching step: its pass uses an eligible test g at
accuracy η; the same g controls the missed rank after evaluation.

Like `Passes` this is the certificate **besides** kinematics:
combine with `Seeded` and `Glides` to use. -/
def Carries (p : Tests X) (q : Tests Y) {S : X.Act ⥤ Y.Act}
    {L : X.Coef ⥤ Y.Act} {t : ℚ}
    (β : (X.Γ t ⋙ L) ⟶ S) (y : ℚ) (K D η : ℝ) : Prop :=
  Bare L q D ∧
  ∃ g, p η g ∧ Passes S (fun _ => g) q K D ∧
    ∀ f A, miss Y.Q f ((Y.Γ y).map (β.app A)) ≤ K * g A

lemma Passes.transmits {S : X.Act ⥤ Y.Act} {err q K D}
    (pass : Passes S err q K D) (n : ℕ) : Transmits n S err q K D := by
  intro A p sl f hf
  apply pass (p := p) ⟨_, ?_,sl⟩ hf
  have : 1 / (256 * (↑(n+1 : ℕ) + 1 : ℝ)) ≤ 1/256 := by
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (n+1)]
  unfold sway
  linarith

variable {G : Grid} {b : Book} {n : ℕ} {K C D η u : ℝ}
  {p : Tests X} {q : Tests Y} {S : X.Act ⥤ Y.Act}


lemma StepFare.launch {err} (fare : StepFare G b n K C)
    (x : b.Seat G X) (y : b.Seat G Y)
    (glide : Glides G n S K) (kd : K ≤ D)
    (pass : Passes S err q K D) :
    Launch G n q.port C D S err :=
  (fare x y glide kd (pass.transmits n)).1

lemma StepFare.advance
    {L : X.Coef ⥤ Y.Act} {β : (X.Γ (G.label n) ⋙ L) ⟶ S}
    {y : ℚ}
    (fare : StepFare G b n K C)
    (hx : b.Seat G X) (hy : b.Seat G Y) (trust : p.Trusted u)
    (glide : Glides G n S K) (kd : K ≤ D) (hn : 0 ≤ η)
    (ty : G.label n ≤ y) (yt : y ≤ G.label n + 1)
    (seed : Seeded L y) (pass : Carries p q β y K D η) :
    Advance G n p.port q.port C D η β := by
  obtain ⟨bare,g,pg,ps,h⟩ := pass
  exact (fare hx hy glide kd (ps.transmits n)).2 β ty yt seed bare hn pg
    ⟨(trust hn pg).toTestLaw, fun _ _ => le_rfl, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
