module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cord

/-!
# Hiring for bounty

The (bare) policy can also be obtained by sprinting without spot
relaxation. Need exact honors on issue.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Sleeve

variable {I : Type} {M : Machine I}
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Wage

section

variable (s : Station I) (v : Viewer M) (w : Wage s.U v.lamp Z)

/-- Set-up for single-pin comparisons. -/
structure Standing : Prop where
  ci : s.U.CI
  seats : w.Seats s
  even : w.Even s
  still : Still s v

/-- Sprint terms at exact value, for the bare route. -/
def Tender (post : Post M) (t : Station I) :=
  ∀ u, t.F.Sunray u → ∃ n, ∃ b : Baton M, b.Stock t u ∧ ∀ φ : Flight M n,
    φ.Valid t u → b.Paid t u φ.f →
      (dry t v).admits u 0 φ ∧
      ∀ m x d, w.pose x d → ∀ c : ℝ, 0 < c → ∀ A E, Grid s.U post φ.f A m (rates x u) E c →
        w.Honors (φ.tour A E) (rates x u) (rates d 0)

end

variable {s : Station I} {v : Viewer M} {w : Wage s.U v.lamp Z}

lemma Standing.license (h : Standing s v w)
    {n} {φ : Flight M n} {u g m} (valid : φ.Valid s u) (step : w.Stride u g)
    (test : s.Inked m → w.Test s v u g φ m) :
    w.License s v u g φ m := by
  intro x b pose c a ha
  have := h.ci
  have A := ha.1.choose_spec
  rcases A.mass_nn.eq_or_lt with e | e
  · subst c
    exact h.seats.works_zero h.still.floats valid step pose ha
  exact h.seats.license h.even h.still valid step (test ⟨A.marked.badge.mono fun _ h => h.2,
    (A.tied_fits e ha.2.1 ha.2.2).allowed,(A.tied_fits e ha.2.1 ha.2.2).spare⟩) x b pose c a ha

lemma Standing.bounty {post : Post M} {t : Station I}
    (h : Standing s v w) (real : post.Real s)
    (reserve : ∀ {m}, s.Inked m → post.Reserves s m)
    (room : AddRoom t s) (stock : WellStocked t.U t.K t.F)
    (step : ∀ u, t.F.Sunray u → w.Stride u 0)
    (job : w.Tender s v post t) :
    w.Bounty s v t := by
  rintro u _ ⟨sun,rfl⟩ r many _ spare
  have := h.ci
  obtain ⟨n,_,b,t⟩ := job _ sun
  obtain ⟨φ,vt,vs,B,f,p⟩ := room.flight b stock sun.supports sun.nonneg n many spare
  obtain ⟨admit,pays⟩ := t φ vt p
  exact ⟨_,φ,admit,f,B,fun m => h.license vs (step u sun) fun ink =>

    h.seats.test h.still.floats real (reserve ink) (step u sun) vs B.1
      (by rw [← room.eqU]; exact p.steps)
      (fun pose pos => pays _ _ _ pose _ pos _ _)⟩

end Wage

open Emission

variable {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {y : Years K T} {m : T.Records} {U : UFrame I} {s : Station I}
variable {p : y.Buttons} {deg : ℕ → ℕ} {F : Face}

lemma Recipe.Lasts.bountiful
    {r : Recipe s.U (y.lamp m) Z} {wide}
    (h : r.Lasts s (y.viewer m) wide (dry (m.station U F) (y.viewer m)))
    {d : Deck U} (age : y.Age U p deg d F m) (room : AddRoom (m.station U F) s) :
    r.Bountiful s (y.viewer m) wide (m.station U F) := by
  rintro u _ ⟨sun,rfl⟩ t many _ spare
  rw [← room.eqU] at many spare
  obtain ⟨φ,w,B,f,-⟩ := bright_dawn age sun many spare
  exact ⟨_,_,w.2,by rw [← room.eqU]; exact f,B.enlarge room,fun _ => h _ _ _ _ _ w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
