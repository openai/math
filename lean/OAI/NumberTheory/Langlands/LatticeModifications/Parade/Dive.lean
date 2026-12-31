module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Dipping
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Veil

/-!
# Dipping into a reserve, on paid and bare wages

Applying `dip` through the silence laws (`Hush`, `Veil`). Thus
box substitution by spending from an allowed reserve margin.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open _root_.CategoryTheory DG Lab Wall Recovery Film

/-- Box substitution at a venue. -/
def Dip {ι : Type} {L : Lab ι} (V : Venue L) (y u : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃r z x l m a⦄, Box L y r z x l m a →
    ∃ z', Box L u r z' x l (2*m+1) ((δ/2)*a) ∧ V.P.fare z = V.P.fare z'

variable {σ : Type} [Finite σ] {I : Type} [BookLaw]
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode} {dim : ℕ}
    {y u : σ → ℝ} {δ : ℝ}

omit [BookLaw] in
theorem till_dip {T : Till Q.dir} (p : T.Valid dim)
    (s : Swivel Q y u δ) :
    Dip T.home (Q.dir.old.vec y) (Q.dir.old.vec u) δ := by
  intro _ _ _ _ _ _ box
  refine dip s p.bench p.direction.safe ?_ box
  intro _ z
  apply silent_till p
  rwa [Counter.dir_old_vec]

theorem merger_dip {U : UFrame I} {T : I → Till Q.dir}
    (h : Q.Healthy) (v : Till.League U T dim)
    (s : Swivel Q y u δ) :
    Dip (Till.merger U T) (Q.dir.old.vec y) (Q.dir.old.vec u) δ := by
  intro _ _ _ _ _ _ box
  obtain ⟨_,t⟩ := v.crew.mix.bound
  refine dip s t h.valid.safe ?_ box
  intro _ z
  apply silent_merger v
  rwa [Counter.dir_old_vec]

theorem year_dip {P : A.Passbook Q.dir}
    (p : P.Valid m dim) (a : (A.sec m).Staffed)
    (s : Swivel Q y u δ) :
    Dip (A.sec m) y u δ := by
  intro _ _ _ _ _ _ box
  obtain ⟨_,t⟩ := a.bound
  refine dip s t (Route.enters_id _).toSafe ?_ box
  intro _ z
  apply silent_book p a
  rwa [Counter.dir_old_vec]

theorem finale_dip {U : UFrame I} {b : Bundle U Q}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {l : (A.sec m).C ⟶ b.merger.C}
    (r : b.Revival f l) (h : Q.Healthy)
    (a : (A.sec m).Staffed) (v : Till.League U b.T dim)
    (s : Swivel Q y u δ) :
    Dip (A.sec m) y u δ := by
  intro _ _ _ _ _ _ box
  obtain ⟨_,t⟩ := a.bound
  refine dip s t (Route.enters_id _).toSafe ?_ box
  intro w z
  rw [Route.id_vec, ← Q.width_hor w]
  exact silent_bare r h a v z

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
