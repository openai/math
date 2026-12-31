module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak

/-!
# Fresh launches at the start
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Filter

namespace Forge
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

variable (p : Forge M) (θ : ℚ →+ Entry I D)

/-- Set of refinements that meets any diverging budget. -/
def Affordable (U : UFrame I) (P : (I → ℕ) → Prop) :=
  ∀ b, Tendsto b U.f atTop →
    ∃ k, P k ∧ ∀ᶠ i in U.f, 1 ≤ k i ∧ k i ≤ b i

def Wins (e : Edict M D ι) (good : Launch M D → Prop) (E k) :=
  ∀ q, p.Slice e.st E k θ 1 q → e.motion (θ 1) q ∧ good ⟨_,θ 1,q⟩

/-- Burst criterion. Can use just the coarsest refinement `k = 1`. -/
structure Burst (e : Edict M D ι) (good : Launch M D → Prop) : Prop where
  axis : p.Axis e.st θ
  early : p.Early e.st
  breaks : p.mark ≠ none → ∃ l, Daybreak e.st.U e.st.K e.st.F l
  affordable (E) : Reserve e.st E → Affordable e.st.U fun k =>
    p.Stock e.st e.guard E k ∧ p.Wins θ e good E k

def Surges (e : Edict M D ι) (good : Launch M D → Prop) :=
  ∀ z, e.head.cone.Pos (Lab.qr z) → ∃ (p : Forge M) (θ : ℚ →+ Entry I D),
    p.Burst θ e good ∧ e.head.lab (θ 1) = z


variable {p θ}

lemma Affordable.of_one {U : UFrame I} {P : (I → ℕ) → Prop} (h : P (fun _ => 1)) :
    Affordable U P :=
  fun _ t => ⟨_,h,(t.eventually (eventually_ge_atTop 1)).mono fun _ g => ⟨le_rfl,g⟩⟩

lemma Slow.affordable {U : UFrame I} {P} (s : Slow U P) : Affordable U P := by
  intro b g
  obtain ⟨k,t,h,a⟩ := (s.and (Slow.below g)).exists
  exact ⟨_,h,(t.eventually (eventually_ge_atTop 1)).and a⟩

lemma Backs.burst {e : Edict M D ι}
    (b : p.Backs θ e) (st : p.Stocks e.st e.guard) (early : p.Early e.st)
    (br : p.mark ≠ none → ∃ l, Daybreak e.st.U e.st.K e.st.F l) :
    p.Burst θ e (fun _ => True) :=
  ⟨b.axis,early,br,fun _ g => Slow.affordable <|
    ((st _ g).and (b.licenses g)).mono fun _ _ a =>
      ⟨a.1, fun q h => ⟨a.2 1 one_pos q h,trivial⟩⟩⟩

/-- Public law producing launches. -/
class BurstLaw : Prop where
  launch {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {p : Forge M} {θ : ℚ →+ Entry I D} {e : Edict M D ι} {good} :
    p.Burst θ e good → e.Basic →
    ∀ r b, ManyRoles e.st.U r → ∀ A, RoleSpare e.st.U A →
        ∀ x : Stamp M, x.Normal e.st →
    ∃ q, let l : Launch M D := ⟨p.n+1,θ 1,q⟩
      l.OK e r b ∧ apartFrom e.st A l.all ∧ e.st.Before l.all x.text ∧ good l

lemma Surges.rise [BurstLaw] {e : Edict M D ι} {good}
    (h : Surges e good) (basic : e.Basic) : e.Rise good := by
  intro z pos r b mr _ A sp x nm
  obtain ⟨p,θ,u,lab⟩ := h z pos
  obtain ⟨q,a,d,w,g⟩ := BurstLaw.launch u basic r b mr A sp x nm
  exact ⟨_,a,d,w,lab,g⟩

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
