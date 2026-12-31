module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.License
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceConcert

/-!
# Putting the band together

`BoxTent.strip`: region for a strips play. Theatergoers profit for any assortment of players
for which we have a Score at each height. No station restriction beyond validity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Crystal FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {r : Station I l y}
  {Z : Finset ℕ}

structure BoxTent.strip (tent : BoxTent S) (r : Station I l y) (U : UFrame I)
    (B : ℕ → ℝ) (K : Set (S.Pegboard Z → ℝ)) (n : ℕ) (b : Stand r.v Z) : Prop where
  permit : tent.Permit U r.v0.tariff B (fun _ => n) b
  cone : b.cone = K
  staff (A) (h : r.Valid U A) (e : A.slots = Z) : b.Staffed r A U

structure Station.Friends (r : Station I l y) (U : UFrame I)
    (P : Reserve) (Z : Finset ℕ) (B : ℕ → ℝ) (ok : Badges → Prop) : Prop where
  valid (A) : ok A → r.Valid U A
  slots (A) : ok A → A.slots = Z
  accepts (A) : ok A → ∀ k ∈ Z, ∀ f, r.Fast U A k f →
    ‖r.s0.color f.col‖ < B k ∧ ∃ n, P f n = true

namespace BoxOffice

open CategoryTheory.Langlands

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {v : Viewport U} {O : BoxOffice C r v}
  {M : Type*} {ok ok' : Badges → Prop}

def Fair.restrictFriends {J : Type} {E : Era r.v Z J} {V : UFrame J} {w z T}
    (u : O.Fair E V w z T ok) (m : ∀ A, ok' A → ok A) :
    O.Fair E V w z T ok' where
  window _ h := u.window _ (m _ h)
  density := fun A h => u.density A (m _ h)
  welcome := fun A h => u.welcome A (m _ h)
  pair a b c := u.pair (m _ a) (m _ b) (m _ c)
  bank a b c := u.bank (fun i => m _ (a i)) (fun i => m _ (b i)) (m _ c)
  light := u.light
  photos A h := u.photos A (m _ h)
  snap a b c := u.snap (m _ a) (m _ b) (m _ c)

variable {tent : BoxTent S} {B : ℕ → ℝ} {K : Set (S.Pegboard Z → ℝ)} {P : Reserve}
  {T : Tuning} {active : M → ℝ} {pic : O.Still M} {q : Cue M}

theorem License.gig [U.CI] {times} (a : O.License P tent T)
    (g : r.Friends U P Z B ok) (gc : GoodCone K) (hw : 1 ∈ wing K)
    (sound : q.Sound ok) (range : ∀ x, active x ∈ Set.Icc 0 1)
    (s : O.Scores (tent.strip r U B K) active pic q times) :
    O.Gig Z (T.list (Fintype.card (S.Pegboard Z))) ok active pic q times := by
  refine s.gig sound range (fun A h => a.valid (g.valid A h)) gc
    (fun _ _ h => h.cone) ?_
  intro E n w fr cone strip deep
  have shelter : E.Shelter tent U r.v0.tariff B (fun j _ => n j.1) Harvest.Frame := by
    refine ⟨.of_forall (fun j c => (strip j c).permit), fun k δ h => ?_⟩
    apply (UFrame.eventually_prod _).mpr
    apply Eventually.of_forall
    intro j
    refine Eventually.filter_mono UFrame.omega_le_atTop ?_
    exact (deep j ((δ (n j))⁻¹) _ (h (n j))).mono (fun _ h => ⟨h.1, fun c => h.2 c k⟩)
  have t : Tendsto E.R Harvest.Frame.f atTop := by
    refine tendsto_atTop.2 fun r => (UFrame.eventually_prod _).mpr (.of_forall fun j => ?_)
    exact ((deep j r 1 zero_lt_one).mono (fun _ h => h.1)).filter_mono UFrame.omega_le_atTop
  obtain ⟨u⟩ := a.sells E shelter fr t (cone.symm ▸ hw)
  refine ⟨u.restrictFriends fun A h => ⟨g.valid A h, g.slots A h, ?_, g.accepts A h⟩⟩
  exact .of_forall (fun j c => (strip j c).staff A (g.valid A h) (g.slots A h))

end BoxOffice
end OAI.NumberTheory.Langlands.LatticeModifications
