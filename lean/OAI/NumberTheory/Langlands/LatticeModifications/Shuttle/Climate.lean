module

public import OAI.NumberTheory.Langlands.DG.Post
public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Crate
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShiftYard
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Predict
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Batch
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.PrefixSchedule

/-!
# Cold-starting a sweep
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Supply PIT Filter

variable {I : Type} {M : Machine I}

structure Site (H : Hedge M) where
  inv : Grain M.N → Prop
  good : inv ≤ H.Grown
  small : (Set.ofPred inv).Countable

namespace Site

variable {H : Hedge M} (s : Site H)

/-- Prefix-ready seeds. -/
structure Full (l : Col → ℚ) (G Z : I → Tokens) : Prop where
  range (a) : s.inv a → -l ≤ a.width
  layers (a) : s.inv a → ∀ᶠ i in H.st.U.f, Z i ⊆ a.w i ∧ a.w i ⊆ G i ∪ Z i

abbrev yard (v : Viewer M) :=
  Yard H.st.U v H.region s.inv

abbrev shift (v : Viewer M) (t : Tilt H.st.U H.region) :
    Strict (cpx (s.yard v)) (cpx (Raw H v)) :=
  cpx.map (t.shift s.good)

abbrev push {v : Viewer M} (t : Tilt H.st.U H.region) :=
  ((s.shift v t).post seq).obj

end Site

def Flakes (A : Face) (l u : Col → ℚ) (q : ℤ) {H : Hedge M} {v : Viewer M} :
    (cpx (Raw H v)).Obj → Prop :=
  let C := (cpx (Raw H v)).triCat
  Batch (C := C) fun X => ∃ (d : ℤ) (a : Raw H v), d ≤ q ∧
    (faceAt H A).Grown a.grain ∧ a.grain.width ∈ Set.Icc (-u) (-l) ∧
    X = C.shift ((cpx.ι _).obj a) (-d)

variable {D : DGCat.{0}} [Stable D]

/-- Running a sweep. Request center bounds `l,u`; receive the exact
countable list of required centers and an inventory guard.
Supply a guarded prefix schedule `Z,T` and any version of the seeds
with `Z` incorporated. Also supply a move into seed storage.
Then get a predicted approximation with controlled widths and degrees. -/
def Climate {H : Hedge M} {v : Viewer M} (j : Enh (cpx (Raw H v)) D)
    (A : Face) (P : Price D.triCat) (θ : (Col → ℚ) → ℝ) : Prop :=
  ∀ l u, A.supports l → A.supports u → (∀ i ∈ A, l i < u i) →
  ∀ (p : ℝ) (q : ℤ), -(q : ℝ)-1 < p-θ l →
  ∀ X, P.StrongSeq X →
    ∃ (c : ℕ → Col → ℚ) (g : I → Tokens), (∀ n, A.supports (c n)) ∧ Monotone c ∧
      (∀ᶠ i in H.st.U.f, g i ⊆ (H.st.K i).tokens) ∧ BatchSpare H.st.U g ∧
      ∀ G, (∀ᶠ i in H.st.U.f, g i ⊆ G i) →
      ∀ Z T, PrefixSchedule H.st.U H.st.K A H.roles G c Z T →
      ∀ s : Site H, s.Full l G Z →
      ∀ t Y, Nonempty (j.comp (s.push t Y) ≅ X) →
        ∃ K : Diag seq (cpx (Raw H v)), ∃ f : K ⟶ s.push t Y,
          (∀ n, Flakes A l u q (K.ob n)) ∧
          Predict P p ((j.post seq).h.map f)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
