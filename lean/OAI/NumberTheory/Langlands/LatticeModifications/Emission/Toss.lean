module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Rows

/-!
# Eligibility of sending through resize
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable {x : Years K S} {b : U.Branch V} {y : Years K T}

variable [Serre.Available.{0}]
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}
variable {u u' : x.Layouts} {v v' : y.Layouts}
variable {i : S.Pad U} {j : T.Pad V}

open Filter

omit [Serre.Available] in
theorem Years.Ground.replant (h : x.Ground β p s A g F) (u : x.Layouts)
    {m} (z : (x.resize u).Grown U p s g m) :
    (x.resize u).Ground β p s A g F where
  nonempty := h.nonempty
  flux := h.flux
  can := h.can
  age o _ a _ n c :=
    let j := h.age o a n c
    ⟨z.choose_spec.toEquipped,j.nonempty,j.decks,j.sound,j.bright,j.sun.resize u⟩
  ne := h.ne
  sub := h.sub

variable {k : Shift x b y} {r : ℝ}

theorem Shift.Delivers.resize (h : k.Delivers p q s B g F i j r)
    (t : k.Connects u v)
    (hu : ∀ᶠ l in U.f, (u l).Valid) (hv : ∀ᶠ l in V.f, (v l).Valid) :
    (k.resize u v).Delivers p q s B g F i j r := by
  obtain ⟨β,γ,A,w,d,e⟩ := h
  exact ⟨β,γ,A,w,d.resize t hu hv,e⟩

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ l, UFrame (H l)}
    {π : (W.bind Z).Reindex V}

theorem Shift.Fires.resize (h : k.Fires p q s B π g F i j r)
    (t : k.Connects u v)
    (hu : ∀ᶠ l in U.f, (u l).Valid) (hv : ∀ᶠ l in V.f, (v l).Valid) :
    (k.resize u v).Fires p q s B π g F i j r :=
  ⟨h.delivers.resize t hu hv, h.choir.resize v hv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
