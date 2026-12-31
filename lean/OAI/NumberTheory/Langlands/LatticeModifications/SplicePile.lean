module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
public import OAI.NumberTheory.Langlands.LatticeModifications.Light.Splice

/-! # Splice criteria via clasps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG _root_.Filter Probe

variable {I : Type} (U : UFrame I) [Serre.Available.{0}]
  {H : I → Heart} {Y : ∀ i, Mint (H i)}
  {J : Heart} {E : AF J.C (Heart.step U H).C}
  {G : Graph} {T : Type} [Category.{0} T]

/-- The chosen live part of a roll is recovered in a coefficient step.
Cells use chosen clasps; edges here use Rel (no denominators). -/
abbrev Heart.Coils (E : AF J.C (Heart.step U H).C) (R : Roll G T J.C)
    (r : ∀ i, Roll G T (H i).C) :=
  Heart.Clusters U E (R.strip R.live) (fun i => (r i).strip R.live)

variable {U}

namespace Mint.Pile

theorem Valid.coils {L : Pile U Y} (l : L.Valid)
    {R : Roll G T J.C} {r : ∀ i, Roll G T (H i).C}
    (c : Heart.Coils U E R r) :
    (Mint.pileBup U Y).Issues (fun i => ((r i).post (Y i).up).strip R.live)
      ((R.post (L.mint.pull E).up).strip R.live) :=
  (l.record.some.issues c).iso (fun _ => ⟨Roll.stripPost ..⟩) ⟨Roll.stripPost ..⟩

end Mint.Pile

namespace Light.Splice

variable [BUP.Law] [U.CI] {σ : Type} {d : σ → ℕ}
  {C : I → DGCat.{0}}
  {j : ∀ i, Light (C i) (Y i).metal d}
  {x : ∀ i, G.Rep (C i).Obj}
  {R : Roll G (Line ℚ d) J.C}
  {r : ∀ i, Roll G (Line ℚ d) (H i).C}

theorem of_coils {L : Mint.Pile U Y} (l : L.Valid)
    (c : Heart.Coils U E R r)
    (h : ∀ᶠ i in U.f, Draws (j i) ((r i).post (Y i).up) (x i))
    (k : ∀ v t, R.live v t → ∀ᶠ i in U.f, (r i).live v t) :
    Splice j x (R.post (L.mint.pull E).up) :=
  of_roll (l.coils c) h k

end Light.Splice
end OAI.NumberTheory.Langlands.LatticeModifications
