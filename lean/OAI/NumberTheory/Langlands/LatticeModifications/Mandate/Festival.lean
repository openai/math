module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Outlook
public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Ties

/-!
# Aligning ceremonies

Ceremony tied to exact unary invoices and layout width. With full
calibration and tied invoices, this is obtained at every sufficiently
high stage, thus permitting simultaneous ceremonies. The economics
(weak route) applies regardless of stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Peak Filter

namespace Head

abbrev Invoice (H : Head P) (d : Bool) (X : H.D.Rig) :=
  Peak.Invoice (H.counter d X).dir

end Head

abbrev Pairing.Festival (q : Pairing P) (μ : ℝ) (B : Budget) (δ : ℝ)
    (px : q.H.Invoice false q.X) (py : q.H.Invoice true q.Y) : Prop :=
  Ceremony q.saddle q.L.hx q.L.hy S.clock.totalDim q.L.C μ B δ px py

namespace Plot

abbrev Ties (q : Plot P) (L : Layout P) {X Y}
    (B : Budget) (δ : ℝ)
    (px : q.H.Invoice false X) (py : q.H.Invoice true Y) :=
  q.σ.Ties L.hx (q.crate false X) (q.crate true Y) px py B δ

variable {q : Plot P} {L : Layout P}
  {X Y : q.H.D.Rig} {B : Budget} {δ : ℝ} {μ : ℝ}
  {px : q.H.Invoice false X} {py : q.H.Invoice true Y}

lemma Outlook.eventually_festival (o : q.Outlook) (hp : P.Good)
    (hw : L.Good) (hf : L.Full μ) (h : q.Ties L B δ px py) :
    ∀ᶠ i in q.σ.F.bunker.skyfilter, ∀ u v,
      (Pairing.mk q L X Y i u v).Festival μ B δ px py := by
  have t := h (o.packed false X) (o.packed true Y) (f := P.feather)
    (hy := L.hy) (c := L.C) (μ := μ)
    (hf.feather hp hw) (o.shows false X) (o.shows true Y)
  exact t


lemma Outlook.festival (o : q.Outlook) (hp : P.Good)
    (hw : L.Good) (hf : L.Full μ) (h : q.Ties L B δ px py) :
    ∃ i u v, (Pairing.mk q L X Y i u v).Festival μ B δ px py := by
  obtain ⟨i,hi,⟨u⟩,⟨v⟩⟩ := q.issuePairing (o.eventually_festival hp hw hf h) X Y
  exact ⟨i,u,v,hi u v⟩

end Plot

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
