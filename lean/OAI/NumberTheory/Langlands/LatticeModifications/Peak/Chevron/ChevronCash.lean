module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron.Lane.ChevronLane
import OAI.NumberTheory.Langlands.Price.SRC
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Chevron payout

Given right raw panels, a key with sharp vertical drop at face,
and fair lanes covering each side, discharge every fair lane
simultaneously. Input sequence and tiny through the raw venue.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron
open Podium DG Lab _root_.CategoryTheory Filter Topology

variable {ι : Type} {L : Lab ι} (P : Chevron L)

def Covered (s : Side) :=
  ∃ (κ ν : Type) (M : Lab κ) (N : Lab ν) (R : Lane M N) (k : ℝ), R.Ready k ∧
    ∀ (a b : ℚ), 0 < a → ∃ F, R.Fair P s a b F

def Receipt {A B : DGCat.{0}} [Stable B] (price : ℂ → Price B.triCat)
    (bill : B.Obj → ℂ) (send : A ⟶ B) (X : Diag seq A)
    (K : Key) (inp : ℂ → Fare) (score : Score) (s : Side) (a b amount : ℝ) :=
  ∃ Y, ∃ u : send.rep.comp X ⟶ Y,
    (price Complex.I).SRC u ∧
    Answer K inp score s a b amount
      (fun z => (price z).fare (Y.ob 0)) (bill (Y.ob 0))

def Cashes (vol : ℝ) (X : Diag seq P.W.C) (inp : ℂ → Fare) (score : Score) :=
  ∀ {κ ν : Type} {M : Lab κ} {N : Lab ν} {R : Lane M N} {k s a b F},
    R.Ready k → R.Fair P s a b F →
      Receipt R.price R.bill R.delay (F.comp X) P.K inp score s a b (vol * (a:ℝ)^P.K.d)

variable {C : DGCat.{0}}

/-- Tiny in raw venue (before deferring). -/
def Small (vol : ℝ) (Γ : Enh C P.W.C) (f : Hear C) :=
  ∃ d : ℝ, ∀ z : ℂ, 0 < z.im → ∀ X : C.Obj,
    Tendsto
      (fun a : ℚ => (vol * (a:ℝ)^P.K.d)⁻¹ •
        P.W.P.fare (P.path (pos (z + ↑(d * a)) (-a))) (Γ.ob X))
      (𝓝[>] (0:ℚ)) (𝓝 (f z X))

lemma diagSquare {A B C D : DGCat.{0}} (X : Diag seq A)
    {f : A ⟶ B} {g : B ⟶ D} {F : Enh A C} {h : C ⟶ D}
    (e : f ≫ g = DMap.mk F ≫ h) :
    Nonempty (g.rep.comp (f.rep.comp X) ≅ h.rep.comp (F.comp X)) := by
  rw [← DGCat.Obj.comp_assoc, ← DGCat.Obj.comp_assoc]
  refine ⟨(X.pre D).h.mapIso (DMap.mk_eq.mp ?_).some⟩
  simpa only [DMap.mk_comp,DMap.mk_rep]

lemma change_SRC {C : DGCat.{0}} [Stable C] {P : Price C.triCat}
    {X Y Z : Diag seq C} {u : X ⟶ Z}
    (h : P.SRC u) (e : Nonempty (X ≅ Y)) :
    ∃ v : Y ⟶ Z, P.SRC v :=
  let ⟨i⟩ := e
  ⟨i.inv ≫ u,h.iso i (Iso.refl _) (by simp)⟩

namespace Right
variable {P} {η vol : ℝ} {inp : ℂ → Fare}
  {Γ : Enh C P.W.C} {f : Hear C}
  [BookLaw] (g : P.Right η)
include g

lemma tiny (s : P.Small vol Γ f) : P.podium.Tiny P.K vol (P.delay.rep.comp Γ) f := by
  obtain ⟨d,t⟩ := s
  refine ⟨d,fun z hz X => (t z hz X).congr fun a => ?_⟩
  have h : pos (z + ↑(d * (a:ℝ))) (-a) ∈ (orthant Bool).ctube :=
    orthant_ctube.mpr (by rintro (_|_) <;> simp [pos,hz.le])
  have e := (Venue.quotes_delay g.stock h).fare (Γ.ob X)
  rw [one_smul] at e
  rw [P.delay.rep.comp_ob, ← e]
  rfl

variable [Price.InitialAPI]

lemma abundant (h : ∀ s, P.Covered s) : P.Abundant := by
  intro s
  obtain ⟨_,_,_,_,_,k,r,c⟩ := h s
  refine ⟨k,fun a b ha => ?_⟩
  obtain ⟨_,fair⟩ := c a b ha
  exact ⟨_,rfl,rfl,rfl,fair.leased g r⟩

lemma disburse (o : P.Abundant) {X : Diag seq P.W.C}
    (h : P.podium.Settled P.K vol η (P.delay.rep.comp X) inp) :
    ∃ score : Score, score.OK P.K inp η ∧ P.Cashes vol X inp score := by
  obtain ⟨score,ok,award⟩ := h
  refine ⟨score,ok,?_⟩
  intro κ ν M N R k s a b F r fair
  obtain ⟨Y,u,h,w⟩ := award _ (g.sound o (fair.leased g r))
  obtain ⟨v,h'⟩ := change_SRC h (diagSquare X (fair.square g r))
  exact ⟨Y,v,h',w⟩

theorem payout [Stable C] [PodiumLaw] (cover : ∀ s, P.Covered s)
    {A} (sharp : P.podium.Sharp P.K A) (hv : 0 < vol)
    {Z} (small : P.Small vol Γ f) (real : Realizes f Z inp) :
    ∃ score : Score, score.OK P.K inp η ∧ P.Cashes vol (Γ.comp Z) inp score := by
  have o := g.abundant cover
  apply g.disburse o
  rw [← P.delay.rep.comp_assoc]
  exact PodiumLaw.settled (g.valid o) sharp (g.isOpen o) hv (g.tiny small) real

end Right
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron
