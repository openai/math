module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Yard

/-!
# Seats at final speed
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}



structure Seat (q : Film l K S) (c F : Face) (t : Terrain l y) (h : (S.theme Index).Pad frame) : Prop where
  pace : h.tempo = tempo
  pal : c ⊆ h.pal ∧ h.pal ⊆ F
  ok : (q.patch fun _ => t).OK {h.card} h.data

variable {a : (S.theme (StageIdx J)).Pad (stage V)}

abbrev row (a : (S.theme (StageIdx J)).Pad (stage V)) (j : J) : (S.theme Index).Pad frame :=
  a.piece (Sigma.mk j) tempo

lemma Active.rows_seat (h : q.Active γ d s F T W) (ne : c.Nonempty)
    (ha : (q.finalPatch T).Fits γ c F a) (ta : a.tempo = finalTempo V) :
    ∀ᶠ j in V.f, q.Seat c F (T j) (row a j) := by
  obtain ⟨δ, _, v⟩ := h.festival ne (ha.pal.1.trans ha.pal.2)
  rw [← ta] at v
  filter_upwards [Years.Festival.piece ha v] with _ f
  exact ⟨rfl, f.pal, f.works⟩

variable {t : Terrain l y} {t' : Terrain l y'} {h h' : (S.theme Index).Pad frame} {δ : TempoBand frame}

lemma Seat.fits (e : q.Seat c F t h) (t₀ : δ.time tempo) :
    (q.patch fun _ => t).Fits δ c F h :=
  Theme.Patch.fits e.pal (by rw [e.pace]; exact t₀) e.ok

structure Tack (q : Film l K S) (c F : Face) (t : Terrain l y) (t' : Terrain l y')
    (h h' : (S.theme Index).Pad frame) (r : ℝ) : Prop where
  left : q.Seat c F t h
  right : q.Seat c F t' h'
  card : h.card = h'.card
  plan : h.data.plan = h'.data.plan
  fare : (q.patch fun _ => t).Fare (q.patch fun _ => t') frame c r

variable {r : ℝ}
lemma Tack.agree (a : q.Tack c F t t' h h' r) (d : Deck frame) :
    Theme.Agree d h.data h'.data :=
  .of_forall fun _ w _ => congrFun (congrFun a.plan _) w

lemma Tack.incl {δ' : TempoBand frame} {w}
    (a : q.Tack c F t t' h h' r)
    (ne : c.Nonempty) (b : q.Site δ d s F t w) (b' : q.Site δ' d s F t' w) :
    (q.years fun _ => w).Incl frame (d.buttons _) s c h.data h'.data r :=
  let sub := a.left.pal.1.trans a.left.pal.2
  let f := a.left.fits b.time
  ⟨Years.Ground.grown ⟨b.sunrise,ne,sub⟩ f, Years.Ground.grown ⟨b'.sunrise,ne,sub⟩ (a.right.fits b'.time),
    a.left.ok.augments (by rw [a.card]; exact a.right.ok) f.valid (by rfl) rfl
      (Finset.Subset.refl _) (a.agree _) a.fare.pos (a.fare.rate _)⟩

variable [Serre.Available.{0}]

abbrev tack (q : Film l K S) (D : Depot K) (c F : Face)
    (t : Terrain l y) (t' : Terrain l y') (w : ℝ) (h h' : (S.theme Index).Pad frame) :
    (q.terminal D c F t w).C ⟶ (q.terminal D c F t' w).C :=
  D.walk _ (q.patch fun _ => t) _ F _ h ≫
    D.incl _ _ _ h.data h'.data ≫
    D.walk _ (q.patch fun _ => t') _ F h' _

/-- At full palette. -/
def Swings (q : Film l K S) (D : Depot K) (c F : Face)
    (t : Terrain l y) (t' : Terrain l y') (w r : ℝ)
    (f : (q.terminal D c F t w).C ⟶ (q.terminal D c F t' w).C) : Prop :=
  ∃ h h' : (S.theme Index).Pad frame, h.pal = F ∧ q.Tack c F t t' h h' r ∧ f = q.tack D c F t t' w h h'

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
