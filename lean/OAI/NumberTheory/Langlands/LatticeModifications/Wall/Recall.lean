module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Afterglow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Recut.RecutTilt

/-! Recut along literal recall. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall


namespace Wall

open AG Lab

variable {R : Roster} {S : Shape R} {A B : Ordnance S}
  {σ τ : Type} [Finite σ] [Finite τ]
  {f : (τ → ℚ) →ₗ[ℚ] σ → ℚ}

namespace Ordnance

/-- Uniform in sector and plaque. -/
def OffersBack (x : (B.usingLabels A.D).Offer τ) (y : A.Offer τ) : Prop :=
  ∀ V c, y.CanTest V c →
    x.CanTest V c ∧ ∀ δ, Bind (A.recall B .id) (x.test δ c) (y.test δ c)

def Quote.Leg.of_called {x : (B.usingLabels A.D).Quote τ} {y : A.Quote τ} {z : A.Quote σ}
    (j : y.Leg z Eq f) (i : x.Leg y (A.called B) .id) :
    x.Leg z (A.called B) f where
  map := j.map.comp i.map
  base := by
    change j.map.base.comp i.map.base = _
    rw [j.base,i.base,LinearMap.comp_id]
  good := j.good.comp i.good
  lit := j.lit.comp i.lit i.good
  run := by
    intro c d hc hd cd D
    exact (j.run hd hd rfl _).trans (i.run hc hd cd D)

lemma Duet.of_called {x y z} {b : A.ChartBook σ}
    (d : Duet b (.plain A f) (.refl ..) .equal y z)
    (g : Bind (A.recall B .id) x y) :
    Duet b (A.recall B f) (.refl ..) .equal x z := by
  obtain ⟨r,h,j,k,jr,kr,e⟩ := d
  obtain ⟨i,ir,t⟩ := g
  refine ⟨r,h,j.of_called i,k,⟨jr.subway.comp ir.subway,False.elim⟩,kr,?_⟩
  have w : (j.of_called i).hom = j.hom.comp i.hom :=
    j.good.deskHom_comp i.good _ _
  erw [w,Desk.Hom.script_comp,t]
  exact e

lemma Duets.of_called {x y z} {b : A.ChartBook σ}
    (d : Duets A b (.plain A f) (.refl ..) .equal y z)
    (g : OffersBack x y) :
    Duets B b (A.recall B f) (.refl ..) .equal x z := by
  obtain ⟨s,h⟩ := d
  refine ⟨s,h.valid,h.portrait,h.event.mono ?_⟩
  rintro i ⟨p,q,e⟩
  obtain ⟨a,c⟩ := g _ _ p
  exact ⟨a,q,fun δ => (e δ).of_called (c δ)⟩

end Ordnance

namespace WT.Almanac

open Ordnance

variable [BM (Space R.k)] [Biv (Space R.k)]
  (p : Almanac R)

/-- All original signed coarse tests are replayable at the same dial.
No desk reinterpretation yet; this isolates age/voucher transfer from
subsequent chamber comparison. -/
def Remembers (A B : Ordnance S) : Prop :=
  ∀ {τ : Type} [Finite τ] (d : Dial S τ) (_ : d.Valid) (i j e)
    {a} (x : Input S i a) (u), p.sign (B.usingLabels A.D) d i j e x u →
    ∃ v, p.sign A d i j e x v ∧ OffersBack u v

variable {p}

lemma Remembers.recut (h : p.Remembers A B)
    (ga : p.Good A)
    {dA : Dial S σ} {dB : Dial S τ}
    (ha : dA.Valid) (hb : dB.Valid) (hf : dB.Includes dA f) (i j e) :
    p.Recut A B dA dB i j e e (A.alcove dA)
      (A.recall B f) .id .equal id (fun _ => id) := by
  intro a x u z hu hz
  obtain ⟨v,hv,ov⟩ := h dB hb i j e x u hu
  exact (ga.dial _ _ hb ha f hf i j e x hv hz).of_called ov

end WT.Almanac
namespace WT.Almanac

open AG.Space

variable [ChowBM R.k] [Biv (Space R.k)] (p : Almanac R)

def Recall : Prop :=
  ∀ {S : Shape R} (A B : Ordnance S),
    A.WTReady → (B.usingLabels A.D).WTReady →
    A.floor = B.floor → A.depth = B.depth → B.N = (fun _ => some 1) →
    p.Remembers A B

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma Recall.api {p : Almanac R} (r : p.Recall)
    (v : ∀ ⦃S : Shape R⦄ ⦃A : Ordnance S⦄, A.WTReady → p.Good A) :
    letI := p.program
    WTCoarsenAPI R := by
  let := p.program
  constructor
  intro S A B a b e ed en _ _ _ _ _ _ _ ha hb hf i j m
  exact (Remembers.recut (r A B a b e ed en) (v a) ha hb hf i j m).tilt
    (v a) (v b) ha hb (fun _ _ _ => rfl)

end WT.Almanac
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
