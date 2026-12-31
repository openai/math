module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Ledge
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.OrbAPI

/-! # Orb comparison from slip kernel pulls -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Emission Supply PIT Pair Illum Borealis DG Lab Euler MvPolynomial
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {e : Spool f U}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {wide : Qty → Prop} {x : Bare e F m c wide}

variable {pose : Qty → ℚ → Prop} {t : XP.Narrow (f.years I)} {a : ℚ}
variable {u : Paid e F m c t a pose}
variable {M : Type} {G : Face}
variable {wm : Qty → Prop} {y : Bare e G m c wm}
variable {d : Deal y.hall x.hall M} {d' : Deal y.hall u.hall M}
variable {q : MvPolynomial (Option F) ℂ} {χ : x.hall.cat → ℂ}
variable {bank : Pair.Bank (f.A U)}
variable {o : Orb x.finder u.finder u.lens x.scope u.scope}

/-- Move the X transaction to paid. -/
def Change (x : Bare e F m c wide) (u : Paid e F m c t a pose)
    (y : Bare e G m c wm)
    (d : Deal y.hall x.hall M) (d' : Deal y.hall u.hall M) : Prop :=
  ∀ i k (σ : Slip x u i k) j z,
    d'.ker j k z = (y.hall.wire j ◁ₐ σ.incl).pull (d.ker j i z)

/-- Hypothesis for the landing bridge (Janus) -/
def Bridge (x : Bare e F m c wide) (u : Paid e F m c t a pose)
    (y : Bare e G m c wm)
    (d : Deal y.hall x.hall M) (d' : Deal y.hall u.hall M) : Prop :=
  ∀ o : Orb x.finder u.finder u.lens x.scope u.scope,
    o.Good →
    (∀ n j z, d'.swap.ker (o.tile' n) j z =
      ((o.δ n).inv ▷ₐ y.hall.wire j).pull (d.swap.ker (o.tile n) j z)) →
    ∀ μ : o.mid → ℝ, (IsCharge μ ∧ ∃ L, ∀ Z, |μ Z| ≤ L * o.priceMid.mass Z) →
    ∃ (h : Landing (f.A U)) (r : Port x.hall.batch h) (p : Port u.hall.batch h)
      (w : h.cat → ℝ),
      Overlap d'.swap.batch d.swap.batch
        (x.setup.booth o.band o.plate.budget o.price) p r ∧
      h.Bounded w ∧ (∀ Z, w (r.obj Z) = μ (o.old Z)) ∧
      (∀ Z, w (p.obj Z) = μ (o.new Z))

variable {j : y.hall.ix} {i : x.Eye} {k : u.Eye} {z : M}

private lemma crampon (σ : Slip x u i k)
    (eq : d'.ker j k z = (y.hall.wire j ◁ₐ σ.incl).pull (d.ker j i z)) :
    d'.swap.ker k j z = (σ.incl ▷ₐ y.hall.wire j).pull (d.swap.ker i j z) := by
  simp only [Deal.swap]
  rw [eq, ← Mor.seq_pull, ← Mor.seq_pull, tBraid_nat]

theorem Change.orbRule (h : Change x u y d d') (n : o.plate.Point)
    (j : y.Eye) (z : M) :
    d'.swap.ker (o.tile' n) j z =
      ((o.δ n).inv ▷ₐ y.hall.wire j).pull (d.swap.ker (o.tile n) j z) := by
  have σ : Slip x u (o.tile n) (o.tile' n) := ⟨rfl,(o.width n).symm⟩
  rw [o.inverse]
  exact crampon σ (h _ _ σ j z)

variable {r : ℕ} {v : ℝ}

/-- Landing from a shared prism. -/
theorem Bridge.ledge (h : Bridge x u y d d') (transit : Change x u y d d')
    (earn : Earns t U F a m c r v χ q)
    (light : Attractive bank x χ)
    (ho : o.Good) :
    Ledge bank d d' q χ := by
  obtain ⟨k,cash⟩ := earn.credit
  obtain ⟨μ,bal,old,new⟩ := ho.balance cash
  obtain ⟨b,r,p,w,ov,bdd,dry,wet⟩ := h o ho transit.orbRule μ bal
  obtain ⟨K,hK⟩ := light o.z ho.fits.tube o.band ho.fits.band
  refine ⟨_,K,b,p,r,w,x.setup.good ho.fits.band,hK,ov,bdd,
    funext fun Z => ((dry Z).trans (old Z)).symm,fun Z => ?_⟩
  erw [wet, new]
  exact Complex.ext rfl (earn.reading Z)

variable [OrbAPI] [CoreLaw] [XP.Service] [BookLaw]
variable {b : (f.years I).Buttons} {s : ℕ → ℕ}

/-- X fiscal bridge. -/
theorem lunar (h : Bridge x u y d d') (transit : Change x u y d d')
    (inert : f.W.Inert)
    (hb : t.Backed U F a m b s)
    (top : ∃ z, u.allows z 0)
    (pos : r ≠ 0)
    (maker : Maker t U F a m c r v χ)
    (light : Attractive bank x χ) :
    ∃ q, Earns t U F a m c r v χ q ∧ Ledge bank d d' q χ := by
  obtain ⟨q,e⟩ := pale hb u inert pos maker
  obtain ⟨o,g⟩ := OrbAPI.get x.finder u.finder u.lens inert hb x.isOpen u.isOpen top
  exact ⟨q,e,h.ledge transit e light g⟩

omit [CoreLaw] [XP.Service] [BookLaw] in
theorem magnetic
    (inert : f.W.Inert)
    (hb : t.Backed U F a m b s)
    (top : ∃ z, u.allows z 0) : Magnetic x := by
  obtain ⟨o,g⟩ := OrbAPI.get x.finder u.finder u.lens inert hb x.isOpen u.isOpen top
  exact ⟨o.z,g.fits.tube,_,inferInstance,_,_,o.band,_,g.fits.band,x.setup.good g.fits.band⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
