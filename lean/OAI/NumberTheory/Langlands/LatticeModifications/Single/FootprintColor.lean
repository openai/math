module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.FootprintComp
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EchoDuel
public import OAI.NumberTheory.Langlands.ChargePull
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tuning

/-!
# Compare colors (pairing charges) from a footprint
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open scoped Ac

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}

variable {e : Spool f U} {c : Seal.Mode}
  {F G F' G' : Face} {m n : f.records I}
  {u v u' v' : Qty → Prop} {Z : Type}

variable (x : Bare e F m c u) (y : Bare e G m c v)
  (X : Bare e F' n c u') (Y : Bare e G' n c v')

variable {x y X Y}
  {gx : x.O.venue.C ⟶ X.O.venue.C} {gy : y.O.venue.C ⟶ Y.O.venue.C}
  {d : Deal x.hall y.hall Z} {D : Deal X.hall Y.hall Z}

section
omit [Serre.Available] [Db.Law]
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {bk : Bank S}

private lemma quotes_charge {b : Base S} {s : Format} {t : Station b s}
    {χ K} (h : Quotes bk t χ K) : IsCharge χ := by
  obtain ⟨-,a,b,u,v,f⟩ := h
  obtain ⟨_,l,-⟩ := u _ Set.countable_empty
  obtain ⟨_,r,-⟩ := v _ Set.countable_empty
  intro _ _ _ h
  rw [f,f,f,l.charge h,r.charge h]
  ring

lemma lit_charge {t : Hall S} {χ} (h : Deal.Lit bk t χ) : IsCharge χ := by
  obtain ⟨_,-,_,l,r⟩ := h
  intro _ _ _ h
  exact Complex.ext (quotes_charge l h) (quotes_charge r h)

end

private lemma pull_reel {χ} (h : Deal.Lit (stepBank U _) X.hall χ)
    (a : Arch x.hall.toHouse X.hall.toHouse) (p : Flick x.O X.O gx)
    (j : a.send = p.reel.play) : gx.pull χ = χ ∘ a.obj := by
  funext k
  unfold Function.comp Arch.obj
  rw [j]
  exact (lit_charge h).iso (p.directs.some.app k).symm

private lemma fit {p : Flick x.O X.O gx} {i : x.Eye} {k : X.Eye} {δ}
    (h : p.Glow x.lens X.lens i k δ) :
    p.Glow x.lens X.lens i k δ ∧ GlowClean e.d (f.zone U) δ.hom :=
  ⟨h,Flick.clean (δ := δ) e x.finder.sharp X.finder.sharp h⟩

variable [GeneralizedBooleanAlgebra Z] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
  {χ : X.hall.cat → ℂ} {ψ : Y.hall.cat → ℂ}
  (h : Footprint x y X Y gx gy d D) (l : f.W.Inert)
  (hd : d.Plays (stepBank U _)) (hD : D.Plays (stepBank U _))
  (hx : Deal.Lit (stepBank U _) x.hall (gx.pull χ)) (hy : Deal.Lit (stepBank U _) y.hall (gy.pull ψ))
  (hX : Deal.Lit (stepBank U _) X.hall χ) (hY : Deal.Lit (stepBank U _) Y.hall ψ)
include h

include l hd hD hx hy hX hY in
lemma Footprint.color_of_x [IsIso gy] (s : Present X x) (ω) :
    d.color (stepBank U _) ω (gx.pull χ) (gy.pull ψ) = D.color (stepBank U _) ω χ ψ := by
  obtain ⟨p,q,g⟩ := h
  obtain ⟨r,hr⟩ := q.flick.turn
  choose i hi using s
  choose α hα using fun k => p.lift (i k) k (hi k).symm
  choose t ht using q.present
  choose ε hε using fun j => q.lift j (t j) (ht j)
  have glow (j) : r.Glow Y.lens y.lens (t j) j (ε j).symm :=
    Album.Glows.back (δ := ε j) (q.glow (hε j)) hr
  obtain ⟨_,hc,⟨a,la,ca⟩,⟨b,lb,cb⟩⟩ :=
    swing (lhs := x.setup) (rhs := y.setup) (lhs' := X.setup) (rhs' := Y.setup)
      (f := p.flick.reel) (g := r.reel)
      d D (echoLatch e.toEcho l) (echoDuel e.toEcho) hd.valid.credit
      p.flick.shift r.shift i t α (fun j => (ε j).symm)
      (fun k => fit (p.glow (hα k))) (fun j => fit (glow j))
      (fun k j => (g (hα k) (hε j)).1) (fun k j => (g (hα k) (hε j)).2)
  refine Deal.bracket hd hD hx hy hX hY ca cb hc (pull_reel hX a p.flick la) ?_ ω
  exact ((lit_charge hY).inv_pull gy).symm.trans (pull_reel hy b r lb)

include l hd hD hx hy hX hY in
lemma Footprint.color_of_y [IsIso gx] (t : Present Y y) (ω) :
    d.color (stepBank U _) ω (gx.pull χ) (gy.pull ψ) = D.color (stepBank U _) ω χ ψ :=
  (Deal.color_swap hd hx hy ω).symm.trans
    ((h.swap.color_of_x l hd.swap hD.swap hy hx hY hX t ω).trans
     (Deal.color_swap hD hX hY ω))

end OAI.NumberTheory.Langlands.LatticeModifications.Single
