module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Selvedge
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Embroidery
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Show
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# Reprinting via rays

A ray prism (`../FullTest/Show`) lets us repeat the computation
of the native projective pencil with the same matrices in
the stricter presentation. Thus `Copy`. Under covering conditions
we use Licence on this pair of pencils to identify evaluations
and obtain `Receipt`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax
open Bonus Emission PIT Supply FullTest _root_.CategoryTheory DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {σ : Type} {d : σ → ℕ}

variable {P : Port K T} {p : P.x.Buttons} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}

section

variable [Finite σ] {L : Daylot σ} {z : P.x.Floatwheel p P.m L}

private theorem peal [Forge.WheelLaw] [GridLaw] (h : Show P s π)
    (ok : L.Ok P.F s) (ready : z.Ready P.U P.F) (budget : π z.atlas.whole) :
    (stock P π).Ray (L.stencil P.F) z.atlas 0 (fun a => (L.ray a).path) := by
  have licit := Forge.WheelLaw.licit h.old.basic ready
  refine h.lit.ray ⟨licit, ?_, licit.usage, budget,
      (Years.stencil_spokes (x := P.x) (m := P.m) (U := P.U)).symm⟩
    (fun a b => (ok.sun a).nonneg b)
  -- As in Kitbox.paneled
  intro a
  let q := P.x.spokes p P.m L a
  filter_upwards [(Forge.Wheel.Ok.deploy ready a).loaded] with i r
  exact ⟨q.net.mode i, inferInstance, (z a i).panel,
    fun j t => (r.spark j t).1,fun j => (r.chip j).plain,q.net.select i,rfl⟩

private theorem calibrated
    (l : (stock P π).Ray (L.stencil P.F) z.atlas 0 (fun a => (L.ray a).path)) :
    z.ruler.Calibrated P.bill.edict (L.stencil P.F) where
  accepts t := l.ready.ok t.level
  go {t u} f := l.ready.go (x := t.level) (y := u.level) f
  id t := l.ready.line.map_id t
  comp f g := l.ready.line.map_comp f g
  add := l.ready.lineAdd
  rank := l.ready.rank
  label := l.ready.label
  koszul := l.ready.koszul

private theorem imprint [MoritaLaw] (h : Show P s π)
    (l : (stock P π).Ray (L.stencil P.F) z.atlas 0 (fun a => (L.ray a).path)) :
    Copy P π z.ruler where
  runs := (calibrated l).toRuns
  acts := {
    allowed t := l.ok t.level
    go {t u} f := l.go (x := t.level) (y := u.level) f
    id t := l.line.map_id t
    comp f g := l.line.map_comp f g
  }
  shared i _ _ f a b := l.map_eq (h.context i) f (h.spot a) (h.spot b)
  add := l.lineAdd
  koszul := l.pencil.koszul

end

variable [GridLaw] [MoritaLaw]

theorem WeakBound.copy [Forge.WheelLaw] {r : Rule P d}
    (h : Show P s π) (l : WeakBound P π p s r) : Copy P π r := by
  induction l with
  | day ok ready budget => exact imprint h (peal h ok ready budget)
  | cut j add k _ ih => exact ih.cut j add k

omit [MoritaLaw] in
theorem day_calibrated [Forge.WheelLaw] [Finite σ] {L : Daylot σ} {z : P.x.Floatwheel p P.m L}
    (h : Show P s π) (ok : L.Ok P.F s) (ready : z.Ready P.U P.F) (budget : π z.atlas.whole) :
    z.ruler.Calibrated P.bill.edict (L.stencil P.F) :=
  calibrated (peal h ok ready budget)

variable {v : Lab.Stencil σ P.F} {r : Rule P d}

section

variable [Fintype σ] (u : Copy P π r) (c : r.Calibrated P.bill.edict v)
    (h : Show P s π) (emb : P.Embroidered s)
    (cov : v.Covers P.F.cone)
    (ent : v.route.Enters (Lab.orthant σ) P.F.cone)

include h emb cov ent

theorem Copy.embroidery {Y : Mint P.heart} (y : Y.Good 1) {m e} (ce : e.Certified)
    {z : P.Sibling m e} (w : P.Monitor s Y π z)
    (x : P.bill.studio.Sightline P.F.cone m Y) : Port.Embroidery x w (u.film c) :=
  emb _ y h.arsenal ce x w _ (h.correct.high _ ent) cov

include u c in
theorem Copy.receipt : Receipt P π s r where
  toPrint := u.toPrint
  add := u.add
  koszul := u.koszul
  agrees {Y} y _ _ ce _ w x := by
    obtain ⟨b,pin,-⟩ := u.embroidery c h emb cov ent y ce w x
    refine ⟨fun t => Functor.isoWhiskerRight b ((evaluation ..).obj t),
      fun f X => (b.hom.app X).naturality f, fun j t hj => ((pin t).2 j hj).trans ?_⟩
    change _ ≫ Y.up.map (𝟙 _) = _
    exact (congrArg (_ ≫ ·) (Y.up.map_id _)).trans (Category.comp_id _)

end

theorem Bound.receipt [Forge.WheelLaw]
    (h : Show P s π) (emb : P.Embroidered s) (b : Bound P π p s r) : Receipt P π s r := by
  induction b with
  | @day σ _ _ ok cov ent _ ready budget =>
    let := Fintype.ofFinite σ
    have l := peal h ok ready budget
    exact (imprint h l).receipt (calibrated l) h emb cov ent
  | cut j add k _ ih => exact ih.cut j add k

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
