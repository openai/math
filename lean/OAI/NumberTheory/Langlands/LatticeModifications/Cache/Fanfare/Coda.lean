module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Allegro
import OAI.NumberTheory.Langlands.LatticeModifications.Test.High

/-! # Carriage from hot ringing -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG

private lemma conveys {X Y : DGCat.{0}} [Stable X] [Stable Y]
    {A : Ac.{0}} [Tensor A] {e : Performance X A} {f : Performance Y A}
    {N : Type} {d : Filter N} {a : A} {g : Mor a a}
    {p : Beats d e a} {q : Beats d f a} {F : Enh X Y}
    (h : (p.buzz g).Echo (q.buzz g) F.h) :
    Conveys e f g F := by
  intro x
  obtain ⟨i, k⟩ := h x
  refine ⟨i, ?_⟩
  change F.h.map (atV (hum e g) x) ≫ i.hom = i.hom ≫ atV (hum f g) _ at k
  erw [hum_g, hum_g] at k
  exact k

open Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable [Years.SummerLaw] [RoofLaw] [Rollout.Tools]
variable (k : Festive h) (last : Encore h)
  (n : Loud t)

namespace Duet

variable {s : Bench.Setting U (seats x)} {w : s.Watts}
  {eX : Performance h.X (Choir x U)}
  {eY : Performance h.Y (Choir x U)}
  {a : Choir x U}
variable {g : Mor a a} (d : Duet h w eX eY g)

include k last n d

omit [Rollout.Tools] in
lemma codaT {q} (hq : t.HotY q) :
    (t.rack.T q).Both (Conveys eX eX g) := by
  let := k.X.ci
  let := inhabited_tails (Hall x U)
  obtain ⟨z, hz⟩ := k.X.tube
  have dc := k.X.dc hz
  have b := n.realizes.boundedT hz hz q hq
  constructor
  · apply conveys (p := d.r) (q := d.r)
    exact allegro (cpx.control h.X) (last hz h.X) dc dc b.1
      (fun v w => (n.clearT' v w hq).1)
      (fun v => (d.ringsT n v hq).1)
  · apply conveys (p := d.r) (q := d.r)
    exact allegro (cpx.control h.X) (last hz h.X) dc dc b.2
      (fun v w => (n.clearT' v w hq).2)
      (fun v => (d.ringsT n v hq).2)

set_option backward.isDefEq.respectTransparency.types false in
lemma codaS (p) :
    (atS t p).Both (Conveys eX eY g) := by
  let := k.X.ci
  let := inhabited_tails (Hall x U)
  obtain ⟨z, hz⟩ := k.X.tube
  obtain ⟨w, hw⟩ := k.Y.tube
  have b := n.realizes.boundedS hz hw
  have rows : ByRows (Y := h.Y) h.tX.gen t.HotX := fun v w =>
    ((k.X.resolves _ ((n.tail v).and (n.tail w))).presented _).toControl
  constructor
  · apply conveys (p := d.r) (q := d.r')
    exact allegro_parts (F := t.rack.S.src)
      (cpx.control _) (last hz _) (k.X.dc hz) (k.Y.dc hw)
      (fun z => (b z).1) h.tX.gen t.HotX rows
      (fun _ _ _ _ h₁ h₂ => (n.clearS' h₁ h₂).1)
      (fun _ _ h₁ => (d.ringsS n h₁).1) (h.tX.gen.obj p)
  · apply conveys (p := d.r) (q := d.r')
    exact allegro_parts (F := t.rack.S.tgt)
      (cpx.control _) (last hz _) (k.X.dc hz) (k.Y.dc hw)
      (fun z => (b z).2) h.tX.gen t.HotX rows
      (fun _ _ _ _ h₁ h₂ => (n.clearS' h₁ h₂).2)
      (fun _ _ h₁ => (d.ringsS n h₁).2) (h.tX.gen.obj p)

end Duet

include k last n in
lemma coda [Shuttle.TicketLaw] : Carries t := by
  intro s w eX eY a g ex ey ha
  obtain ⟨d⟩ := k.stile.duet g ex ey ha
  exact ⟨Duet.codaS k last n d, fun _ => Duet.codaT k last n d⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
