module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Chord
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pins
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Alarm

/-! Construction of a bounded solution. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG

variable {R X Y C : DGCat.{0}} [Stable X] [Stable Y] [Stable C]
    {P : Price X.triCat} {Q : Price Y.triCat} {H : Price C.triCat} {j : Enh R X}
    {ι κ : Type} {U : Test ι} {V : Test κ}
    {a : Enh X (U.Rep C)} {b : Enh Y (V.Rep C)}
    {hot : V.Packet → Prop} {also : U.Packet → Prop}
    {M : Type} [RoofLaw] [Stable R]
    {s : Nick M R (U.Rep Y)} {t : V.Packet → Nick M R X}

attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.post DGCat.instCategoryObj

omit [RoofLaw] [Stable R] in
theorem alarm_src (w : Stove P j)
    (hx : Aura P H a also) (hy : Aura Q H b hot)
    (e : ∀ q, hot q → Chord a b q s (t q)) :
    (∀ i, Pipe P j Q ((vert _ i).enh.comp s.src)) ↔
      (∀ q, hot q → Pipe P j P (t q).src) :=
  alarm (fun q k => Nonempty.map Row.srcIso (e q k)) hx hy w

omit [RoofLaw] [Stable R] in
theorem alarm_tgt (w : Stove P j)
    (hx : Aura P H a also) (hy : Aura Q H b hot)
    (e : ∀ q, hot q → Chord a b q s (t q)) :
    (∀ i, Pipe P j Q ((vert _ i).enh.comp s.tgt)) ↔
      (∀ q, hot q → Pipe P j P (t q).tgt) :=
  alarm (fun q k => Nonempty.map Row.tgtIso (e q k)) hx hy w

theorem buildRack (h : Hearth P j) (w : Stove P j)
    (hx : Aura P H a also) (hy : Aura Q H b hot)
    (e : ∀ q, hot q → Chord a b q s (t q))
    (src : ∀ q, hot q → Pipe P j P (t q).src)
    (smoke : Smokes P j U Q s.tgt) :
    ∃ r : Rack M X Y U V,
      (r.S.Both (Pins P Q) ∧ Nonempty (r.S.pre j ≅ s)) ∧
      ∀ q, hot q → (r.T q).Both (fun F => P.MapBounded P F.h) ∧ Nonempty ((r.T q).pre j ≅ t q) := by
  have s₁ := (alarm_src w hx hy e).mpr src
  have s₂ := fast hx hy w smoke
  have tg := (alarm_tgt w hx hy e).mp s₂
  have good (q) : ∃ n : Nick M X X, hot q →
      n.Both (fun F => P.MapBounded P F.h) ∧ Nonempty (n.pre j ≅ t q) := by
    by_cases k : hot q
    · obtain ⟨n,r⟩ := pipe_extend h h.dc (a := t q) ⟨src q k,tg q k⟩
      exact ⟨n, fun _ => r⟩
    · exact ⟨⟨X.eta,X.eta,fun _ => 𝟙 _⟩, fun hk => (k hk).elim⟩
  choose T u using good
  have v := w.works hy.dc
  obtain ⟨S,z⟩ := realize_extend h (a := s) (good := Pins P Q)
    (fun _ g => g.realizes h.dc hy.dc)
    ⟨v.pointwise _ s₁, v.pointwise _ s₂⟩
  exact ⟨⟨S,T⟩,z,u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
