module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Songbook
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Lace
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Central concourse and numerical agreement

* For changing choice of rich palette in the measurement: if at least
  one palette has panel-cover and brief, the **maximal** palette (colors
  at this slot in the appointment face) does. Thus a single concourse
  can include all such choices.
* With a harmonious pricing, the scalar value is preserved.
* For the rank appointment even after passing to a thinner palette:
  uniqueness via direct, given scalar-value agreement at terminals.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

section

open Concourse DG Film MvPolynomial

lemma Concourse.Echo.cost {G K : Face} {C D : DGCat.{0}}
    {f : Tariff G C} {g : Tariff K D} {a : C ⟶ D} (t : Echo f g a)
    {X Y} (i : a.obj X ≅ Y) :
    eval 0 (f X) = eval 0 (g Y) := by
  rw [← t i, ← runeAt_nil, runeAt_watch,map_zero,List.map_nil,runeAt_nil]

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {P : Pulp W} {G : Face}

namespace Pulp

lemma CoversPanel.broaden {K} (s : G ⊆ K) (h : P.CoversPanel G) :
    P.CoversPanel K := by
  obtain ⟨B,h⟩ := h
  refine ⟨max B 0, fun p => ?_⟩
  obtain ⟨x,e,b⟩ := h p
  refine ⟨G.extendTo K x, (P.panels_extendTo s x).trans e, ?_⟩
  intro a
  rw [Face.extendTo_apply,Face.extend_apply]
  split
  · exact (b _).trans (le_max_left ..)
  · rw [abs_zero]; exact le_max_right ..

lemma CoversPanel.thin_under {g : Rise P.l Unit}
    (z : g.Tags) {K : Face} (s : G ⊆ K) (eq : G.slots = K.slots) (h : P.CoversPanel G) :
    P.Thin G K := by
  obtain ⟨x,w⟩ := h.surj z ((P.gauge z K).width (orth K).unit)
  refine ⟨s,eq,x,_,(orth K).unit_pos, ?_⟩
  funext j
  obtain ⟨i,rfl⟩ := ((g.solo z).ray (g.solo_sound z)).surjective j
  rw [← gauge_width,← gauge_width,w]

lemma Brief.maximal [VelocityKit.{0}]
    {g : Rise P.l Unit} {z : g.Tags} {j : ℕ} {d : Diadem g} {k : Crown d} {c : Census}
    (e : P.Brief z G j k c) (h : P.CoversPanel G) :
    let K := P.face.onSlots {j}
    P.Brief z K j k c ∧ P.CoversPanel K ∧ P.Thin G K := by
  have eq : (P.face.onSlots {j}).slots = {j} := by
    rw [Face.slots_onSlots, ← e.slots]
    exact Finset.inter_eq_right.mpr (Face.slots_mono e.sub)
  have s : G ⊆ P.face.onSlots {j} :=
    fun _ m => Face.mem_onSlots.mpr ⟨e.sub m,e.slots ▸ Finset.mem_image_of_mem _ m⟩
  exact ⟨{ e with sub := Face.onSlots_subset _ _, slots := eq }, h.broaden s,
    h.thin_under z s (e.slots.trans eq.symm)⟩

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {pol : P.act.Polished} {c : Seal.Mode}
  {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U}

lemma Credited.iso {μ χ} (p : P.Credited pol G c b w i μ χ) {X Y} (e : X ≅ Y) :
    χ X = χ Y := by
  obtain ⟨ν,m,_,f⟩ := p.priced
  rw [← f, ← f,
    m.iso ((P.direct pol (bareDepot W.bg.N.op c) G b w i).h.mapIso e)]

lemma Credited.unique {μ ν χ ψ} (p : P.Credited pol G c b w i μ χ)
    (q : P.Credited pol G c b w i ν ψ) (far : b.Far w) (h : ∀ H, 1 ≤ H → μ H = ν H) :
    χ = ψ := by
  have g : P.Credited pol G c b w i ν χ :=
    p.congr ((far.lim.eventually (Filter.eventually_ge_atTop 1)).mono fun _ t => h _ t)
  exact funext fun X => (g.bill X).trans (q.bill X).symm

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
