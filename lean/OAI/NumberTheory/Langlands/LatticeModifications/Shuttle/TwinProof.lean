module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Zipper.ZipCal

/-!
# Produce a paired license
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG Probe PIT Supply

namespace Zipper

lemma Couple.calibrated {I D σ ι : Type} {M : Machine I} [AddCommGroup D]
    [Finite σ] {d : σ → ℕ} {A B : Atlas M d}
    {e : Edict M D ι} {θ s} (h : Couple A B e θ s) (hs : s.origin = 0) :
    (ruler A B θ).Calibrated e (mirror s) where
  accepts a := h.ok a.level
  go {a b} f := h.go (a := a.level) (b := b.level) f
  id a := h.line.map_id a
  comp f g := h.line.map_comp f g
  add := inferInstanceAs h.line.Additive
  rank := h.rank
  label x := (h.label x).trans (mirror.label_add _ hs x).symm
  koszul := h.koszul

end Zipper

namespace Twin
open Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F A : Face} {m : T.Records}
  {p : x.Buttons} {s : ℕ → ℕ} {d : Deck U}

variable [Serre.Available.{0}] [DayLaw] [CastLaw] [CanvasLaw] [Test.RFLaw]

theorem license (h : x.Age U p s d F m)
    {σ : Type} [Fintype σ] {e : σ → ℕ}
    {q : Ruler (x.machine m) Idle (Line ℚ e)} {S : Lab.Stencil σ F}
    (R : (σ → ℂ) → F → ℂ) (k : q.Calibrated (x.edict m U F) S)
    (route : ∀ w, S.route w = R w)
    (map : ∀ w ∈ Probe.upper, R w ∈ F.cone.ctube) :
    Licensed x U F m q R S where
  calibrated := k
  prize {G f t r} plac {Y} y := by
    have valid : (Abacus.mk t q).Valid _ S r f := ⟨plac,k⟩
    obtain ⟨j,hj,draws⟩ := (h.polished.feeds .direct valid).feeds_one y
    refine ⟨j, ?_, draws⟩
    intro w z hw hz
    have soft : S.Soft F.cone w :=
      ⟨hw, Filter.mem_of_superset ((Lab.orthant σ).open_tube.mem_nhds hw)
         fun {u} hu => show S.route u ∈ F.cone.ctube from route u ▸ map u hu⟩
    have b : Light.Pays (x.venue U .direct F m) j (R w) w r := by
      rw [← route]
      exact hj soft
    have b' : Light.Pays (x.venue U .direct F m) j z w r :=
      ⟨b.pos, fun g _ => by rw [b.fare g, hz.fare]⟩
    obtain ⟨_,a⟩ := (h.lights .direct).staffed.bound
    exact b'.glows a hz.mem

variable [Forge.DialLaw] [Forge.WheelLaw] [GridLaw]

lemma pair (h : x.Age U p s d F m) (inc : A ⊆ F) :
    ∃ P R : x.Daywheel p s m A, Cert U F P R := by
  have i := Face.daylot_ok (s := s) inc
  obtain ⟨P,p₁,_⟩ := h.freshWheel i Usage.empty
  have a := Forge.WheelLaw.licit h.basic p₁
  have res : Forge.Reserve (m.station U F) P.atlas.whole :=
    { a.usage with roles := .of_forall fun _ _ _ => Set.mem_univ _ }
  obtain ⟨R,p₂,dj⟩ := h.freshWheel i res
  have b := Forge.WheelLaw.licit h.basic p₂
  have mk : Zipper.Couple P.atlas R.atlas (x.edict m U F)
      (fun a => (A.rays a).path) (A.window F) :=
    { left := a.ready' h.basic (Years.stencil_spokes (L := A.daylot s)).symm
      right := b.ready' h.basic (Years.stencil_spokes (L := A.daylot s)).symm
      uses_left f := a.uses h.basic (fun _ => .of_forall fun _ => le_rfl) f
      uses_right f := b.uses h.basic (fun _ => .of_forall fun _ => le_rfl) f
      disjoint := dj
      basic := h.basic }
  have eq (w) : (A.window F).route w = A.route F w := by rw [A.window_route]
  have map (w) (hw : w ∈ Probe.upper) : A.route F w ∈ F.cone.ctube :=
    (A.safe_route F).maps_closed (A.cone.tube_subset_ctube hw)
  refine ⟨P, R, {
    first := ⟨p₁, a.usage, license h _ (p₁.calibrated h) eq map⟩
    second := ⟨p₂, b.usage, license h _ (p₂.calibrated h) eq map⟩
    couple := mk
    both := license h _ (mk.calibrated rfl)
      (fun w => (Zipper.mirror.route _ w).trans (eq _))
      (fun _ hw => map _ (Zipper.fold_tube hw))
  }⟩

-- No Serre assumption outside.
omit [Serre.Available] in
theorem activate : Law :=
  ⟨fun h _ i _ => pair h i⟩

end Twin

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
