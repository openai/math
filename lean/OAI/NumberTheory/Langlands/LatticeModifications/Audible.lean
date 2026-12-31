module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Skyfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Beacon.BeaconGale
public import OAI.NumberTheory.Langlands.LatticeModifications.TailInvariant

public import OAI.NumberTheory.Langlands.LatticeModifications.Strict

/-! # Audible climates

Obtain physical counterevidence to a pressure claim.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Campaign
open scoped Ac

open Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable [GenericKit.{0}] {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

namespace Capsule

variable [Serre.Available.{u}] {c : Capsule C (r.poses a)} {v : Viewport U}

omit [Serre.Available.{u}] in
private lemma chime_ray {q : c.Dials v} (h : Chime (c.cut q.1)) (H : ℝ) :
    Chime (c.ray v H q) := by
  have eq (x y) (e : c.cut q.1 x = c.cut q.1 y) :
      c.ray v H q x = c.ray v H q y := by
    unfold ray scan rainCost; rw [e]
  exact ⟨fun _ _ => eq _ _ (h.1 ..), fun _ _ i j k => eq _ _ (h.2 _ _ i j k)⟩

theorem audible [BeaconAPI.{u}] [U.CI] (v : Viewport U) (valid : c.Valid U)
    (chime : ∀ᶠ i in U.f, Chime (c.cut i))
    {w} (climate : r.Climate U a c (r.AllowsMark a) w) :
    Audible r U a w v.width (c.book valid v).book.surface := by
  intro m H hH X site d hd miss
  obtain ⟨V, h⟩ := c.exists_beacon v valid m H hH
  have proj : Tendsto (fun q => q.1) V.f U.f := by
    intro _ hs
    apply h.follows
    exact fun _ _ => (eventually_mem_set.mpr hs).mono fun _ hi _ => hi
  obtain ⟨b,hb,fail⟩ := h.fails miss hd
  have fail' : ∀ᶠ q in V.f, ∃ x, c.ray v H q (site q.1 x) ≤ v.width q.1 * b := by
    filter_upwards [fail]
    rintro q ⟨z,⟨x,rfl⟩,h⟩
    exact ⟨x,h.le⟩
  obtain ⟨J,W,g,hg,x,hx⟩ := refine_exists fail'
  let f j := (g j).1
  have hf : Tendsto f W.f U.f := proj.comp hg
  let s : Skyfall (r.reindex f) W a w (v.width ∘ f) H := by
    refine
      { rain := fun j => c.ray v H (g j)
        width_pos := fun j => v.width_pos (f j)
        height_pos := hH
        nonneg := ?_
        chime := ?_
        weather := ?_ }
    · exact (hg.eventually (h.range hH.le)).mono fun _ hh x => (hh x).1
    · exact (hf.eventually chime).mono fun _ hh => chime_ray hh H
    · intro B n ε he
      rw [Station.allowsMark_reindex]
      exact hg.eventually (h.forecast hH climate n ε he B)
  refine ⟨J,W,f,hf,s,?_,b,hb,x, .of_forall hx⟩
  intro set d hd hit a ha
  exact hg.eventually (h.high hit hd ha)

end Capsule

namespace Station

open FieldSetup Compression

variable {K : LabelKit} {R : RateAtlas K}
  [HaveTrajectory] [ShellAPI]
  (D : ∀ i, Vox R p (C i)) (g : Gears) (P : Reserve)

theorem chimes (valid : r.Valid U a)
    (hv : ∀ᶠ i in U.f, (D i).choir.Valid) :
    ∀ᶠ i in U.f, Chime ((r.capsule D g P a).cut i) := by
  filter_upwards [valid.keeps_strict, hv] with i strict h
  constructor
  · exact r.cut_remark h P a i strict
  · intro x y off str lab
    exact r.cut_inFilm h P a i strict
      ⟨fun k => (Scope.Quake.Pair.inFilm_blur (str k)
        (lab k |>.imp fun _ eq => eq.symm)),off⟩
