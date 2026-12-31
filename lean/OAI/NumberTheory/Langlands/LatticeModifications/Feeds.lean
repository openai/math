module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pays
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneBeam
public import OAI.NumberTheory.Langlands.AF.InRoll
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.LatticeModifications.Pile
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Feeding a roll at all softly accessible points -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab DG Probe _root_.CategoryTheory _root_.Filter Topology

variable {ι κ σ : Type} {L : Lab ι} {K : Lab κ}

namespace Lab.Stencil

variable [Finite σ] {s : Stencil σ ι} {w : σ → ℂ}

/-- Upper point where the stencil lies locally over the closed tube. -/
def Soft (s : Stencil σ ι) (L : Lab ι) (w : σ → ℂ) : Prop :=
  w ∈ upper ∧ ∀ᶠ u in 𝓝 w, s.route u ∈ L.ctube

theorem Soft.closed (h : s.Soft L w) : s.route w ∈ L.ctube :=
  h.2.self_of_nhds

theorem Soft.map (h : s.Soft L w) {p} (e : Route.Safe p L K) {t : Stencil σ κ}
    (j : ∀ u, t.route u = p (s.route u)) :
    t.Soft K w :=
  ⟨h.1, h.2.mono fun u hu => j u ▸ e.maps_closed hu⟩

theorem soft (hw : w ∈ upper) (h : s.route w ∈ L.tube) : s.Soft L w :=
  ⟨hw, mem_of_superset (s.route.continuous.continuousAt (L.open_tube.mem_nhds h))
    fun _ a => L.tube_subset_ctube a⟩

end Lab.Stencil

variable [Fintype σ] {d : σ → ℕ} {V : Venue L} {s : Stencil σ ι}
  {M N : Metal} {r a : ℝ}

namespace Light

/-- Pays at all soft points. -/
def Softly (V : Venue L) (j : Light V.C M d) (s : Stencil σ ι) (r : ℝ) :=
  ∀ ⦃w⦄, s.Soft L w → Pays V j (s.route w) w r

namespace Softly

variable {j : Light V.C M d} (h : Softly V j s r)
include h

theorem shines {b} (v : V.P.Bench b) : Shines j L s V.P.price r :=
  fun _ hw hz => (h (Stencil.soft hw hz)).glows v hz

theorem post [ComparisonAPI] (m : M.Good)
    {F : M.C ⟶ N.C} (f : F.Shows M.price N.price a) :
    Softly V (Light.post j F) s (r * a) :=
  fun _ hw => (h hw).post hw.1 m f

theorem comp {t : Stencil σ κ} {p} (e : Route.Safe p K L)
    (u : ∀ z, s.route z = p (t.route z)) {W : Venue K} {F : W.C ⟶ V.C}
    (f : ∀ ⦃z⦄, z ∈ K.ctube → W.P.Quotes V.P F.obj z (p z) a) :
    Softly W (F ≫ j) t (a * r) :=
  fun w hw => (h (hw.map e u)).comp (u w ▸ f hw.closed)

end Softly
end Light

variable {G : Graph} {H : Heart} {R : Roll G (Line ℚ d) H.C}

private theorem draws_aux {T C A B : Type}
    [SmallCategory T] [SmallCategory C] [SmallCategory A] [SmallCategory B]
    {P : Portrait T B A} {R} {g : G.Rep C} {j : C ⥤ B}
    (h : P.Draws R (g.post j)) {G' : Graph} (f : Graph.Map G' G) :
    P.Draws (R.pre f) ((g.pre f).post j) :=
  ⟨h.some.pre f⟩

omit [Fintype σ] in
theorem Light.draws_pre {C : DGCat.{0}} {j : Light C M d} {R} {g : G.Rep C.Obj}
    (h : Light.Draws j R g) {G' : Graph} (f : Graph.Map G' G) :
    Light.Draws j (R.pre f) (g.pre f) :=
  draws_aux h f

namespace Lab.Venue

/-- Can feed with this roll at this scale, for any good mint. -/
structure Feeds (V : Venue L) (g : G.Rep V.C.Obj) (s : Stencil σ ι)
    (R : Roll G (Line ℚ d) H.C) (r : ℝ) : Prop where
  pos : 0 < r
  feeds {Y : Mint H} {a} (y : Y.Good a) :
    ∃ j, Light.Softly V j s (r*a) ∧ Light.Draws j (R.post Y.up) g

namespace Feeds

variable {g : G.Rep V.C.Obj} (h : V.Feeds g s R r)
include h

theorem feeds_one {Y : Mint H} (y : Y.Good 1) :
    ∃ j, Light.Softly V j s r ∧ Light.Draws j (R.post Y.up) g := by
  simpa only [mul_one] using h.feeds y

theorem beam {b} (v : V.P.Bench b) {Y : Mint H} (y : Y.Good 1) :
    ProbeBeam L s (R.post Y.up) V.P.price g r := by
  obtain ⟨_,w,u⟩ := h.feeds_one y
  exact ⟨_, w.shines v, u⟩

theorem restrict {R'} (e : R.Match R') : V.Feeds g s R' r := by
  refine ⟨h.pos, fun y => ?_⟩
  obtain ⟨_,w,u⟩ := h.feeds y
  exact ⟨_, w, ⟨u.some.restrict (e.post _)⟩⟩

theorem pre {G' : Graph} (f : Graph.Map G' G) : V.Feeds (g.pre f) s (R.pre f) r := by
  refine ⟨h.pos, fun y => ?_⟩
  obtain ⟨_,w,u⟩ := h.feeds y
  exact ⟨_,w,Light.draws_pre u f⟩

theorem post {J : Heart} {F : AF H.C J.C} (f : F.Scales a) (a0 : 0 < a) :
    V.Feeds (H := J) g s (R.post F.inRoll) (r * a) := by
  refine ⟨mul_pos h.pos a0, fun y => ?_⟩
  rw [mul_assoc]
  exact h.feeds (y.pull f a0)

theorem of_iso {b} (i : b ≅ g) : V.Feeds b s R r := by
  refine ⟨h.pos, fun y => ?_⟩
  obtain ⟨j,w,u⟩ := h.feeds y
  exact ⟨_,w,⟨u.some.ofIso (Graph.Rep.isoPost (Graph.Rep.isoPost i j.h) _)⟩⟩

theorem comp {t : Stencil σ κ} {p} (e : Route.Safe p K L)
    (u : ∀ z, s.route z = p (t.route z)) {W : Venue K} {F : W.C ⟶ V.C}
    (f : ∀ ⦃z⦄, z ∈ K.ctube → W.P.Quotes V.P F.obj z (p z) a)
    {b : G.Rep W.C.Obj} (i : Nonempty (b.post F.h ≅ g)) :
    W.Feeds b t R (a*r) := by
  refine ⟨mul_pos (f (K.tube_subset_ctube K.base_mem)).pos h.pos, fun y => ?_⟩
  obtain ⟨j,w,v⟩ := h.feeds y
  rw [mul_assoc]
  exact ⟨_,w.comp e u f, Light.draws_comp v i⟩

end Feeds
end Lab.Venue

/-- Tail availability on every seed. -/
def Roll.High {C : Type} [SmallCategory C] (R : Roll G (Line ℚ d) C) :=
  ∀ i, ∀ᶠ t in probeHigh d, R.live i t

end OAI.NumberTheory.Langlands.LatticeModifications
