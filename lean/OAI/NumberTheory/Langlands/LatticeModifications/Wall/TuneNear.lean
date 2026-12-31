module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.WallTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
public import OAI.NumberTheory.Langlands.LatticeModifications.DataBox
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Constant-reduction condition and perturbation

"Constant" means throughout some positive depth uniformly (not just
residually) and in specific frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape Profile Gauge

namespace Osc

variable {G : Ground} {F : FieldOver G} (Q : Osc F)

abbrev depth := Tags.depth G.p Q.B

abbrev bracket := Tags.integralDepth G.p Q.B

lemma comap_depth (s : ℝ) :
    (Q.depth s).comap (algebraMap Q.W Q.Frame) = Q.bracket s :=
  Tags.comap_depth _

lemma depth_anti : Antitone Q.depth := Tags.completeDepth_depth.anti

lemma bracket_anti : Antitone Q.bracket := by
  intro a b h
  rw [← Q.comap_depth, ← Q.comap_depth]
  exact fun _ hx => Q.depth_anti h hx

variable {Q} {Q' : Osc F} (f : Hom Q Q')

lemma Hom.frame_depth (s) :
    Q.depth s ≤ (Q'.depth s).comap f.frame := by
  intro x hx
  have h := Tags.map_depth f.depthBound hx
  rw [one_mul] at h; exact h

lemma Hom.w_bracket (s) :
    Q.bracket s ≤ (Q'.bracket s).comap f.w := by
  intro x hx
  have h := Tags.map_integralDepth f.depthBound hx
  rw [one_mul] at h; exact h

end Osc

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F} {Q Q' : Osc F}
  {d e : S.Depths}

namespace Shape.Matrices

variable {u v w : S.Matrices Q.W}

def Near (Q : Osc F) (d : S.Depths) (u v : S.Matrices Q.W) : Prop :=
  ∀ i, VertexData.Box Q.bracket (d i) (u i) (v i)

@[refl, simp] lemma Near.refl (u : S.Matrices Q.W) : Near Q d u u :=
  fun _ => ⟨fun _ => .refl .., .refl ..⟩

@[symm] lemma Near.symm (h : Near Q d u v) : Near Q d v u :=
  fun i => ⟨fun j => ((h i).before j).symm, (h i).last.symm⟩

@[trans] lemma Near.trans (h : Near Q d u v) (k : Near Q d v w) : Near Q d u w :=
  fun i => ⟨fun j => ((h i).before j).trans ((k i).before j), (h i).last.trans (k i).last⟩

lemma Near.mono (h : Near Q d u v) (le : e ≤ d) : Near Q e u v :=
  fun i => ⟨fun j => ((h i).before j).mono (Q.bracket_anti (le i _)),
    (h i).last.mono (Q.bracket_anti (le i _))⟩

lemma Near.map (h : Near Q d u v) (f : Osc.Hom Q Q') :
    Near Q' d (Matrices.map f.w u) (Matrices.map f.w v) :=
  fun i => (h i).map f.w f.w_bracket

lemma Near.box (h : Near Q d u v) (i) :
    VertexData.Box (fun s => (Q.depth s).comap (algebraMap Q.W Q.Frame))
      (d i) (u i) (v i) := by
  simpa only [Q.comap_depth] using h i

end Shape.Matrices

namespace Scene

lemma depthOK (C : Scene S F) (Q : Osc F) (i) :
    (C.overTags Q i).DepthOK Q.depth R.p where
  toCompleteDepth := Tags.completeDepth_depth
  one_lt := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)
  fw _ _ hx := Tags.frob_mem_depth.mpr hx

namespace Tune

structure Near (d : S.Depths) (x y : C.Tune Q) : Prop where
  data : Matrices.Near Q d x.data y.data
  close (i) : Congr (Q.depth (d i (.inl (Fin.last _)))) (x.close i) (y.close i)

variable {x y z : C.Tune Q}

@[refl, simp] lemma Near.refl (x : C.Tune Q) : Near d x x :=
  ⟨.refl _, fun _ => .refl ..⟩

@[symm] lemma Near.symm (h : Near d x y) : Near d y x :=
  ⟨h.data.symm, fun i => (h.close i).symm⟩

@[trans] lemma Near.trans (h : Near d x y) (k : Near d y z) : Near d x z :=
  ⟨h.data.trans k.data, fun i => (h.close i).trans (k.close i)⟩

lemma Near.mono (h : Near d x y) (le : e ≤ d) : Near e x y :=
  ⟨h.data.mono le, fun i => (h.close i).mono (Q.depth_anti (le i _))⟩

lemma Near.map (h : Near d x y) (f : Osc.Hom Q Q') :
    Near d (x.map f) (y.map f) :=
  ⟨h.data.map f, fun i => (h.close i).map f.frame (f.frame_depth _)⟩

lemma Near.box (h : Near d x y) (i) :
    Tags.Framed.Box Q.depth (d i) (x i) (y i) :=
  ⟨h.data.box i, h.close i⟩

lemma Near.ext (h : Near d x y) (hd : d.Native) (eq : x.data = y.data) : x = y :=
  funext fun i => ((h.box i).near (hd i)).eq (C.depthOK Q i) (congrFun eq i)

lemma near_iff : Near d x y ↔ ∀ i, Tags.Framed.Box Q.depth (d i) (x i) (y i) := by
  refine ⟨Near.box, fun h => ⟨fun i => ?_, fun i => (h i).close⟩⟩
  have := (h i).data
  simp only [Q.comap_depth] at this
  exact this

lemma Near.strings {x y : C.Tune F.osc} (h : Near d x y) (hd : d.Native) :
    C.Near d x.toFramed.strings y.toFramed.strings :=
  fun i => (h.box i).string (C.depthOK _ i) (hd i)

def move (x : C.Tune Q) (u : S.Matrices Q.W) : C.Tune Q :=
  fun i => (x i).moveTo Q.depth (u i)

lemma move_spec (hd : d.Native) {u} (h : Matrices.Near Q d x.data u) :
    Near d x (x.move u) ∧ (x.move u).data = u :=
  let a i := Tags.Framed.moveTo_box (x := x i) (C.depthOK Q i) (hd i) (h.box i)
  ⟨near_iff.mpr (fun i => (a i).2), funext fun i => (a i).1⟩

lemma Near.move_eq (h : Near d x y) (hd : d.Native) :
    x.move y.data = y := by
  obtain ⟨k, a⟩ := move_spec hd h.data
  exact (k.symm.trans h).ext hd a

lemma map_move (hd : d.Native) {u} (h : Matrices.Near Q d x.data u)
    (f : Osc.Hom Q Q') :
    (x.move u).map f = (x.map f).move (Matrices.map f.w u) := by
  obtain ⟨a, b⟩ := move_spec hd h
  have := (a.map f).move_eq hd
  rwa [data_map, b, eq_comm] at this

/-- Uniform positive-depth agreement with constant frames. -/
def Flat (x : C.Tune Q) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ x₀ : C.Framed, Near (.const s) x (const Q x₀)

lemma Flat.const (x₀ : C.Framed) : Flat (Tune.const Q x₀) :=
  ⟨1, zero_lt_one, _, .refl _⟩

lemma Flat.map (h : Flat x) (f : Osc.Hom Q Q') : Flat (x.map f) := by
  obtain ⟨s, a, z, b⟩ := h
  exact ⟨s, a, z, by simpa only [map_const] using b.map f⟩

lemma Near.flat {s : ℝ} (h : Near (.const s) x y) (hs : 0 < s) (hx : Flat x) : Flat y := by
  obtain ⟨t, a, z, b⟩ := hx
  exact ⟨min s t, lt_min hs a, z,
    (h.symm.mono (Depths.const_mono (min_le_left ..))).trans
      (b.mono (Depths.const_mono (min_le_right ..)))⟩

end Tune
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
