module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable

/-!
# Flatness helpers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Shape Profile

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

lemma Tune.mer_injective : Function.Injective (mer : C.Tune Q → _) := by
  intro x y h
  apply Tune.ext
  · funext i
    apply VertexData.ext
    · intro j
      exact Gauge.map_injective WB.of_injective (congrArg (fun u => (u.data i).before j) h)
    · exact Gauge.map_injective WB.of_injective (congrArg (fun u => (u.data i).last) h)
  · funext i
    exact Gauge.map_injective MF.of_injective (congrArg (fun u => u.close i) h)

lemma MerTune.Size.zero {u : C.MerTune Q} (h : u.Size 0) :
    ∃ x : C.Tune Q, x.mer = u := by
  choose c hc using fun i => (Gauge.mf_pole_zero_iff _).mp (h.close i)
  choose v hv using fun i j => (Gauge.wb_pole_zero_iff _).mp (h.data.before i j)
  choose w hw using fun i => (Gauge.wb_pole_zero_iff _).mp (h.data.last i)
  let d : S.Matrices Q.W := fun i => (v i, w i)
  have hd (i) : VertexData.map (C.toMer Q i).base (d i) = (u i).data :=
    VertexData.ext (hv i) (hw i)
  refine ⟨fun i => ⟨d i,c i,?_⟩, ?_⟩
  · let f := C.toMer Q i
    have he : Gauge.map f.ambient (c i) = (u i).close := hc i
    have hinj : Function.Injective f.ambient := MF.of_injective
    apply Gauge.map_injective hinj
    rw [map_mul, f.F, f.map_trip, he, hd i]
    exact (u i).lang
  · exact MerTune.ext (funext hd) (funext hc)

variable {C' : Scene S F} {δ : ℝ}

lemma Tune.Flat.of_agrees {x : C.Tune Q} {y : C'.Tune Q} (h : x.Flat)
    (hδ : 0 < δ) (k : x.mer.Agrees y.mer δ) (z : Osc.Hom Q F.osc) : y.Flat := by
  let f := Q.incl.comp z
  obtain ⟨s, hs, q, hq⟩ := h
  have hx : Near (.const (min δ s)) x (x.map f) := by
    have hq' := hq.map f
    rw [map_const] at hq'
    exact (hq.trans hq'.symm).mono (Depths.const_mono (min_le_right ..))
  have g := k.mono (min_le_left δ s)
  have g' := g.map f
  rw [← mer_map, ← mer_map] at g'
  have hy : Near (.const (min δ s)) y (y.map f) :=
    ⟨(data_near_of_agrees g.symm).trans (hx.data.trans (data_near_of_agrees g')),
      fun i => (close_congr_of_agrees g.symm i).trans
        ((hx.close i).trans (close_congr_of_agrees g' i))⟩
  rw [show f = Q.incl.comp z from rfl, map_comp] at hy
  exact ⟨_, lt_min hδ hs, (y.map z).toFramed, hy⟩

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma FlatArc.of_agrees {x : C.FlatArc A} {y : C'.Path A}
    (hδ : 0 < δ) (k : x.path.tune.Agrees y.tune δ) (z : A →ₐ[F.K] F.K) :
    ∃ w : C'.FlatArc A, w.path = y := by
  obtain ⟨u,hu⟩ := (k.size x.tune.size_mer hδ.le).zero
  rw [← hu] at k
  exact ⟨⟨u,x.flat.of_agrees hδ k (F.eval z)⟩, Path.ext hu⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
