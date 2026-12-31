module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MoveTo

/-!
# Through a lid

For a sufficiently fine clip, snap at common tags without loss of depth.
Pick one peg, snap all tags to that of the peg, retaining the exact
vertex matrices. Repair the closing solutions by contraction through
positive depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Gauge

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

namespace Scene

/-- Model strings up to depth `d` inside a common-tag scene (not
necessarily itself active), *without changing the pilot*. -/
structure Lid (C : Scene S F) (q : unitBall F.K) (d : ℝ) where
  scene : Scene S F
  sigma : Tag R.p F.K
  tag (i) : scene.tag i = sigma
  hat : scene.At (fun _ => q)
  snap : C.Framed → scene.Framed
  pilot (x) : (snap x).pilot = x.pilot
  near {e : ℝ} {x y : C.Framed} : e ≤ d →
    C.Near (.const e) x.strings y.strings →
    scene.Near (.const e) (snap x).strings (snap y).strings

variable {C : Scene S F} {q : unitBall F.K} {d : ℝ}

namespace Lid

variable (L : C.Lid q d)

/-- A choice of snapped string, using an arbitrary choice of frames.
We do not require equivariance. -/
def fold (x : C.Strings) : L.scene.Strings :=
  (L.snap fun i => (Tags.Framed.string_surjective (x i)).choose).strings

lemma rec_fold (x : C.Strings) :
    ∃ x' : C.Framed, x'.strings = x ∧ (L.snap x').strings = L.fold x :=
  ⟨_, funext fun _ => (Tags.Framed.string_surjective _).choose_spec, rfl⟩

lemma near_fold {e} (h : e ≤ d) {x y} (b : C.Near (.const e) x y) :
    L.scene.Near (.const e) (L.fold x) (L.fold y) := by
  obtain ⟨_, rfl, hx⟩ := L.rec_fold x
  obtain ⟨_, rfl, hy⟩ := L.rec_fold y
  rw [← hx, ← hy]
  exact L.near h b

end Lid

open Profile.VertexData

private lemma frame_snap (C' : Scene S F) (hd : 0 < d)
    (agree : ∀ j, (C.tag j).α - (C'.tag j).α ∈ Tags.integralDepth R.p F.K d)
    (i) (x : (C.tags i).Framed) :
    ∃ y : (C'.tags i).Framed,
      y.data = x.data ∧ Congr (F.depth d) x.close y.close ∧
      (∀ j, Coset.Close (F.depth d) (x.string.lat j) (y.string.lat j)) ∧
      (∀ j, Coset.Close (F.depth d) (x.string.aux j) (y.string.aux j)) := by
  -- Tags agree through the clip; step matrices agree too.
  let Z := Units.map (Ideal.Quotient.mk (F.depth d)).toMonoidHom
  have z : (fun j => Z ((C.tags i).z j)) = fun j => Z ((C'.tags i).z j) := by
    funext j
    apply Units.ext
    apply Ideal.Quotient.eq.mpr
    have := agree ⟨i, j⟩
    rw [← Tags.comap_depth, Ideal.mem_comap, map_sub] at this
    exact this
  have ct : Congr (F.depth d) ((C.tags i).trip x.data) ((C'.tags i).trip x.data) := by
    rw [Congr, Tags.trip, Tags.trip, map_trip, map_trip, z]
  have ok : (C'.tags i).DepthOK F.depth R.p := Tags.witt_depthOK ..
  have base : Congr (F.depth d) x.close
      ((C'.tags i).F x.close * (C'.tags i).trip x.data) := by
    nth_rw 1 [x.lang]
    exact (.mul (.refl ..) ct)
  -- Repair closing equation; all frames agreeing through the clip.
  obtain ⟨u, hu, lang⟩ := (ok.solve hd _ _ base).exists
  let y : (C'.tags i).Framed := ⟨x.data, u, lang.symm⟩
  refine ⟨y, rfl, hu.symm, ?_, ?_⟩
  · intro j
    apply Coset.close_mk_of_congr
    unfold Tags.Framed.latFrame
    apply Congr.mul
    · exact (ok.F_congr hd hu.symm).mono
        (ok.anti (le_mul_of_one_le_left hd.le ok.one_lt.le))
    · rw [Congr, map_travel, map_travel, z]
  · intro j
    apply Coset.close_mk_of_congr
    unfold Tags.Framed.auxFrame
    rw [Congr, map_move _ _ _ (.inr j), map_move _ _ _ (.inr j), z]

private lemma lid_snap (C' : Scene S F) (hd : 0 < d)
    (agree : ∀ j, (C.tag j).α - (C'.tag j).α ∈ Tags.integralDepth R.p F.K d)
    (sigma : Tag R.p F.K) (tag : ∀ i, C'.tag i = sigma)
    (hat : C'.At (fun _ => q)) : Nonempty (C.Lid q d) := by
  choose y yd yc yl ya using frame_snap C' hd agree
  let snap (x : C.Framed) : C'.Framed := fun i => y i (x i)
  refine ⟨⟨C', sigma, tag, hat, snap, ?_, ?_⟩⟩
  · intro x
    -- Same data; positive depth ensures same reduction as well.
    have a : (snap x).pilot.data = x.pilot.data := by
      apply S.full_bijective.1
      rw [Framed.pilot_full, Framed.pilot_full]
      exact funext fun i => yd i (x i)
    refine Pilot.ext a (Badge.ext ?_ (funext fun i => ?_))
    · rw [← Pilot.red, ← Pilot.red, a]
    rw [Framed.pilot_g, Framed.pilot_g]
    rw [← Gauge.congr_bot]
    apply (yc i (x i)).symm.map
    intro t ht
    rw [Ideal.mem_comap, Ideal.mem_bot, FieldOver.residueFrame, RingHom.comp_apply,
      Witt.Frame.red_eq_zero _ ht, map_zero]
    exact div_pos hd (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))
  · intro e a b he h i
    have le := F.depth_anti he
    exact ⟨fun j => ((yl i _ j).symm.mono le).trans (((h i).lat j).trans ((yl i _ j).mono le)),
      fun j => ((ya i _ j).symm.mono le).trans (((h i).aux j).trans ((ya i _ j).mono le))⟩

end Scene

namespace Ordnance.Active

open ArithmeticGeometry.Langlands

open _root_.WittVector (teichmuller)

/-- Through a sufficiently fine clip, actual strings admit pilot-preserving
models with a common tag (that of any chosen peg in the unperturbed
activation). No exact-precision requirement. -/
lemma lid {A : Ordnance S} {C : Scene S F} {t} {n : ℕ+}
    (w : A.Active C t)
    (f : A.T.Fine n) (h : ∀ j m, A.N j = some m → n ≤ m)
    (i : S.Panel) :
    Nonempty (C.Lid (A.T.eval t i) ((n : ℕ) * A.depth)) := by
  have posN := n.pos
  let d := (n : ℕ) * A.depth
  have hd : 0 < d := mul_pos (Nat.cast_pos.mpr posN) A.positive
  obtain ⟨e, he⟩ := w.compatible
  have r : pRad R.p (d / Real.log R.p) = ‖t‖ ^ (n : ℕ) := by
    have tp := pow_pos (norm_pos_iff.mpr w.nonzero) (n : ℕ)
    have := pRad_log R.p tp
    rwa [Real.log_pow, ← neg_div, ← mul_neg, w.depth] at this
  have ev j : t ^ (n : ℕ) ∣ A.T.eval t j :=
    dvd_trans (pow_dvd_pow t (Nat.le_succ _)) (f.dvd _ _)
  have pow j : t ^ (n : ℕ) ∣ Precision.power t (A.N j) := by
    cases eq : A.N j
    · exact dvd_zero _
    · exact pow_dvd_pow _ (h _ _ eq)
  have bound x (hx : t ^ (n : ℕ) ∣ x) : ‖x‖ ≤ ‖t‖ ^ (n : ℕ) := by
    obtain ⟨y, rfl⟩ := hx
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (unitBall.norm_le_one y)
  have membrane x (hx : t ^ (n : ℕ) ∣ x) :
      teichmuller R.p x ∈ Tags.integralDepth R.p F.K d :=
    Witt.teichmuller_mem_bracket.mpr ((bound x hx).trans_eq r.symm)
  let sigma : Tag R.p F.K := .standard _ (A.T.eval t i)
    ((bound _ (ev i)).trans_lt (pow_lt_one₀ (norm_nonneg _) w.small posN.ne'))
  refine Scene.lid_snap ⟨fun _ => sigma⟩ hd ?_ sigma (fun _ => rfl) (fun _ => rfl)
  intro j
  rw [he, show sigma.α = _ from Tag.standard_α .., sub_sub_sub_cancel_left]
  exact sub_mem (membrane _ (ev i)) (membrane _ (dvd_add (ev j)
    (dvd_mul_of_dvd_left (pow j) _)))

end Ordnance.Active
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
