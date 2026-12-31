module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MixTrip
public import OAI.NumberTheory.Langlands.LatticeModifications.MixLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Motion

/-!
# Upgrading tube comparisons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune

open _root_.OAI.NumberTheory.Langlands.Witt Gauge Profile
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
  {x : C.Tune F.osc} {y : C'.Tune F.osc}
  {d : ℝ} {m : ℕ}

local notation "ι" => algebraMap F.W F.Frame

private lemma strip {n E A} [CommRing A] {I : Ideal A}
    {a b g h : Gauge n E A}
    (hab : Congr I (a⁻¹ * b) g) (eqn : h * g = b) : Congr I h a := by
  subst b
  rw [Congr,map_mul,map_mul,map_inv,inv_mul_eq_iff_eq_mul] at hab
  exact mul_right_cancel hab

lemma of_close_tail (hd : 0 < d) (ht : C.TagsNear C' d)
    (hc : ∀ i, Congr (F.depth d) (x.close i) (y.close i))
    (h : ∀ i j, Congr (F.depth d) ((x i).tail j) ((y i).tail j)) :
    x.mer.Agrees y.mer d ∧ CrossNear (.const d) x.toFramed.strings y.toFramed.strings := by
  have post (i j) : Congr (F.depth d) ((x i).post j) ((y i).post j) := by
    rw [Tags.Framed.post_eq_tail,Tags.Framed.post_eq_tail]
    exact (h i j).mul (ht.diag_congr i j)
  have lat (i j) : Congr (F.depth d) ((x i).latFrame j) ((y i).latFrame j) := by
    cases j using Fin.cases with
    | succ j => exact post i (.inl j)
    | zero =>
      rw [Tags.Framed.latFrame_zero,Tags.Framed.latFrame_zero]
      apply (hc i).shiftMap R.σ Frame.frob.toRingHom
      intro z hz
      have hp : 1 ≤ (R.p : ℝ) := by exact_mod_cast (Fact.out : R.p.Prime).one_lt.le
      exact F.depth_anti (le_mul_of_one_le_left hd.le hp) ((C.depthOK F.osc i).fw hd hz)
  have prev (i j) : Congr (F.depth d) ((x i).prev j) ((y i).prev j) := by
    cases j
    · exact lat i _
    · exact Congr.refl (F.depth d) 1
  have cancel {n E} {a b : Gauge n E F.Frame} {u v : Gauge n E F.W}
      (hab : Congr (F.depth d) a b)
      (hm : Congr (F.depth d) (a * Gauge.map ι u) (b * Gauge.map ι v)) :
      Gauge.Agrees (Gauge.map WB.of u) (Gauge.map WB.of v) d := by
    apply (congr_integral_iff ..).mp
    change Congr (F.osc.bracket d) u v
    rw [← F.osc.comap_depth, ← congr_map]
    simpa using hab.inv.mul hm
  constructor
  · refine ⟨(tagsNear_iff_mer d).mp ht,
      fun i j => cancel (prev i j) (h i j),
      fun i => cancel (lat i (Fin.last _)) ?_,
      fun i => (congr_depth_iff_mer ..).mp (hc i), fun ⟨i,j⟩ => ?_⟩
    · rw [← (x i).close_eq,← (y i).close_eq]
      exact hc i
    · rw [tail_mer,tail_mer]
      exact (congr_depth_iff_mer ..).mp (h i j)
  · exact ⟨fun i j => Coset.close_mk.mpr ⟨1,by rw [map_one,mul_one]; exact lat i j⟩,
      fun i j => Coset.close_mk.mpr ⟨1,by rw [map_one,mul_one]; exact post i (.inr j)⟩⟩

open Step.Edge

lemma highShift (x : C.Tune F.osc)
    (a : ∀ i, (S.profile i).Actors (C.tags i).tag)
    (hc : ∀ i, Congr (F.level m) (a i).close 1)
    (he : ∀ i j, Congr (F.level m) (src ((a i).edge j)) 1 ∧
      Congr (F.level m) (dst ((a i).edge j)) 1) :
    x.HighShift (fun i => (x i).act (a i)) m := by
  have left (i j) : Congr (F.level m) (Actors.left (C.tags i).FA j (a i)) 1 := by
    cases j using Fin.cases with
    | succ j => exact (he i (.inl j)).2
    | zero =>
      rw [Actors.left_zero,← map_one (C.tags i).FA]
      refine (hc i).shiftMap _ _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      change (C.tags i).frobA _ ∈ F.level m
      rw [map_pow,map_natCast]
      exact Ideal.subset_span rfl
  have prev (i j) : Congr (F.level m) (Actors.prev (C.tags i).FA j (a i)) 1 := by
    cases j
    · exact left i _
    · exact Congr.refl _ 1
  refine ⟨funext fun i => (x i).string_act (a i), ⟨?_,?_⟩,fun i =>
    ⟨a i, rfl, (x i).close_act _, hc i, he i⟩⟩
  · intro i j
    have := ((prev i j).mul (.refl _ ((x i).data.before j))).mul (he i j).1.inv
    rw [inv_one,one_mul,mul_one] at this
    exact this
  · intro i
    have := ((left i (Fin.last _)).mul (.refl _ (x i).data.last)).mul (hc i).inv
    rw [inv_one,one_mul,mul_one] at this
    exact this

lemma LastDrop.compare (h : LastDrop x y d ((m+1 : ℕ) : ℤ)) (hd : 0 < d) :
    ∃ y', y.HighShift y' m ∧ y'.mer.Agrees x.mer d ∧
      CrossNear (.const d) y.toFramed.strings x.toFramed.strings := by
  choose b hb eb using fun i => high_lift (h.close i)
  choose g hg eg using fun i j => edge_lift ((S.profile i).step j) (C'.tag ⟨i,j⟩)
    (F:=F) (m:=m) (d:=d) (x:=((x i).tail j)⁻¹ * (y i).tail j) (h.tail i j)
  let a (i) : (S.profile i).Actors (C'.tags i).tag := (g i,b i)
  have shift := highShift y a hb hg
  refine ⟨_,shift,?_⟩
  rw [← shift.strings]
  exact of_close_tail hd h.tag.symm
    (fun i => strip (eb i) ((y i).close_act (a i)))
    (fun i j => strip (eg i j) ((y i).tail_act (a i) j))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune
