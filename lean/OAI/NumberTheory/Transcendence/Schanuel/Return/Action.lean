module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Rotation
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Morphisms
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Disk

/-!
# Applying scripts on arenas

A brush script over additive permutations acts on label states, and descends
to macroscopic objects. The action preserves length and temperature bands,
commutes with shifts, and contracts D and distance. In particular it
transports arrows that intertwine the rotations.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Return.RotationTree
open CAT Growth Filter
open scoped Alphabet unitInterval

variable {ι Γ : Type*}

section arena
variable {A : StateSpace} {X Y : Type}
  [AddCommGroup X] [AddCommGroup Y]

def applyStateSpace (p : RotationTree ι Γ) (i : ι) (r : Γ → X ≃+ X) (x : A X) : A X :=
  p.run i (fun g => Circuit.run (r g).toEquiv) x

variable (p : RotationTree ι Γ) (i : ι) (r : Γ → X ≃+ X)

theorem dist_applyStateSpace (x y : A X) :
    dist (p.applyStateSpace i r x) (p.applyStateSpace i r y) ≤ dist x y := by
  apply dist_run_le
  intro g; exact Circuit.isometry_run _

theorem fixed_applyStateSpace (x : A X)
    (h : ∀ g, Circuit.run (r g).toEquiv x = x) :
    p.applyStateSpace i r x = x := by
  refine run_prop (P := fun y => y = x) ?_ ?_ ?_ _ _ rfl
  · rintro g y rfl; exact h g
  · rintro t y z rfl rfl; simp
  · intro u hu
    rw [show u = ContinuousMap.const _ x from ContinuousMap.ext hu, wCenter_const]

theorem applyStateSpace_anchor [Alphabet X] (t : ℝ) :
    p.applyStateSpace i r (A.anchor X t) = A.anchor X t := by
  apply fixed_applyStateSpace
  intro g; exact A.run_anchor _ _

theorem length_applyStateSpace (x : A X) :
    A.length (p.applyStateSpace i r x) = A.length x := by
  refine run_prop (P := fun y => A.length y = A.length x) ?_ ?_ ?_ _ _ rfl
  · intro g a ha; rw [StateSpace.length_run, ha]
  · intro t a b ha hb
    rw [StateSpace.length_chord, ha, hb, ← add_mul, sub_add_cancel, one_mul]
  · intro u hu
    rw [StateSpace.length_wCenter]
    simp [hu]

theorem applyStateSpace_shift (x : A X) (t : ℝ) :
    p.applyStateSpace i r (A.shift x t) = A.shift (p.applyStateSpace i r x) t := by
  symm
  refine run_rel (R := fun a b => A.shift a t = b) ?_ ?_ ?_ _ _ rfl
  · rintro g a _ rfl; exact (A.run_shift ..).symm
  · rintro s a _ c _ rfl rfl; exact (A.isometry_shift t).map_chord ..
  · intro u v hu; exact (A.wMap_shift t).map _ _ hu

variable [StateSpace.Facts]

theorem caps_applyStateSpace {l u : ℝ} {x : A X} (h : StateSpace.Caps l u x) :
    StateSpace.Caps l u (p.applyStateSpace i r x) := by
  refine run_prop (P := StateSpace.Caps l u) ?_ ?_ ?_ _ _ h
  · intro g a ha; exact ha.run _
  · intro t a b ha hb; exact ha.chord hb _
  · intro v hv; exact StateSpace.caps_wCenter _ hv

open MeasureTheory in
theorem defect_applyStateSpace (s : Γ → Y ≃+ Y)
    (f : X → Y) (h : ∀ g a, f (r g a) = s g (f a))
    (x : A X) (y : A Y) :
    StateSpace.defect f (p.applyStateSpace i r x) (p.applyStateSpace i s y) ≤ StateSpace.defect f x y := by
  refine run_rel (R := fun a b => StateSpace.defect f a b ≤ StateSpace.defect f x y) ?_ ?_ ?_ _ _ le_rfl
  · intro g a b hab
    rw [StateSpace.defect_run, StateSpace.defect_run_target]
    have : (fun x => (s g).symm (f ((r g).toEquiv x))) = f := by
      funext x
      change (s g).symm (f (r g x)) = _
      rw [h, AddEquiv.symm_apply_apply]
    rwa [this]
  · intro t a b a' b' hab hab'
    refine (StateSpace.defect_chord ..).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hab' t.2.1)).trans ?_
    rw [← add_mul, sub_add_cancel, one_mul]
  · intro u v huv
    refine (StateSpace.defect_wCenter ..).trans ?_
    calc
      _ ≤ ∫ _z : Circle, StateSpace.defect f x y ∂circleMeasure := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) (.of_forall huv)
        exact Eventually.of_forall fun _ => StateSpace.defect_nonneg ..
      _ = _ := by simp

open scoped Circuit

variable (s : Γ → Y ≃+ Y)

omit [StateSpace.Facts] in
theorem applyStateSpace_run (e : X ≃ Y) (h : ∀ g a, e (r g a) = s g (e a)) (x : A X) :
    p.applyStateSpace i s (Circuit.run e x) = Circuit.run e (p.applyStateSpace i r x) := by
  symm
  refine run_rel (R := fun (a : A X) (b : A Y) => Circuit.run e a = b) ?_ ?_ ?_ _ _ rfl
  · rintro g a _ rfl
    rw [← Circuit.run_seq, ← Circuit.run_seq]
    congr 1
    exact Equiv.ext (h g)
  · rintro t a _ c _ rfl rfl; exact Circuit.run_chord ..
  · intro u v hu; exact (Circuit.PreservesInterpolation.wMap_run _).map _ _ hu

omit [StateSpace.Facts] in
theorem applyStateSpace_pack (x : A X) (y : A Y) :
    p.applyStateSpace i (fun g => (r g).prodCongr (s g)) (x ⊠ y)
      = p.applyStateSpace i r x ⊠ p.applyStateSpace i s y := by
  refine run_rel₃ (R := fun a (b : A X) (c : A Y) => a = b ⊠ c) ?_ ?_ ?_ _ _ rfl
  · rintro g _ b c rfl
    exact Circuit.run_par _ _ _ _
  · rintro t _ b c _ b' c' rfl rfl; exact Circuit.chord_pack ..
  · intro u v w hu
    exact (Circuit.PreservesInterpolation.wMap_pack.map v w u (fun z => (hu z).symm)).symm

end arena

variable {B : ScaledFamily ι} {X Y : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable (p : RotationTree ι Γ)
  (r : ∀ i, Γ → X i ≃+ X i)
  (s : ∀ i, Γ → Y i ≃+ Y i)

def applyRaw (x : StateFamily B X) : StateFamily B X :=
  fun i => p.applyStateSpace i (r i) (x i)

theorem sq_applyRaw (x y : StateFamily B X) :
    StateFamily.sq (p.applyRaw r x) (p.applyRaw r y) ≤ StateFamily.sq x y :=
  B.eval_mono (.of_forall fun _ =>
    pow_le_pow_left₀ dist_nonneg (dist_applyStateSpace ..) 2)

theorem length_applyRaw (x : StateFamily B X) :
    StateFamily.length (p.applyRaw r x) = StateFamily.length x :=
  B.eval_congr (.of_forall fun _ => length_applyStateSpace ..)

theorem applyRaw_anchor [∀ i, Alphabet (X i)] (t : ℝ) :
    p.applyRaw r (StateFamily.anchor B X t) = StateFamily.anchor B X t :=
  funext fun _ => applyStateSpace_anchor ..

theorem applyRaw_shift (x : StateFamily B X) (t : ℝ) :
    p.applyRaw r (StateFamily.shift x t) = StateFamily.shift (p.applyRaw r x) t :=
  funext fun _ => applyStateSpace_shift ..

theorem applyRaw_pack (x : StateFamily B X) (y : StateFamily B Y) :
    p.applyRaw (fun i g => (r i g).prodCongr (s i g)) (StateFamily.pack x y)
      = StateFamily.pack (p.applyRaw r x) (p.applyRaw s y) :=
  funext fun _ => applyStateSpace_pack ..

variable [StateSpace.Facts]

theorem caps_applyRaw {x : StateFamily B X} {l u : ℝ} (hx : StateFamily.Caps l u x) :
    StateFamily.Caps l u (p.applyRaw r x) :=
  hx.mono fun _ h => caps_applyStateSpace _ _ _ h

theorem defect_applyRaw (x : StateFamily B X) (y : StateFamily B Y) (f : ∀ i, X i → Y i)
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a)) :
    StateFamily.defect f (p.applyRaw r x) (p.applyRaw s y) ≤ StateFamily.defect f x y :=
  B.eval_mono (h.mono fun _ h => defect_applyStateSpace _ _ _ _ _ h _ _)

theorem D_applyRaw (x y : StateFamily B X) :
    StateFamily.D (p.applyRaw r x) (p.applyRaw r y) ≤ StateFamily.D x y :=
  defect_applyRaw p r r y x _ (.of_forall fun _ _ _ => rfl)

theorem live_applyRaw {x : StateFamily B X} (hx : x.Admissible) :
    (p.applyRaw r x).Admissible where
  bounded := by
    obtain ⟨_, _, h⟩ := hx.bounded
    exact ⟨_, _, caps_applyRaw _ _ h⟩
  self_id := le_antisymm ((D_applyRaw _ _ x x).trans_eq hx.self_id) (StateFamily.defect_nonneg ..)
  self_neg := by
    refine le_antisymm ?_ (StateFamily.defect_nonneg ..)
    rw [← hx.self_neg]
    exact defect_applyRaw _ _ _ _ _ _ (.of_forall fun _ _ _ => (map_neg ..).symm)

theorem equivalent_applyRaw {x y : StateFamily B X} (h : x.Equivalent y) :
    (p.applyRaw r x).Equivalent (p.applyRaw r y) :=
  ⟨le_antisymm ((D_applyRaw ..).trans_eq h.le) (StateFamily.D_nonneg ..),
    le_antisymm ((D_applyRaw ..).trans_eq h.ge) (StateFamily.D_nonneg ..)⟩

variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

def applyObj (x : LimitState B X) : LimitState B X := (p.applyRaw r x.rep).obj

theorem represents_apply {x : StateFamily B X} {a : LimitState B X} (hx : x.Represents a) :
    (p.applyRaw r x).Represents (p.applyObj r a) :=
  (live_applyRaw p r a.live_rep).represents.congr (live_applyRaw p r hx.live)
    (equivalent_applyRaw _ _ (hx.equivalent a.represents))

theorem length_applyObj (x : LimitState B X) :
    (p.applyObj r x).length = x.length :=
  (represents_apply p r x.represents).length_eq.symm.trans (length_applyRaw ..)

theorem D_applyObj (x y : LimitState B X) :
    LimitState.D (p.applyObj r x) (p.applyObj r y) ≤ LimitState.D x y :=
  ((represents_apply p r x.represents).D_eq (represents_apply p r y.represents)).symm.le.trans
    (D_applyRaw p r x.rep y.rep)

theorem applyObj_mono : Monotone (p.applyObj (B := B) r) :=
  fun _ _ h => LimitState.le_def.mpr
    (le_antisymm ((D_applyObj ..).trans_eq (LimitState.le_def.mp h)) (LimitState.D_nonneg ..))

theorem applyObj_anchor (t : ℝ) :
    p.applyObj r (LimitState.anchor B X t) = LimitState.anchor B X t :=
  (represents_apply p r (StateFamily.represents_anchor ..)).unique (StateFamily.represents_anchor ..) (applyRaw_anchor ..)

theorem applyObj_band {l u : ℝ} {x : LimitState B X} (h : LimitState.Band l u x) :
    LimitState.Band l u (p.applyObj r x) :=
  ⟨h.ordered, by simpa only [applyObj_anchor] using p.applyObj_mono r h.lower,
    by simpa only [applyObj_anchor] using p.applyObj_mono r h.upper⟩

theorem applyObj_shift (x : LimitState B X) (t : ℝ) :
    p.applyObj r (x.shift t) = (p.applyObj r x).shift t :=
  (represents_apply p r (x.represents.shift t)).unique ((represents_apply p r x.represents).shift t) (applyRaw_shift ..)

theorem applyObj_pack (x : LimitState B X) (y : LimitState B Y) :
    p.applyObj (fun i g => (r i g).prodCongr (s i g)) (x.pack y)
      = (p.applyObj r x).pack (p.applyObj s y) :=
  (represents_apply _ _ (x.represents.pack y.represents)).unique
    ((represents_apply p r x.represents).pack (represents_apply p s y.represents)) (applyRaw_pack ..)

theorem defect_applyObj {f : ∀ i, X i → Y i} (hf : B.QuasiAdditive f)
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a))
    (x : LimitState B X) (y : LimitState B Y) :
    LimitState.defect f (p.applyObj r x) (p.applyObj s y) ≤ LimitState.defect f x y := by
  rw [← (represents_apply p r x.represents).defect_eq (represents_apply p s y.represents) hf]
  exact defect_applyRaw p r s x.rep y.rep f h

theorem map_applyObj {x : LimitState B X} {y : LimitState B Y} {f : ∀ i, X i → Y i}
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a))
    (hf : LimitState.Map f x y) :
    LimitState.Map f (p.applyObj r x) (p.applyObj s y) :=
  ⟨hf.quasi, le_antisymm ((defect_applyObj p r s hf.quasi h x y).trans_eq hf.vanishes)
    (LimitState.defect_nonneg ..)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Return.RotationTree
