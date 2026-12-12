module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling
public import OAI.NumberTheory.Transcendence.Schanuel.StateLimit

/-!
# Scaled pointed ultralimit with varying registers

Apply `Circuit.Tangent` after reindexing all wire systems to a common
register system (the one on which we want the ultralimit wires), and
rescaling metrics. Registers here include a choice of base sequences;
they can vary arbitrarily. A gate is *any* sequence of gates of bounded
(scaled) displacement at these bases. Thus restriction to registers or
to constant sequences works by simply instantiating.

`D.Lake A` is the ultralimit; `D.Lim x a` is the relation representing
`a : D.Lake A` by `x`. Direct `CAT.UL` API also usable.

Some adaptation from `Circuit.Core` (coherence for powers) and
`D.Ancient.Model` in OAI.NumberTheory.Transcendence.Schanuel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open SurfaceEnergy

namespace SurfaceEnergy.Zoom
variable {s : ℝ} [Fact (0 < s)] {X : Type*} [MetricSpace X]

open scoped unitInterval in
lemma mk_chord [Space X] (x y : X) (t : I) :
    mk (s := s) (chord x y t) = chord (mk x) (mk y) t := by
  apply eq_chord
  · rw [dist_def, dist_def]
    change s * dist (chord x y t) x ≤ _ * (s * dist x y)
    rw [dist_chord_left, mul_left_comm]
  · rw [dist_def, dist_def]
    change s * dist (chord x y t) y ≤ _ * (s * dist x y)
    rw [dist_chord_right, mul_left_comm]

end SurfaceEnergy.Zoom

/-- Data for a scaled ultralimit of wire systems. Metric convention:
*X* distances are multiplied by *c* before passing to the limit. -/
structure WireLimit {ι : Type} (R : ι → Type 1) [∀ i, GateSystem (R i)] where
  U : Ultrafilter ι
  c : ι → Set.Ioi (0 : ℝ)
  X : ∀ i, R i → Type 1
  [metric : ∀ i A, MetricSpace (X i A)]
  [wires : ∀ i, Wires (X i)]
  [rig : ∀ i, IsometricGates (X i)]

namespace WireLimit

attribute [instance] metric wires rig

variable {ι : Type} {R : ι → Type 1} [∀ i, GateSystem (R i)]
variable (D : WireLimit R)

/-- A pointed register sequence. -/
structure Reg where
  obj : ∀ i, R i
  o : ∀ i, D.X i (obj i)

lemma c_pos (i : ι) : 0 < (D.c i : ℝ) := (D.c i).prop

local instance c_fact (i : ι) : Fact (0 < (D.c i : ℝ)) := ⟨D.c_pos i⟩

variable {D}

/-- Sequence of gates of bounded displacement at the base. -/
structure Arrow (A B : D.Reg) where
  g : ∀ i, A.obj i ⇝ B.obj i
  bound : ∃ M : ℝ, ∀ᶠ i in (D.U : Filter ι),
    D.c i * dist (run (g i) (A.o i)) (B.o i) ≤ M

variable {A B : D.Reg}

@[ext] theorem Arrow.ext {f g : Arrow A B} (h : ∀ i, f.g i = g.g i) : f = g := by
  cases f
  cases g
  cases (funext h)
  rfl

/-- Gates of zero displacement. -/
abbrev Arrow.exactly {A B : D.Reg} (g : ∀ i, A.obj i ⇝ B.obj i)
    (e : ∀ i, run (g i) (A.o i) = B.o i) : Arrow A B :=
  ⟨g, 0, Eventually.of_forall fun i => by rw [e, dist_self, mul_zero]⟩

@[reducible] instance : GateSystem D.Reg where
  pair A B := ⟨fun i => A.obj i ◇ B.obj i, fun i => A.o i ⊠ B.o i⟩
  Gate := Arrow
  idG := .exactly (fun _ => idG) (fun _ => run_id _)
  invG g := ⟨fun i => invG (g.g i), by
    obtain ⟨M,h⟩ := g.bound
    refine ⟨M,h.mono fun i hi => ?_⟩
    rw [← dist_run (g.g i), run_inv', dist_comm]
    exact hi⟩
  seq {A B C} f g := ⟨fun i => f.g i ⨟ g.g i, by
    obtain ⟨M,h⟩ := f.bound
    obtain ⟨N,k⟩ := g.bound
    refine ⟨M+N,(h.and k).mono fun i hi => ?_⟩
    rw [run_seq]
    apply le_trans (mul_le_mul_of_nonneg_left
      (dist_triangle _ (run (g.g i) (B.o i)) _) (D.c_pos i).le)
    rw [dist_run, mul_add]
    exact add_le_add hi.1 hi.2⟩
  par {A B C E} f g := ⟨fun i => f.g i ⨷ g.g i, by
    obtain ⟨M,h⟩ := f.bound
    obtain ⟨N,k⟩ := g.bound
    refine ⟨M+N,(h.and k).mono fun i hi => ?_⟩
    change D.c i * dist (run _ (A.o i ⊠ B.o i)) (C.o i ⊠ E.o i) ≤ _
    rw [run_par]
    apply le_trans (mul_le_mul_of_nonneg_left (dist_pack_le ..) (D.c_pos i).le)
    rw [mul_add]
    exact add_le_add hi.1 hi.2⟩
  swapG := .exactly (fun _ => swapG) (fun _ => run_swap ..)
  assocG := .exactly (fun _ => assocG) (fun _ => run_assoc ..)
  unitR := ⟨fun _ => unitR, fun _ => vac⟩
  leftG := .exactly (fun _ => leftG) (fun _ => run_left _)
  rightG := .exactly (fun _ => rightG) (fun _ => run_right _)

instance [∀ i, Coherent (R i)] : Coherent D.Reg where
  ext H := by
    apply Arrow.ext
    intro i
    apply Coherent.ext
    intro X _ t
    let XI (A : D.Reg) := X (A.obj i)
    let : Wires XI := {
      run := fun g => run (X:=X) (g.g i)
      pack := pack (X:=X)
      vac := vac (X:=X)
      run_id := run_id (X:=X)
      run_inv := fun g => run_inv (X:=X) (g.g i)
      run_inv' := fun g => run_inv' (X:=X) (g.g i)
      run_seq := fun g h => run_seq (X:=X) (g.g i) (h.g i)
      run_par := fun g h => run_par (X:=X) (g.g i) (h.g i)
      run_swap := run_swap (X:=X)
      run_assoc := run_assoc (X:=X)
      run_left := run_left (X:=X)
      run_right := run_right (X:=X)
    }
    exact H XI {
      ctx := t.ctx
      self := fun A => t.self (A.obj i)
      run_ctx := fun g => t.run_ctx (g.g i)
      pack_left := t.pack_left
      pack_right := t.pack_right
      by_pair := t.by_pair
      by_vac := t.by_vac
    }

/-- Wires at a single index, rescaled and using the common registers. -/
abbrev Stage (D : WireLimit R) (i : ι) (A : D.Reg) :=
  Zoom (D.c i) (D.X i (A.obj i))

section Stage
variable (D : WireLimit R) (i : ι)

instance : Wires (D.Stage i) where
  run g x := ⟨run (g.g i) x.val⟩
  pack x y := ⟨x.val ⊠ y.val⟩
  vac := ⟨vac⟩
  run_id x := Zoom.ext (run_id x.val)
  run_inv g x := Zoom.ext (run_inv (g.g i) x.val)
  run_inv' g x := Zoom.ext (run_inv' (g.g i) x.val)
  run_seq g h x := Zoom.ext (run_seq (g.g i) (h.g i) x.val)
  run_par g h x y := Zoom.ext (run_par (g.g i) (h.g i) x.val y.val)
  run_swap x y := Zoom.ext (run_swap x.val y.val)
  run_assoc x y z := Zoom.ext (run_assoc x.val y.val z.val)
  run_left x := Zoom.ext (run_left x.val)
  run_right x := Zoom.ext (run_right x.val)

instance : IsometricGates (D.Stage i) where
  dist_run g x y :=
    congrArg ((D.c i : ℝ) * ·) (dist_run (g.g i) x.val y.val)
  dist_pack_right x y z :=
    congrArg ((D.c i : ℝ) * ·) (dist_pack_right x.val y.val z.val)

instance [Nice (D.X i)] : Nice (D.Stage i) where
  sq_pack x y z w := by
    rw [Zoom.dist_def, Zoom.dist_def x, Zoom.dist_def z]
    change (D.c i * dist (x.val ⊠ z.val) (y.val ⊠ w.val))^2 = _
    rw [mul_pow, sq_pack]
    ring

instance [Saturated (D.X i)] : Saturated (D.Stage i) where
  split x y := by
    obtain ⟨z,hz⟩ := Saturated.split x.val y.val
    exact ⟨⟨z⟩, mul_le_mul_of_nonneg_left hz (D.c_pos i).le⟩

instance [∀ A, WSpace (D.X i A)] [PreservesInterpolation (D.X i)] : PreservesInterpolation (D.Stage i) where
  wMap_run g := by
    change WMap (Zoom.mk ∘ (run (g.g i)) ∘ Zoom.val)
    exact Zoom.wMap_mk.comp ((PreservesInterpolation.wMap_run _).comp Zoom.wMap_val)
  wMap_pack := by
    refine ⟨continuous_pack, fun u v w h => ?_⟩
    apply Zoom.ext
    exact PreservesInterpolation.wMap_pack.map (Zoom.toLoop u) (Zoom.toLoop v) (Zoom.toLoop w) fun z =>
      congrArg Zoom.val (h z)

abbrev base (A : D.Reg) (i : ι) : D.Stage i A :=
  Zoom.mk (A.o i)

instance : Pointed D.U D.Stage D.base where
  run_near g := g.bound
  pack_near _ _ := UL.Near.refl _
  vac_near := UL.Near.refl _

end Stage

abbrev Pool (D : WireLimit R) : D.Reg → Type 1 :=
  Tangent D.U D.Stage D.base

/-- The pointed ultralimit. Unfold for direct access. -/
def Lake (D : WireLimit R) := D.Pool

instance : Nonempty (D.Lake A) := ⟨UL.base ..⟩

instance : MetricSpace (D.Lake A) := by unfold Lake; infer_instance
instance : Wires D.Lake := by unfold Lake; infer_instance
instance : IsometricGates D.Lake := inferInstanceAs (IsometricGates D.Pool)
instance [∀ i, Nice (D.X i)] : Nice D.Lake := inferInstanceAs (Nice D.Pool)
instance [∀ i, Saturated (D.X i)] : Saturated D.Lake :=
  inferInstanceAs (Saturated D.Pool)
instance [UL.Free D.U] : CompleteSpace (D.Lake A) :=
  inferInstanceAs (CompleteSpace (D.Pool A))

section Structure
variable [∀ i A, Space (D.X i A)]
instance : Space (D.Lake A) := inferInstanceAs (Space (D.Pool A))
variable [UL.Free D.U] [∀ i A, WSpace (D.X i A)]
instance : WSpace (D.Lake A) := inferInstanceAs (WSpace (D.Pool A))
instance [∀ i A, DiskSpace (D.X i A)] : DiskSpace (D.Lake A) :=
  inferInstanceAs (DiskSpace (D.Pool A))
instance [∀ i, PreservesInterpolation (D.X i)] : PreservesInterpolation D.Lake :=
  inferInstanceAs (PreservesInterpolation D.Pool)
end Structure

/-- Representation before metric rescaling. -/
def Lim (D : WireLimit R) {A : D.Reg}
    (x : ∀ i, D.X i (A.obj i)) (a : D.Lake A) : Prop :=
  UL.Lim (fun i => Zoom.mk (x i)) a

def Bounded (D : WireLimit R) (A : D.Reg)
    (x : ∀ i, D.X i (A.obj i)) : Prop :=
  ∃ M : ℝ, ∀ᶠ i in (D.U : Filter ι), D.c i * dist (x i) (A.o i) ≤ M

def Reg.base (A : D.Reg) : D.Lake A := UL.base ..

lemma Reg.lim_base (A : D.Reg) : D.Lim A.o A.base := UL.lim_base

def rep (D : WireLimit R) {A : D.Reg} (a : D.Lake A) (i : ι) :=
  (a.rep i).val

lemma lim_rep (D : WireLimit R) {A : D.Reg} (a : D.Lake A) :
    D.Lim (D.rep a) a := a.lim_rep

variable {x y : ∀ i, D.X i (A.obj i)} {a b : D.Lake A}

def Bounded.pt (h : D.Bounded A x) : D.Lake A :=
  UL.Near.pt (x := fun i => Zoom.mk (x i)) h

lemma Bounded.lim_pt (h : D.Bounded A x) : D.Lim x h.pt :=
  UL.Near.lim_pt _

lemma Lim.bounded (h : D.Lim x a) : D.Bounded A x := UL.Lim.bounded h

lemma Lim.dist (hx : D.Lim x a) (hy : D.Lim y b) :
    Tendsto (fun i => D.c i * dist (x i) (y i)) D.U (𝓝 (dist a b)) :=
  UL.Lim.dist hx hy

lemma Lim.unique (hx : D.Lim x a) (hy : D.Lim x b) : a = b :=
  UL.Lim.unique hx hy

lemma Lim.congr_dist (hx : D.Lim x a)
    (h : Tendsto (fun i => D.c i * Dist.dist (x i) (y i)) D.U (𝓝 0)) :
    D.Lim y a := UL.Lim.congr_dist hx h

lemma Lim.congr (hx : D.Lim x a)
    (h : ∀ᶠ i in (D.U : Filter ι), x i = y i) :
    D.Lim y a := UL.Lim.congr hx (h.mono fun _ hi => congrArg Zoom.mk hi)

lemma Lim.eq_iff (hx : D.Lim x a) (hy : D.Lim y b) :
    a = b ↔ Tendsto (fun i => D.c i * Dist.dist (x i) (y i)) D.U (𝓝 0) :=
  UL.Lim.eq_iff hx hy

lemma Lim.pack (hx : D.Lim x a) {y : ∀ i, D.X i (B.obj i)}
    {b : D.Lake B} (hy : D.Lim y b) :
    D.Lim (fun i => x i ⊠ y i) (a ⊠ b) := by
  unfold Lim at hx hy
  exact UL.Lim.pack (a := show D.Pool A from a) (b := b) hx hy

lemma Lim.run (h : D.Lim x a) (g : A ⇝ B) :
    D.Lim (fun i => run (g.g i) (x i)) (run g a) := by
  unfold Lim at h
  exact UL.Lim.run (a := show D.Pool A from a) h g

lemma lim_vac (D : WireLimit R) : D.Lim (fun _ => vac) (vac : D.Lake unitR) :=
  UL.lim_vac (o := D.base) (U := D.U)

open scoped unitInterval in
lemma Lim.chord [∀ i A, Space (D.X i A)]
    (hx : D.Lim x a) (hy : D.Lim y b) {s : ι → I} {t : I}
    (ht : Tendsto s D.U (𝓝 t)) :
    D.Lim (fun i => chord (x i) (y i) (s i)) (chord a b t) :=
  (UL.Lim.chord hx hy ht).congr (Eventually.of_forall fun _ => (Zoom.mk_chord ..).symm)

variable {K : Type*} [TopologicalSpace K]

def LimC (D : WireLimit R) {A : D.Reg}
    (x : ∀ i, K → D.X i (A.obj i)) (a : K → D.Lake A) : Prop :=
  ∀ ⦃s : ι → K⦄ ⦃t : K⦄, Tendsto s D.U (𝓝 t) → D.Lim (fun i => x i (s i)) (a t)

lemma LimC.point {f : ∀ i, K → D.X i (A.obj i)} {g : K → D.Lake A}
    (h : D.LimC f g) (t : K) : D.Lim (fun i => f i t) (g t) :=
  h tendsto_const_nhds

section
variable [UL.Free D.U] [∀ i A, Space (D.X i A)]

lemma exists_limC [CompactSpace K] (g : C(K, D.Lake A)) :
    ∃ f : ∀ i, C(K, D.X i (A.obj i)), D.LimC (fun i => f i) g := by
  obtain ⟨f,h⟩ := UL.exists_limC (show C(K,D.Pool A) from g)
  exact ⟨fun i => ⟨_, Zoom.continuous_val.comp (f i).continuous⟩, h⟩

lemma LimC.wCenter [∀ i A, WSpace (D.X i A)]
    {u : ∀ i, C(Circle, D.X i (A.obj i))} {v : C(Circle, D.Lake A)}
    (h : D.LimC (fun i => u i) v) :
    D.Lim (fun i => wCenter (u i)) (wCenter v) := by
  let u' (i : ι) : C(Circle, D.Stage i A) :=
    ⟨_, Zoom.continuous_mk.comp (u i).continuous⟩
  exact UL.LimC.wCenter (u := u') (a := show C(Circle,D.Pool A) from v) h

end

end WireLimit

end OAI.NumberTheory.Transcendence.PeriodBounds
