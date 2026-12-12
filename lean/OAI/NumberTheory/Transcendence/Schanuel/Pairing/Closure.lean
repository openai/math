module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Polynomial
public import OAI.NumberTheory.Transcendence.Schanuel.StateLimit
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection

/-!
# Closure properties for arithmetic pairing

`ClosedPairs` specifies closure properties of a predicate on families of
limit states. In applications, these families are approximated by arithmetic
circuits of low height independent of the packet, allowing auxiliary registers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter Presentation Circuit CAT Calibration
namespace Pairing

variable {p : Plan}

abbrev StateFamily (f : SelectedScales p) := ∀ (i : f.I) (_ : p.P), ThermalSystem (p.sky (f.n i))

abbrev Family (f : SelectedScales p) (E : StateFamily f) (X : Rack) :=
  ∀ i s, Phases → StateLimit (E i s) (X.post p (f.n i))

abbrev Perm (X Y : Rack) := ∀ n b, X n b ≃ Y n b

abbrev Act (f : SelectedScales p) (X Y : Rack) :=
  ∀ (i : f.I) (_ : p.P), Phases → (X.post p (f.n i) ⇝ Y.post p (f.n i))

/-- Arithmetic gates. The representation hypothesis is eventual;
an arbitrary placeholder action can be used at bad indices. -/
def Binds (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X) (d : Act f X X) : Prop :=
  Usable w X g ∧ ∀ᶠ i in f.V, ∀ s θ, ∀ᶠ b in cloud,
    (d i s θ).mat b = MatrixHeight.run (f.σ i s b) (Phase.z (w.S (f.n i)) (θ b)) (g (f.n i) b).val

def Drives (f : SelectedScales p) (w : Waist p) (X : Rack) (d : Act f X X) : Prop :=
  ∃ g : Program X, Binds f w X g d

section

variable {f : SelectedScales p} {E : StateFamily f} {X Y : Rack}

def Close (ε : ℝ) (x y : Family f E X) : Prop :=
  ∀ᶠ i in f.V, ∀ s θ, dist (x i s θ) (y i s θ) ≤ ε

abbrev Perm.act (e : Perm X Y) (f : SelectedScales p) : Act f X Y :=
  fun i _ _ => MatrixIso.perm (e (f.n i))

namespace Family

def cold (f : SelectedScales p) (E : StateFamily f) (X : Rack) : Family f E X :=
  fun i s _ => StateLimit.cold (E i s) _

def ghz (f : SelectedScales p) (E : StateFamily f) (X : Rack) (a b : ℕ → ℝ) : Family f E X :=
  fun i s _ => StateLimit.pure _ ((E i s).ghz _ (a (f.n i)) (b (f.n i)))

def run (d : Act f X Y) (x : Family f E X) : Family f E Y :=
  fun i s θ => Circuit.Wiring.run (d i s θ) (x i s θ)

abbrev perm (e : Perm X Y) (x : Family f E X) : Family f E Y :=
  run (e.act f) x

def pack (x : Family f E X) (y : Family f E Y) : Family f E (X.prod Y) :=
  fun i s θ => x i s θ ⊠ y i s θ

def chord (x y : Family f E X) (t : unitInterval) : Family f E X :=
  fun i s θ => CAT.chord (x i s θ) (y i s θ) t

end Family

end

/-- Core pairing rules. -/
structure PairClass (f : SelectedScales p) (w : Waist p) (E : StateFamily f) where
  admissiblePair (X : Rack) (x : Family f E X) : Prop
  sized {X : Rack} {x : Family f E X} : admissiblePair X x → p.Sized X
  bounded {X : Rack} {x : Family f E X} : admissiblePair X x → ∃ b, Close b x (.cold f E X)
  cold {X} : p.Sized X → admissiblePair X (.cold f E X)
  pack {X Y : Rack} {x : Family f E X} {y : Family f E Y} :
    admissiblePair X x → admissiblePair Y y → admissiblePair (X.prod Y) (x.pack y)
  perm {X Y : Rack} (e : Perm X Y) {x : Family f E X} :
    admissiblePair X x → admissiblePair Y (x.perm e)
  run {X : Rack} {d : Act f X X} {x : Family f E X} :
    Drives f w X d → admissiblePair X x → admissiblePair X (x.run d)
  chord {X : Rack} {x y : Family f E X} :
    admissiblePair X x → admissiblePair X y → ∀ t, admissiblePair X (x.chord y t)

structure ClosedPairs (f : SelectedScales p) (w : Waist p) (E : StateFamily f) extends PairClass f w E where
  ghz {X} (sx : p.Sized X) (dy : ∀ᶠ n in p.U, (X n).Dyadic) (a b : ℕ → ℝ)
    (hb : ∃ C, ∀ᶠ n in p.U, a n ≤ b n ∧
      (X.post p n).rate * ((a n)^2 + (b n)^2) ≤ C) :
    admissiblePair X (.ghz f E X a b)
  excise {X} {x : Family f E X}
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (Y : Rack) (y : Family f E Y) (z : Family f E (X.prod Y)),
        admissiblePair (X.prod Y) z ∧ Close ε (x.pack y) z) :
    admissiblePair X x

end Pairing

namespace Calibration.Plan.Sized

variable {p : Plan} {X : Rack}

lemma rate_bound (h : p.Sized X) :
    ∃ C, ∀ᶠ n in p.U,
      (X.post p n).HasRate (X.post p n).rate ∧ (X.post p n).rate * p.K n ^ 2 ≤ C := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, h.mono fun n hn => ?_⟩
  let r (b : ℕ) := p.t n b ^ 2 * Real.log (X.dim n b)
  have ic : Set.Icc 0 (C / p.K n ^ 2) ∈ cloud.map r := by
    change ∀ᶠ b in cloud, 0 ≤ r b ∧ r b ≤ C / p.K n ^ 2
    filter_upwards [hn] with b hb
    exact ⟨mul_nonneg (sq_nonneg _) (Real.log_nonneg (X.one_le_dim n b)),
      (le_div_iff₀ (pow_pos (p.K_pos n) _)).mpr (by unfold r; rwa [mul_right_comm])⟩
  obtain ⟨a, ha, ha'⟩ := isCompact_Icc.ultrafilter_le_nhds' _ ic
  have rate : (X.post p n).HasRate a := ha'
  rw [rate.rate]
  exact ⟨rate, (le_div_iff₀ (pow_pos (p.K_pos n) _)).mp ha.2⟩

lemma warm (h : p.Sized X) (dy : ∀ᶠ n in p.U, (X n).Dyadic) :
    ∀ᶠ n in p.U, (X.post p n).Warm := by
  obtain ⟨_, hb⟩ := h.rate_bound
  filter_upwards [hb, dy] with n hr hd using ⟨hd, hr.1⟩

end Calibration.Plan.Sized

namespace Pairing

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f} {X Y : Rack}

lemma ClosedPairs.ghz_small (H : ClosedPairs f w E) (sx : p.Sized X)
    (dy : ∀ᶠ n in p.U, (X n).Dyadic) (a b : ℕ → ℝ)
    (hb : ∃ C, ∀ᶠ n in p.U, -(C * p.K n) ≤ a n ∧ a n ≤ b n ∧ b n ≤ C * p.K n) :
    H.admissiblePair X (.ghz f E X a b) := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨M, hk⟩ := sx.rate_bound
  apply H.ghz sx dy
  refine ⟨2 * C^2 * M, ?_⟩
  filter_upwards [hb, hk] with n hb hk
  refine ⟨hb.2.1, ?_⟩
  calc
    _ ≤ _ * ((C * p.K n)^2 + (C * p.K n)^2) := mul_le_mul_of_nonneg_left
      (add_le_add (sq_le_sq' hb.1 (hb.2.1.trans hb.2.2)) (sq_le_sq' (hb.1.trans hb.2.1) hb.2.2))
      hk.1.nonneg
    _ = 2 * C^2 * ((X.post p n).rate * p.K n ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk.2 (by positivity)

namespace Close

variable {ε δ : ℝ} {x y z : Family f E X}

lemma zero (x : Family f E X) : Close 0 x x :=
  .of_forall fun _ _ _ => (dist_self _).le

lemma weaken (h : Close ε x y) (hle : ε ≤ δ) : Close δ x y :=
  h.mono fun _ i s θ => (i s θ).trans hle

lemma symm (h : Close ε x y) : Close ε y x :=
  h.mono fun _ i s θ => (dist_comm ..).trans_le (i s θ)

lemma trans (h : Close ε x y) (k : Close δ y z) : Close (ε + δ) x z :=
  (h.and k).mono fun _ i s θ =>
    (dist_triangle _ _ _).trans (add_le_add (i.1 s θ) (i.2 s θ))

lemma run (h : Close ε x y) (d : Act f X Y) : Close ε (x.run d) (y.run d) :=
  h.mono fun _ i s θ => (dist_run ..).trans_le (i s θ)

lemma pack {u v : Family f E Y} (h : Close ε x y) (k : Close δ u v) :
    Close (ε + δ) (x.pack u) (y.pack v) :=
  (h.and k).mono fun _ i s θ => (dist_pack_le ..).trans (add_le_add (i.1 s θ) (i.2 s θ))

lemma pack_right (h : Close ε x y) (u : Family f E Y) :
    Close ε (x.pack u) (y.pack u) :=
  (h.pack (.zero u)).weaken (add_zero _).le

lemma chord {u v : Family f E X} (h : Close ε x y) (k : Close ε u v) (t : unitInterval) :
    Close ε (x.chord u t) (y.chord v t) :=
  (h.and k).mono fun _ i s θ => (dist_chord_le ..).trans <|
    (add_le_add (mul_le_mul_of_nonneg_left (i.1 s θ) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (i.2 s θ) t.property.1)).trans_eq (by ring)

end Close

namespace ClosedPairs

variable (H : ClosedPairs f w E)

lemma closed {x : Family f E X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, H.admissiblePair X y ∧ Close ε x y) : H.admissiblePair X x := by
  apply H.excise
  intro ε hε
  obtain ⟨y, hy, c⟩ := h ε hε
  exact ⟨X, y, y.pack y, H.pack hy hy, c.pack_right y⟩

lemma of_eventually {x y : Family f E X} (hy : H.admissiblePair X y)
    (he : ∀ᶠ i in f.V, ∀ s θ, x i s θ = y i s θ) : H.admissiblePair X x :=
  H.closed fun _ hε => ⟨y, hy, he.mono fun _ i s θ => by rw [i, dist_self]; exact hε.le⟩

lemma fst {x : Family f E X} {y : Family f E Y}
    (h : H.admissiblePair _ (x.pack y)) : H.admissiblePair X x :=
  H.excise fun _ e => ⟨Y, y, _, h, (Close.zero _).weaken e.le⟩

open scoped Topology

/-- The fraction may also vary with the macro index (not packet or phase). -/
lemma chord_vary {x y : Family f E X} (hx : H.admissiblePair X x) (hy : H.admissiblePair X y)
    (t : f.I → unitInterval) :
    H.admissiblePair X (fun i s θ => CAT.chord (x i s θ) (y i s θ) (t i)) := by
  let u := (f.V.map t).lim
  have hu : Tendsto t f.V (𝓝 u) := Ultrafilter.le_nhds_lim _
  obtain ⟨a, ha⟩ := H.bounded hx
  obtain ⟨b, hb⟩ := H.bounded hy
  apply H.closed
  intro ε he
  refine ⟨x.chord y u, H.chord hx hy u, ?_⟩
  have hlim : Tendsto (fun i => dist (t i) u * (a+b)) f.V (𝓝 0) := by
    simpa using (hu.dist (tendsto_const_nhds (x := u))).mul_const (a+b)
  filter_upwards [hlim.eventually (ge_mem_nhds he), ha.trans hb.symm] with i h g s θ
  rw [Family.chord, dist_chord_time]
  exact (mul_le_mul_of_nonneg_left (g s θ) dist_nonneg).trans h

end ClosedPairs
