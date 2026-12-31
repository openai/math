module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Grids
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials

/-!
# Reusing trials

A trial remains a trial under message pullback and precision refinement
(refined to coarser). Snapping message coordinates gives new trials;
this works also to pad an existing trial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN _root_.Filter

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
variable {H : Geo finiteKit} {M N : Lab finiteKit} {D D' : ALab finiteKit}
variable {m : Msg ι B M} {J : Mark ι B D} {J' : Mark ι B D'}
variable {t : Trial ι B M} {ε : ℝ}

omit [Fintype ι] in
lemma Box.Good.mesh_le {b : Box ι} (hb : b.Good ε) {σ : V ι} (hp : Vpos σ) (i : ι) :
    b.mesh σ i ≤ ε * σ i := by
  unfold Box.mesh Cell.mesh
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right (hb i).2 (hp i).le]

namespace Trial

/-- Move an extra value into the trial. -/
def roundG (t : Trial ι B M) (σ : V ι) (z : G ι B) : G ι B :=
  (snapV (t.stage.b.mesh σ) (t.change z.1), z.2)

omit [Fintype ι] in
lemma round_mem (t : Trial ι B M) (m : Msg ι B M) (z) :
    t.roundG m.σ z ∈ t.stage.ground m :=
  mem_grid_iff.mpr (snapV_mem _ _)


lemma Good.round_close (ht : t.Good m J ε) (hm : m.Valid) (he : 0 ≤ ε) (z : G ι B) :
    ‖scaled m.σ ((t.roundG m.σ z).1 - t.change z.1)‖ ≤ ε :=
  snapV_close hm.pos (t.stage.b.mesh_pos hm.pos) he (ht.box.mesh_le hm.pos) _

def pull (t : Trial ι B M) (f : N → M) : Trial ι B N := ⟨t.change, t.coord ∘ f, t.stage⟩

lemma Good.pull (ht : t.Good m J ε) (f : N → M) : (t.pull f).Good (m.pull f) J ε :=
  ⟨ht.change, fun i => ht.coord (f i), fun i => ht.tag (f i), ht.valid.pull f, ht.box⟩

lemma tendsto_pull (f : N → M) :
    Tendsto (fun t => pull t f) (trials m J) (trials (m.pull f) J) :=
  trials_basis.tendsto_right_iff.mpr fun _ he =>
    (eventually_good he).mono fun _ ht => ht.pull f

def pad (t : Trial ι B M) (m : Msg ι B M) (P : Lab finiteKit) (f : P → G ι B) :
    Trial ι B (M.prod P) :=
  ⟨t.change, fun i => t.coord i.1 + t.roundG m.σ (f i.2), t.stage⟩

lemma Good.pad (ht : t.Good m J ε) (hm : m.Valid) (he : 0 ≤ ε)
    (P : Lab finiteKit) (f : P → G ι B) :
    (t.pad m P f).Good (m.pad P f) J (ε + ε) := by
  have he' : ε ≤ ε + ε := by linarith
  refine ⟨ht.change.mono he', fun i => ?_, fun i => ?_,
    ht.valid.pad _ _ (fun p => t.round_mem m (f p)), ht.box.mono he'⟩
  · change ‖scaled m.σ ((t.coord i.1).1 + (t.roundG m.σ (f i.2)).1 -
        t.change ((m.m i.1).1 + (f i.2).1))‖ ≤ _
    rw [map_add, add_sub_add_comm, scaled_add]
    exact (norm_add_le ..).trans (add_le_add (ht.coord _) (ht.round_close hm he _))
  · exact congrArg (· + (f i.2).2) (ht.tag i.1)

lemma tendsto_pad (hm : m.Valid) (P : Lab finiteKit) (f : P → G ι B) :
    Tendsto (fun t => pad t m P f) (trials m J) (trials (m.pad P f) J) :=
  trials_basis.tendsto_right_iff.mpr fun _ he =>
    (eventually_good (half_pos he)).mono fun _ ht =>
      (ht.pad hm (half_pos he).le _ _).mono (by linarith)


variable {T : ℝ} {x : State H D.lab} {x' : State H D'.lab}

lemma Good.refines (ht : t.Good m J' ε) (r : Refines J' J T x' x) : t.Good m J ε :=
  let rr := r.push t.change (.refl _)
  ⟨ht.change, ht.coord, ht.tag,
    ⟨ht.valid.covers.mono rr.le rr.period, ht.valid.supports, ht.valid.mem⟩, ht.box⟩

lemma trials_refines (r : Refines J' J T x' x) : trials m J' ≤ trials m J :=
  trials_basis.ge_iff.mpr fun _ he =>
    (eventually_good he).mono fun _ ht => ht.refines r

lemma input_refines [Control H] (r : Refines J' J T x' x) (hv : J'.Valid) (hc : Caps D x 0 T) :
    ∀ᶠ t in trials m J', t.input m J' T x' = t.input m J T x := by
  filter_upwards [eventually_good zero_lt_one] with t ht
  unfold input Stage.input mark
  rw [(r.push _ _).signal_eq hc (t.mark_valid hv) ht.valid.covers]

end Trial

variable {w T : ℝ} {x : State H D.lab} {x' : State H D'.lab}

omit [Fintype ι] in
lemma OK.refines (h : OK w m J T x) (r : Refines J' J T x' x) (hv : J'.Valid) :
    OK w m J' T x' :=
  letI := h.good.control
  ⟨h.good, h.msg, hv, r.caps h.caps⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
