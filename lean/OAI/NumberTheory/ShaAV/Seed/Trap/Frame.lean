module

public import OAI.NumberTheory.ShaAV.Metric.Aff
public import OAI.NumberTheory.ShaAV.Seed.Trap.Graph

/-!
# Frames adapted to nonarchimedean absolute values

At each point we fix the representative with a maximal coordinate made 1.
Our choice of maximal coordinate depends only on the set of such coordinates.
Thus it is consistent on any ball of radius less than 1 (chordal), and in
particular frame distances agree with chordal distances.
-/

public section

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

variable (X : PV) (w : World) (x : X)

private def index : X.ι :=
  (X.exists_peak w x).choose

private lemma peak : X.Peak w x (index X w x) :=
  (X.exists_peak w x).choose_spec

private lemma index_eq {x y : X} (h : X.Peak w x = X.Peak w y) :
    index X w x = index X w y := by
  unfold index
  congr!

/-- Distinguished primitive representative. -/
def frame : X.ι → ℂ := X.aff x (index X w x)

lemma frame_sup : w.sup (frame X w x) = 1 :=
  (peak X w x).sup_aff

lemma frame_le (i : X.ι) : w.v (frame X w x i) ≤ 1 :=
  (peak X w x).aff_le i

lemma frame_rep : Represents X x (frame X w x) :=
  ⟨_, inv_ne_zero (peak X w x).ne, X.aff_eq_inv_smul ..⟩

lemma frame_mem {K : Amb} (h : X.Rat K x) (i : X.ι) : frame X w x i ∈ K :=
  div_mem (h _) (h _)

lemma frame_conj {g : ℂ ≃+* ℂ} (hg : X.Stable g) :
    Represents X (X.act g x) (g ∘ frame X w x) := by
  obtain ⟨c, hc, he⟩ := frame_rep X w x
  exact ⟨g c, (map_ne_zero g).mpr hc, funext fun i => by
    simp only [he, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hg.coord_act]⟩

variable [Mist.Ultra w.v]

lemma chord_le_frame (y : X) {u : X.ι → ℂ} (hu : Represents X y u) :
    X.chord w x y ≤ w.sup (u - frame X w x) := by
  rw [w.sup_sub_comm, ← mul_one (X.chord ..), ← frame_sup X w x]
  obtain ⟨a, -, ha⟩ := frame_rep X w x
  obtain ⟨b, -, rfl⟩ := hu
  simpa only [ha, w.loss_ultra, one_mul] using X.chord_le_sub w x y a b

private lemma index_eq_near {x y : X} (h : X.chord w x y < 1) :
    index X w x = index X w y :=
  index_eq X w (funext fun _ => propext
    ⟨fun px => px.of_chord_lt_one h, fun py => py.of_chord_lt_one (by rwa [X.chord_comm])⟩)

lemma frame_dist (y : X) :
    w.sup (frame X w x - frame X w y) = X.chord w x y := by
  refine le_antisymm ?_ (by rw [w.sup_sub_comm]; exact chord_le_frame X w x y (frame_rep ..))
  rcases lt_or_ge (X.chord w x y) 1 with h | h
  · rw [frame, frame, ← index_eq_near X w h]
    exact (peak X w x).aff_sub_le ((peak X w x).of_chord_lt_one h)
  · mist only [frame_sup X w x, frame_sup X w y, h]

lemma tri {ι : Type*} [Finite ι] {δ : ℝ} {u v z : ι → ℂ}
    (h : w.sup (u - v) < δ) (k : w.sup (v - z) < δ) : w.sup (u - z) < δ := by
  rw [← sub_add_sub_cancel u v z]
  mist only [h, k]

lemma frame_transfer {y : X} {φ : ℂ → ℂ} {r : ℝ} {u : X.ι → ℂ} (hr : r ≤ 1)
    (one : φ 1 = 1) (h : w.sup (φ ∘ frame X w x - frame X w x) < 1)
    (hu : Represents X y u) (ha : w.sup (φ ∘ frame X w x - u) < r) :
    w.sup (φ ∘ frame X w x - frame X w y) < r := by
  have near := (chord_le_frame X w x y hu).trans_lt
    (tri w (by rw [w.sup_sub_comm]; exact ha.trans_le hr) h)
  refine tri w ha ?_
  let i := index X w y
  have φi : (φ ∘ frame X w x) i = 1 := by
    rw [show i = _ from (index_eq_near X w near).symm, Function.comp_apply]
    exact (congrArg φ (div_self (peak X w x).ne)).trans one
  have eq : u - frame X w y = (u i - 1) • frame X w y := by
    rw [sub_smul, one_smul]
    obtain ⟨c, -, rfl⟩ := hu
    rw [Pi.smul_apply, smul_eq_mul, frame, X.aff_eq_inv_smul, smul_smul,
      mul_inv_cancel_right₀ (peak X w y).ne]
  rw [eq, w.sup_smul, frame_sup, mul_one, ← φi]
  rw [w.sup_sub_comm] at ha
  exact (w.le_sup (u - φ ∘ frame X w x) i).trans_lt ha

end SAV.Trap
