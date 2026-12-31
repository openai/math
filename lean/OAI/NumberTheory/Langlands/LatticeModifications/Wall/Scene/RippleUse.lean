module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands.Berk Sampling Set Filter Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

lemma tracer_univ (b : ℝ) : C.Tracer b univ :=
  ⟨fun _ _ _ => subset_univ _, by intros; trivial⟩

universe v
variable {C} {I : Type v} {U : UFrame I}
  {c : I → Scene S F} {b M : ℝ} {w : S.Panel → ℝ}
  {u : ∀ i, (c i).Strings → ℝ} {trace : Set C.Strings} {x : C.Strings}

lemma rise_eq (hx : x ∈ trace) :
    C.rise U c trace u x = (C.drift U c).low u x := by simp [rise, hx]

lemma rise_top (hx : x ∉ trace) :
    C.rise U c trace u x = ⊤ := by simp [rise, hx]

namespace Ripple

lemma bound (h : C.Ripple U c b M w u trace) (x) :
    ↑M ≤ C.rise U c trace u x := by
  by_cases hx : x ∈ trace
  · rw [rise_eq hx]
    exact Drift.Secure.le_low ⟨1,(h.flat hx 1 one_pos).mono fun _ hi => hi.1⟩
  · rw [rise_top hx]; exact le_top

lemma wavy [RippleAPI.{v}] (h : C.Ripple U c b M w u trace) :
    C.Wavy b w (C.rise U c trace u) := RippleAPI.wavy h


lemma infTracks [RippleAPI.{v}] (h : C.Ripple U c b M w u trace)
    (hx : x ∈ trace) {s} (hs : 0 < s) (sv : VG F.K s)
    {V : C.Strings → ℝ} (hV : C.Legible V)
    {V'} (ht : (C.drift U c).Traces (C.ball x s) V V') :
    InfTracks U (C.rise U c trace u) V (C.ball x s) u V' (fun i => C.crossBall (c i) x s) := by
  have eq : (fun i => ⋃ y ∈ C.ball x s, C.crossBall (c i) y s) =
      (fun i => C.crossBall (c i) x s) := by
    ext i z
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨y,hy,hz⟩ => (Near.crossNear hy).trans hz, fun hz => ⟨x,Near.refl _ _,hz⟩⟩
  rw [← eq]
  exact RippleAPI.booklet (B := C.ball x s) h hs (fun _ hy _ hz => Near.trans hy hz) (h.tracer.ball hx s hs)
    (RippleAPI.ballot.{v} hV x hs sv) ht

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
