module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Showing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.HeatWire
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Work setup with mesh data; winding circuits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {p : c.Plan}

/-- Setup with deep parameters, CM paint, grid data. -/
structure Jig (F : Surface K S) (C : Climate S) (w : f.Paint p) (y : YKit c.r) : Prop
    extends Setup F C f where
  paint : w.Good F C
  deep : p.Deep
  mesh : MeshOK y c.d c.L

abbrev YKit.outer {r : ℕ} (y : YKit r) : Alphabet := .ofFinite y.Box
abbrev YKit.frame {r : ℕ} (y : YKit r) (n : ℕ) [NeZero n] : Alphabet :=
  y.outer.prod (torus r n)

abbrev Tempo.Plan.mask (p : c.Plan) := MaskTape p.N c.d p.J
abbrev Tempo.Plan.cycles (p : c.Plan) := torus p.J p.N

namespace Jig
variable {w : f.Paint p} {y : YKit c.r} (j : Jig F C w y)
include j

lemma scale : Scale c.L p.N p.n p.J := j.deep.scale j.big
lemma u_pos : 0 < p.u := p.u_pos j.big.T_one
lemma up : p.u ≤ 1 := p.u_le j.big.T_one
lemma error_pos : 0 < p.error := p.error_pos j.big.T_one

lemma fine : y.Fine c.L p.n := j.mesh.good.fine j.scale.bign

lemma pos_match (hb : FitsBand c.horizon b)
    {i : f.Pane f.positive b} {a} (h : Contact f i a) :
    (w.packet _ _ a).Match (w.packet _ _ i) c.L p.n := by
  obtain ⟨q,hq,x,z,hx,hz,h⟩ := h
  obtain ⟨_, -, hm⟩ := j.paint.matches' q hq
  have he (s : Side) : Joins K (shot s q) x z ↔ Joins K (shot s.flip q) z x := by
    cases s <;> exact Iff.rfl
  exact (hm _ _ (j.big.head_fits f.positive) hb a i z x hz hx ((he _).mp h)).1

lemma neg_match (hb : FitsBand c.horizon b)
    {i : f.Pane f.positive.flip b} {a} (h : Contact f i a) :
    (w.packet _ _ i).Match (w.packet _ _ a) c.L p.n := by
  obtain ⟨q,hq,x,z,hx,hz,h⟩ := h
  obtain ⟨_, -, hm⟩ := j.paint.matches' q hq
  let u := c.head f.positive.flip
  have m (s) (hs : s = f.positive) (a' : f.Pane s u)
      (hz' : ((f.pix s u).shape a').thick z ≠ 0) :
      (w.packet _ _ i).Match (w.packet _ _ a') c.L p.n := by
    subst s
    exact (hm _ _ hb (j.big.head_fits _) i a' x z hx hz' h).1
  exact m _ (Side.flip_flip _) a hz

lemma mask_bulk : bulk p.mask ≤ c.M^2 * p.width := by
  rw [Tempo.Plan.mask, p.bulk_mask]
  have hd : (c.d : ℝ) ≤ c.M := by unfold Tempo.M; exact_mod_cast j.big.d
  tropical [hd, p.width_pos j.big.T_one, j.big.start]

lemma tail_tag_of_bulk {A B : Alphabet} (l : Port A B)
    (hb : bulk A ≤ c.M^10 * p.width)
    {t} (ht : |t| ≤ 2*p.u) : Tail (C.tag l t) (c.M^10) :=
  (tail_tag j.climate l t).mono (by
    tropical [ht,hb,p.u_eq,p.width_pos j.big.T_one,j.big.start,bulk_nonneg A])

lemma mask_hot {A : Alphabet} (l : Port p.mask A) :
    Tail (C.tag l p.u) (c.M^10) :=
  j.tail_tag_of_bulk _ (by tropical [j.mask_bulk,p.width_pos j.big.T_one,j.big.start])
    (by rw [abs_of_pos j.u_pos]; tropical [j.u_pos])

lemma mask_thermal {t} (ht : |t| ≤ 2*p.u) :
    Tail (C.thermal p.mask t) (c.M^10) := by
  rw [← C.tag_refl]
  exact j.tail_tag_of_bulk _
    (by tropical [j.mask_bulk,p.width_pos j.big.T_one,j.big.start]) ht

end Jig

variable {A : Alphabet}

/-- Static winding circuit for q using an extra mask and two static flags. -/
def Circuit (C : Climate S) (w : f.Paint p) (q : f.Pane s b → S.Flag A) : Prop :=
  ∃ (B : Alphabet) (u : Port A B) (v : Port (p.mask.prod p.mask) B)
    (a d : S.Flag B),
    Tail a (c.M^100) ∧ Tail d (c.M^100) ∧
    ∀ i, S.run u (q i) = S.run v (C.tag (w.packet _ _ i).graph p.u) + a + d

namespace Jig
variable {w : f.Paint p} {y : YKit c.r} (j : Jig F C w y)
variable (hb : FitsBand c.T b) {R : ℝ} (hr : Radius c R)
include j hb hr

lemma coil (s : Side) :
    ∃ u : Coupon (F.slot (f.X s b)), dist u 0 ≤ R⁻¹ ∧
      Safe (F.fee _) (b.vol s * c.rate b R) (c.M^100)
        (spin (f.pix s b)
          (fun i => C.tag ((w.packet _ _ i).graph (J := p.J)) p.u) u) := by
  obtain ⟨u,hu,pay⟩ := j.paint.wind _ _ hb R hr.lower
  have ht := Tail.of_range hu (inv_nonneg.mpr hr.pos.le)
  refine ⟨u, ht.size, ?_, ?_, ?_, pay.mono ?_⟩
  · exact (j.venue hb).slopeR s hr |>.nonneg
  · tropical [j.big.start]
  · apply (Tail.add
      (Tail.paint j.slot (fun i => j.mask_hot ((w.packet s b i).graph)))
      ((Tail.run_iff _).mpr ht)).mono
    tropical [hr.lower,j.big.start]
  · simp only [Tempo.cost_eq]
    tropical [(j.venue hb).cash s hr]

lemma spin_warm {q : f.Pane s b → S.Flag A} (hq : Circuit C w q) :
    ∃ u, dist u 0 ≤ R⁻¹ ∧ Warm s R (c.M^300) (spin (f.pix s b) q (F := F) u) := by
  obtain ⟨u,hu,hk⟩ := j.coil hb hr s
  obtain ⟨_,l,v,a,d,ha,hd,he⟩ := hq
  refine ⟨u,hu,Warm.of_safe ((Safe.run_iff l).mp ?_)⟩
  let k (i : f.Pane s b) := C.tag ((w.packet _ _ i).graph (J := p.J)) p.u
  change ∀ i, S.run l (q i) = S.run v (k i) + a + d at he
  rw [run_spin _ _ _ j.slot, funext he,
    ← spin_bump _ (fun i => S.run v (k i) + a) _ j.slot,
    ← spin_bump _ (fun i => S.run v (k i)) _ j.slot,
    ← run_spin _ _ _ j.slot]
  have hs := (j.venue hb).slopeR s hr
  have one : 1 ≤ c.M^100 := by tropical [j.big.start]
  exact (Safe.add hs (Safe.add hs (hk.run v)
      (Safe.play hs.total_le one ha)) (Safe.play hs.total_le one hd)).mono
        (by tropical [j.big.start])

lemma circuit_ticket {q : f.Pane s b → S.Flag A} (hq : Circuit C w q) :
    Ticket s R 1 ((f.pix s b).paint F q) := by
  obtain ⟨u,hu,hw⟩ := j.spin_warm hb hr hq
  apply Ticket.of_warm (j.venue hb) hr (hw.mono (by tropical [j.big.start]))
  rw [← spin_zero, spin, spin]
  apply (dist_sum_le ..).trans
  rw [dist_self, zero_add, Rack.dist_run, dist_comm]
  exact hu

lemma paid (x : Tri f s b S A)
    (hq : Circuit C w x.q)
    (hf : ∀ i, Tail (x.fire i) (c.M^300))
    (ht : Tail x.t (c.M^300)) :
    ∃ u, x.Paid R (c.M^300) (F := F) u := by
  obtain ⟨u,hu,hw⟩ := j.spin_warm hb hr hq
  exact ⟨u,hf,hw,ht,hu⟩

end Jig
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
