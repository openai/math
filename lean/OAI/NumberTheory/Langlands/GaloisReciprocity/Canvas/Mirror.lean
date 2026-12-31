module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Meter

/-!
# Mirror

Geometry of synthesis on a sky. The rays descend from the Score
and are sampled on a ribbon pixel geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open Angular Tiles
variable {S : Song K} {A : Sky}

structure Mirror (K : Type) [Group K] [TopologicalSpace K] (A : Sky) where
  proj : K →ₜ* A.G
  surj : Function.Surjective proj

namespace Mirror

variable (M : Mirror K A)

def label (x : A.G) : K := (M.surj x).choose

omit [GalCompact K] in
lemma proj_label (x) : M.proj (M.label x) = x := (M.surj x).choose_spec

abbrev down := TimeGroup.map M.proj

def up (z : A.Z) : TimeGroup K := (z.1, M.label z.2)

omit [GalCompact K] in
lemma down_up (z) : M.down (M.up z) = z := Prod.ext rfl (M.proj_label z.2)

def v (C : Score S) (x : A.G) := (C.V.v (M.label x)).ofLp

def ray (C : Score S) (s : Side) (z : A.Z) : Fin C.r → ℝ :=
  fun i => exp (Stage.tune s C.d * z.1.toAdd) * M.v C z.2 i

lemma ray_up (C : Score S) (s : Side) (z : A.Z) :
    M.ray C s z = (C.ray s (M.up z)).ofLp := by cases s <;> rfl

structure Reflects (S : Song K) (h : Nat.Primes → K) : Prop where
  v (C : Score S) (x : K) : M.v C (M.proj x) = (C.V.v x).ofLp
  frob {p} : A.good p → A.frob p = M.proj (h p)

namespace Reflects

variable {M} {h : Nat.Primes → K} (hr : M.Reflects S h)
include hr

lemma ray (C : Score S) (s : Side) (z : TimeGroup K) :
    M.ray C s (M.down z) = (C.ray s z).ofLp := by
  unfold Mirror.ray
  change (fun i => _ * M.v C (M.proj z.2) i) = _
  rw [hr.v]
  cases s <;> rfl

lemma disp (p) (hp : A.good p) (j) (x : K) :
    A.disp p j (M.proj x) =
      M.down ((Multiplicative.ofAdd (log p.val), x*h p*x⁻¹) ^ j) := by
  rw [Sky.disp, hr.frob hp, map_pow]
  congr 1
  exact Prod.ext rfl (by simp [down])

lemma joins (C : Score S) {p} (hp : A.good p) {x y}
    (hj : Joins A (shot C.pos.flip p) x y) :
    ∃ w : TimeGroup K,
      y = x * M.down (C.forward w) ∧ w.1.toAdd = log p.val ∧ IsConj w.2 (h p) := by
  let d k : TimeGroup K := (Multiplicative.ofAdd (log p.val), k*h p*k⁻¹)
  have hc k : IsConj (d k).2 (h p) := (isConj_iff.mpr ⟨k, rfl⟩).symm
  cases e : C.pos with
  | low =>
    rw [e] at hj
    change ∃ k, y*A.disp p 1 k = x at hj
    obtain ⟨k, rfl⟩ := hj
    obtain ⟨k, rfl⟩ := M.surj k
    refine ⟨d k, ?_, rfl, hc k⟩
    rw [hr.disp p hp, pow_one, Score.forward, ite_eq_left e, map_inv]
    exact (mul_inv_cancel_right y (M.down (d k))).symm
  | high =>
    rw [e] at hj
    change ∃ k, x*A.disp p 1 k = y at hj
    obtain ⟨k, rfl⟩ := hj
    obtain ⟨k, rfl⟩ := M.surj k
    refine ⟨d k, ?_, rfl, hc k⟩
    simp [hr.disp p hp, Score.forward, e, d]

end Reflects
end Mirror

structure Sheet (K : Type) (r : Ribbon A) where
  g : K
  pix (s : Side) (b : Band) : Pixel (r.slot s b)
  rep (s : Side) (b : Band) : (pix s b).pane → A.Z

namespace Sheet

variable {r : Ribbon A} (P : Sheet K r)
  (M : Mirror K A) (C : Score S)

abbrev pane (s b) := (P.pix s b).pane

abbrev atPane (s b) (i : P.pane s b) := M.up (P.rep s b i)

def frame (m : ℕ) (T : ℝ) : Frame (C.tempo m T) A where
  ribbon := r
  positive := C.pos
  pix := P.pix
  v s b i := M.ray C s (P.rep s b i)

lemma frame_v (m T) (s b i) :
    (P.frame M C m T).v s b i = (C.ray s (P.atPane M s b i)).ofLp :=
  M.ray_up ..

structure Aligned : Prop where
  shift : P.g ∈ C.D
  mask (x : K) : M.proj x ∈ r.carrier → P.g⁻¹*x ∈ S.H

structure Sharp (q : LieQuotient K) (T : ℝ) : Prop extends P.Aligned M C where
  supported (s : Side) {b : Band} (hb : b.Good) : (P.pix s b).Supported
  rep_mem (s : Side) {b : Band} (hb : b.Good) (i : P.pane s b) :
    P.rep s b i ∈ r.support b
  near (s : Side) {b : Band} (hb : b.Good) (i : P.pane s b)
      (z : TimeGroup K)
      (hz : M.down z ∈ tsupport ((P.pix s b).shape i).thick.toFun) :
    Canvas.near q (exp (-4*precision T)) (P.atPane M s b i) z

namespace Sharp

variable {P M C} {q : LieQuotient K} {T : ℝ} (hs : P.Sharp M C q T)
include hs

lemma mem_D {x : K} (hx : P.g⁻¹*x ∈ S.H) : x ∈ C.D := by
  simpa using C.D.mul_mem hs.shift (C.sub hx)

lemma mem {s} {b : Band} (hb : b.Good) (i : P.pane s b) (z : TimeGroup K)
    (hz : ((P.pix s b).shape i).thick (M.down z) ≠ 0) :
    z.1.toAdd ∈ b.times ∧ P.g⁻¹*z.2 ∈ S.H := by
  have hv := r.mem_support (hs.supported s hb i _ hz)
  exact ⟨hv.1, hs.mask _ hv.2⟩

lemma closed {s} {b : Band} (hb : b.Good) (i : P.pane s b) (z : TimeGroup K)
    (hz : M.down z ∈ tsupport ((P.pix s b).shape i).thick.toFun) :
    P.g⁻¹*z.2 ∈ S.H := by
  have h : tsupport ((P.pix s b).shape i).thick.toFun ⊆ Prod.snd ⁻¹' r.carrier :=
    closure_minimal
      (fun _ h => (r.mem_support (hs.supported s hb i _ h)).2)
      (r.clopen.isClosed.preimage continuous_snd)
  exact hs.mask _ (h hz)

lemma masked {s} {b : Band} (hb : b.Good) (i : P.pane s b) :
    P.g⁻¹*(P.atPane M s b i).2 ∈ S.H := by
  apply hs.mask
  rw [show M.proj (P.atPane M s b i).2 = (P.rep s b i).2 from M.proj_label _]
  exact (hs.rep_mem s hb i).2

lemma time {m : ℕ} (hm : Meter C m T) {s} {b : Band}
    (hb : Stage.FitsBand (C.tempo m T).horizon b) (i : P.pane s b) :
    C.d*|(P.atPane M s b i).1.toAdd| ≤ (C.tempo m T).L :=
  hm.rate (hm.time hb (hs.rep_mem s hb.toGood i).1)

lemma aims {m : ℕ} (hm : Meter C m T) (hd : C.Damped q (precision T))
    (hc : C.pos = .low) :
    (P.frame M C m T).Aims (M.ray C .low) (M.ray C .high) := by
  refine ⟨hc, ?_⟩
  intro s b hb i z hz j
  have h : (if s = .low then M.ray C .low else M.ray C .high) = M.ray C s := by cases s <;> rfl
  rw [h, frame_v, M.ray_up]
  have hx : ((P.pix s b).shape i).thick (M.down (M.up z)) ≠ 0 := by rwa [M.down_up]
  have hr := hd.ray s (hs.near s hb.toGood i _ (subset_closure hx))
    (hs.mem_D (hs.masked hb.toGood i))
    ((hs.time hm (hm.fits hb) i).trans hm.small)
    ((hm.rate (hm.time (hm.fits hb) (hs.mem hb.toGood i _ hx).1)).trans hm.small)
  rw [abs_sub_comm]
  exact (Outline.coord_bound _ j).trans hr

end Sharp
end Sheet
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
