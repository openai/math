module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Knob

/-!
# Setting a zero-price quotient of a live room
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)

variable {w : Ctx Noise} {E : N} {J : Clear U R} (q : Sq (b.room w E) J)

abbrev flash (K : Sb (b.room w E)) : Sb (b.rawRoom w E) :=
  (b.roomIso w E).hom.push ((amber U R).sub K)

/-- Block port obtained with saturated segment from a bent packet. -/
structure Pipe (o : Port D J) (x : M.Probe w.pos) (f : w.pos → Dial M I G) : Prop where
  valid : o.Valid
  deg : (t.form o).deg = 0
  block : ∃ a, ∃ (L : t.A.Form (amber U R (b.room w E))), t.Bent (w := w) x a f ∧
    L.reframe (b.roomIso w E) = t.sound a E ∧
    L.Segment (t.form o) ((amber_exact U R).sq q)

lemma hush_deg (J : Clear U R) : (t.hush J).deg = 0 := by
  have h := (t.hush J).d_top.symm.trans (t.hush_top J)
  exact_mod_cast h

lemma off : t.Pipe q (.idle ..) 0 (fun _ => .idle) := by
  refine ⟨t.law.idle _, t.hush_deg _, _,t.hush _,(t.idle_packet w).bent, ?_, t.hush_segment _⟩
  erw [t.hush_tensor (Base b w) (b.amp E),Rack.roomIso,← Form.tensor_reframe_left]
  rfl

omit [Serre.Available.{0}] in
private lemma level {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    (d : L → ℝ) {a h : L} (le : a ≤ h) :
    ∃ m v : ℝ, d a + m * rk a = v ∧ d h + m * rk h = v := by
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨0,_,rfl,rfl⟩
  · let m := (d a - d h) / (rk h - rk a)
    have : m * (rk h - rk a) = d a - d h :=
      div_mul_cancel₀ _ (sub_pos.mpr (rk_strictMono lt)).ne'
    exact ⟨m,_,rfl,by linarith⟩

variable {t} {x : M.Probe w.pos} {p : Bool} {a : Port D (Base b w)}

lemma glide {c d} (hc : 0 < c) (h : t.Packet x a (tests p x c d none))
    (r0 : I → ℝ) {m} (l : Tendsto (r0 - a.c) U.f (𝓝 m))
    {u : I → TimeGroup G} {v : TimeGroup G} (hv : Tendsto u U.f (𝓝 v)) :
    t.Bent (fun j => x j * gain π v) ((a.reset r0).move u) (tests p x c d (some u)) :=
  .reset (h.turn hc hv) (fun i => (u i).scale * r0 i) (v.scale * m)
    ((((TimeGroup.continuous_scale.tendsto v).comp hv).mul l).congr fun _ => mul_sub ..)

private lemma reading {f} (h : t.Packet x a f)
    (r0 : I → ℝ) {m} (l : Tendsto (r0 - a.c) U.f (𝓝 m))
    (K : Sb (b.room w E)) (hx : r.stage.Regular w E (flash K)) :
    (amplify (a.reset r0) E).d ((amber U R).sub K) =
      ↑(r.stage.d (M.square x) (flash K) + m * rk (flash K)) := by
  obtain ⟨d,j,_,e⟩ := h.score E
  have g := (e (flash K)).symm.trans (H.agree j hx)
  have z := (t.dockLaw.reset _ r0 h.valid l).1
  erw [← t.sound_d z,t.sound_reset h.valid _ l,g,EReal.coe_add]

variable (t x p)

include t in
private lemma tune {v : ℝ} (o : Port D (b.room w E)) (ho : o.Valid)
    (lo : o.d ((amber U R).sub q.lo) = v) (hi : o.d ((amber U R).sub q.hi) = v) :
    ∃ s : Port D J, s.Valid ∧ o.c = s.c ∧ o.Sat s q ∧ s.d ⊤ = 0 := by
  obtain ⟨s,hs,e,d⟩ := t.law.sat ho q (by rw [lo]; simp) (by rw [hi]; simp)
  refine ⟨s,hs,e.symm,d,?_⟩
  calc
    s.d ⊤ = v + s.d ⊤ - v := (EReal.add_sub_cancel_left ..).symm
    _ = 0 := by rw [← lo,← d.2.1,d.1,hi,lo]; simp

lemma zero_deg (o : Port D J) (ho : o.Valid) (h : o.d ⊤ = 0) : (t.form o).deg = 0 := by
  have e : ((t.form o).deg : EReal) = 0 := by erw [← Form.d_top,t.degree _ ho,h]
  exact_mod_cast e

lemma lift_deg (o : Port D J) (ho : o.Valid) (h : o.d ⊤ = 0)
    {z r'} (hv : Pace U z r') : (t.form (o.move z)).deg = 0 := by
  have e := t.moving_price ho hv ⊤
  erw [AF.sub_top,Form.d_top,h,mul_zero] at e
  exact_mod_cast e

omit [Group G] [U.CI] [Serre.Available.{0}] in
lemma step {u : I → TimeGroup G} {v} (hv : Tendsto u U.f (𝓝 v)) :
    Pace U u v.scale :=
  ⟨v.scale_pos,(TimeGroup.continuous_scale.tendsto v).comp hv⟩

lemma live (hw : Nonempty w.pos)
    (lo : r.stage.Regular w E (flash q.lo))
    (hi : r.stage.Regular w E (flash q.hi)) :
    ∃ o c d,
      t.Pipe q o x (tests p x c d none) ∧ o.c = t.bench.ampl ∧
      ∀ (u : I → TimeGroup G) (v : TimeGroup G), Tendsto u U.f (𝓝 v) →
        t.Pipe q (o.move u) (fun j => x j * gain π v) (tests p x c d (some u)) := by
  have le : flash q.lo ≤ flash q.hi :=
    (b.roomIso w E).hom.push_mono ((amber U R).sub_mono q.lo_le_hi)
  obtain ⟨m,g,gl,gh⟩ := level (r.stage.d (w := w) (E := E) (M.square x)) le
  obtain ⟨c,d,a,hc,h,f⟩ := t.buttonhole p x (-m) hw
  have l : Tendsto (t.bench.ampl - a.c) U.f (𝓝 m) :=
    tendsto_const_nhds.congr fun i => show m = _ - a.c i from by rw [f]; ring
  have bent := Bent.reset h t.bench.ampl m l
  have val := t.amplify_valid bent.valid E
  obtain ⟨o,vo,e,k,z⟩ := tune t q _ val
    ((reading h _ l _ lo).trans (congrArg _ gl))
    ((reading h _ l _ hi).trans (congrArg _ gh))
  refine ⟨o,c,d,⟨vo,t.zero_deg o vo z,_,_,bent,(t.sound_eq bent.valid E).symm,
    t.segment val vo e k⟩, e.symm.trans (amplify_c ..),fun u v hv => ?_⟩
  have step := step hv
  exact ⟨t.law.move vo step,t.lift_deg o vo z step,_,_,glide hc h _ l hv,
    (t.sound_moved bent.valid E step).symm,t.moving_segment val vo e k step⟩

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
