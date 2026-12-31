module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Range
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mixes.Mixer
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Convolve

/-!
# Uniformly tested dial words
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

namespace Nozzle

private lemma eqn {X : Clear U R} (a b : Nozzle D X)
    (h : ∀ i, a.c i = b.c i) (k : ∀ i, a.k i = b.k i) : a = b := by
  cases a; cases b
  exact congrArg₂ _ (funext h) (funext k)

lemma knob_idle (X Y : Clear U R) :
    (idle D X).tensor (idle D Y) = idle D (X ⊗ₒ Y) :=
  eqn _ _ (fun _ => add_zero _) (fun _ => (TensorPP.rect_top ..).trans (TensorPP.cyl_top ..))

lemma knob_move_idle (X : Clear U R) (z) : (idle D X).move z = idle D X :=
  eqn _ _ (fun _ => mul_zero _) (fun _ => RawPP.Hom.app_top ..)

lemma knob_move {X Y : Clear U R} (a : Nozzle D X) (b : Nozzle D Y) (z) :
    (a.tensor b).move z = (a.move z).tensor (b.move z) :=
  eqn _ _ (fun _ => mul_add ..) (fun _ => WireSys.Emb.app_rect ..)

end Nozzle

variable {N : Ac.{0}} [Tensor N] {M : ModeAlg} {b : Rack N U R}

namespace Transceiver

variable (t : Bench M b D) (w : Ctx Noise)

lemma run_off :
    t.run w (fun _ => .idle) = Nozzle.idle D _ := by
  obtain ⟨s,x⟩ := w
  induction s with
  | one => rfl
  | leaf => rfl
  | pair s r h k =>
    exact (congrArg₂ Nozzle.tensor (h _) (k _)).trans (Nozzle.knob_idle ..)

def tests {J : Type} (p : Bool) (x : M.Probe J) (c d : ℝ) (z : Option (I → TimeGroup G)) : J → Dial M I G :=
  fun j => .test p (x j) c d z

lemma run_turn (p : Bool) (x : M.Probe w.pos) (c d : ℝ) (z) :
    (t.run w (tests p x c d none)).move z = t.run w (tests p x c d (some z)) := by
  obtain ⟨s,a⟩ := w
  induction s with
  | one => exact Nozzle.knob_move_idle ..
  | leaf => rfl
  | pair s r h k =>
    exact (Nozzle.knob_move ..).trans
      (congrArg₂ Nozzle.tensor (h (a ∘ Sum.inl) (x ∘ Sum.inl)) (k (a ∘ Sum.inr) (x ∘ Sum.inr)))

end Transceiver

variable [U.CI] [TopologicalSpace G] {π : TimeGroup G → M.Mat}
variable {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)
variable {w v : Ctx Noise}

/-- Single context pre-amplification packet. -/
structure Packet (x : M.Probe w.pos) (a : Port D (Base b w)) (f : w.pos → Dial M I G) :
    Prop where
  valid : a.Valid
  reads (j) : (f j).Reads U π (x j)
  dock : t.dock (t.bench.run w f) a

lemma idle_packet (w : Ctx Noise) : t.Packet (w := w) 0 (.idle D _) (fun _ => .idle) :=
  ⟨t.law.idle _,fun _ => rfl,by rw [run_off]; exact t.dock_idle _⟩

variable {t} {x : M.Probe w.pos} {a : Port D (Base b w)} {f : w.pos → Dial M I G}

lemma Packet.pair {y : M.Probe v.pos} {a' : Port D (Base b v)} {g : v.pos → Dial M I G}
    (h : t.Packet x a f) (k : t.Packet y a' g) :
    t.Packet (w := w.pair v) (Sum.elim x y) (a.tensor a') (Sum.elim f g) where
  valid := t.law.tensor h.valid k.valid
  reads
  | .inl j => h.reads j
  | .inr j => k.reads j
  dock := t.dock_tensor h.dock k.dock

lemma Packet.turn {p : Bool} {c d : ℝ} (hc : 0 < c) (h : t.Packet x a (tests p x c d none))
    {z : I → TimeGroup G} {g} (l : Tendsto z U.f (𝓝 g)) :
    t.Packet (fun j => x j * gain π g) (a.move z) (tests p x c d (some z)) := by
  have e : Pace U z g.scale := ⟨g.scale_pos, (TimeGroup.continuous_scale.tendsto g).comp l⟩
  refine ⟨t.law.move h.valid e,fun j => ⟨hc,g,l, mul_smul_comm ..⟩,?_⟩
  rw [← run_turn]
  exact t.dock_move h.dock e

variable (t)

lemma tested (p : Bool) {c : ℝ} (d : ℝ) (hc : 0 < c) (w : Ctx Noise) (x : M.Probe w.pos) :
    ∃ a, t.Packet (w := w) x a (tests p x c d none) ∧
      ∀ i, a.c i = Fintype.card w.pos * (c * t.bench.ampl i + d) := by
  obtain ⟨s,label⟩ := w
  induction s with
  | one =>
    refine ⟨_,⟨t.law.idle _,(fun j => ⟨hc,rfl⟩),t.dock_idle _⟩,fun i => ?_⟩
    change 0 = (Fintype.card Empty : ℝ) * _
    simp
  | leaf =>
    have h := t.ready.valid (label ()) p (x ()) c d hc
    obtain ⟨a,ha⟩ := t.dock_exists _ h
    obtain ⟨v,e,-⟩ := t.dock_d ha h
    refine ⟨a,⟨v,(fun _ => ⟨hc,rfl⟩),ha⟩,fun i => ?_⟩
    change _ = (Fintype.card Unit : ℝ) * _
    simp [e,t.ready.shift]
  | pair s r h k =>
    obtain ⟨a,v,ca⟩ := h (label ∘ Sum.inl) (x ∘ Sum.inl)
    obtain ⟨b,tb,cb⟩ := k (label ∘ Sum.inr) (x ∘ Sum.inr)
    refine ⟨a.tensor b,
      ⟨t.law.tensor v.valid tb.valid,(fun _ => ⟨hc,rfl⟩),t.dock_tensor v.dock tb.dock⟩,
      fun i => ?_⟩
    change a.c i + b.c i = (Fintype.card (s.pos ⊕ r.pos) : ℝ) * _
    rw [Fintype.card_sum,Nat.cast_add,add_mul,ca,cb]

lemma buttonhole (p : Bool) (x : M.Probe w.pos) (m : ℝ) (hw : Nonempty w.pos) :
    ∃ c d a, 0 < c ∧ t.Packet (w := w) x a (tests p x c d none) ∧
      ∀ i, a.c i = t.bench.ampl i + m := by
  have h : 0 < (Fintype.card w.pos : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨a,k,g⟩ := t.tested p ((Fintype.card w.pos : ℝ)⁻¹ * m) (inv_pos.mpr h) w x
  refine ⟨_,_,_,inv_pos.mpr h,k,fun i => ?_⟩
  rw [g,← mul_add,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

lemma every_packet (w : Ctx Noise) (x : M.Probe w.pos) : ∃ a f, t.Packet (w := w) x a f := by
  obtain ⟨_,k,_⟩ := t.tested true 0 zero_lt_one w x
  exact ⟨_,_,k⟩

variable {t}

lemma Packet.score (h : t.Packet x a f) (E : N) :
    ∃ d : r.stage.Deg w E, H.Here x d ∧ t.bench.Scores f d ∧
      ∀ K, d K = (t.sound a E).d K := by
  obtain ⟨v,d,c,l⟩ := t.ready.here w E f x h.reads
  have j : (amplify a E).d = (t.bench.batch w E f).d :=
    (t.dock_d (t.dock_tensor h.dock (t.dock_idle _)) v).2.2
  refine ⟨d,l,c,?_⟩
  intro K
  obtain ⟨L,e⟩ := (b.roomIso w E).sub.surjective K
  rw [← e]
  exact (c L).trans (by rw [← j]; exact (t.sound_d h.valid ..).symm)

variable (t)

include t in
lemma mixes : Mixes H := by
  let : t.A.Compatible := t.compat
  intro w v E F x y
  obtain ⟨a,_,h⟩ := t.every_packet w x
  obtain ⟨a',_,k⟩ := t.every_packet v y
  obtain ⟨_,p,_,left⟩ := h.score E
  obtain ⟨_,q,_,right⟩ := k.score F
  obtain ⟨_,r0,_,joint⟩ := (h.pair k).score (E ⊗ₒ F)
  rw [← t.sound_tensor h.valid k.valid] at joint
  refine ⟨_,_,_,p,q,r0,?_⟩
  intro A B C D _ _ _ _ u v c a₁ a₂ b₁ b₂ c₁ c₂ _
  exact cell_convolution (R := t.A) (t.sound a E) (t.sound a' F)
    (r.stage.join ..) left right joint u v c a₁ a₂ b₁ b₂ c₁ c₂

variable {t}

/-- A packet bent by a reset. -/
inductive Bent (t : Transceiver D π H) (x : M.Probe w.pos) :
    Port D (Base b w) → (w.pos → Dial M I G) → Prop
| reset {a : Port D (Base b w)} {f : w.pos → Dial M I G} (h : t.Packet x a f) (c : I → ℝ) (m : ℝ)
    (l : Tendsto (c - a.c) U.f (𝓝 m)) : Bent t x (a.reset c) f

lemma Packet.bent (h : t.Packet x a f) : t.Bent x a f :=
  .reset h a.c 0 (by rw [sub_self]; exact tendsto_const_nhds)

lemma Bent.pair {y : M.Probe v.pos} {a' : Port D (Base b v)} {g : v.pos → Dial M I G}
    (h : t.Bent x a f) (k : t.Bent y a' g) :
    t.Bent (w := w.pair v) (Sum.elim x y) (a.tensor a') (Sum.elim f g) := by
  obtain @⟨a,_,h,c,m,l⟩ := h
  obtain @⟨d,_,k,e,n,j⟩ := k
  refine .reset (h.pair k) (c + e) (m + n) ((l.add j).congr (fun i => ?_))
  change (c i - a.c i) + (e i - d.c i) = (c i + e i) - (a.c i + d.c i)
  ring

lemma Bent.valid (h : t.Bent x a f) : a.Valid := by
  obtain ⟨h,_,_,l⟩ := h
  exact (t.dockLaw.reset _ _ h.valid l).1

lemma Bent.reads (h : t.Bent x a f) : ∀ j, (f j).Reads U π (x j) := by
  obtain ⟨h,_⟩ := h
  exact h.reads

lemma Bent.score (h : t.Bent x a f) (E : N) :
    ∃ d : r.stage.Deg w E, H.Here x d ∧ t.bench.Scores f d ∧
      ∃ m : ℝ, ∀ K, (t.sound a E).d K = d K + ↑(m * rk K) := by
  obtain ⟨h,c,m,l⟩ := h
  obtain ⟨d,k,s,e⟩ := h.score E
  refine ⟨d,k,s,m,fun K => ?_⟩
  erw [t.sound_reset h.valid _ l,e]

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
