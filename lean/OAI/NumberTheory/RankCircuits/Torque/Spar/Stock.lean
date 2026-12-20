/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Mid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {x : Paint z.Spect}
  {m : ℕˢ} {y : HP z.Spect (HFin m)} {b : Bit z.Spect} {h : Steps z}


/-- Axis pair for medium channels. -/
structure Stock (F : Cab z) (s : Slot) (y : HP z.Spect (HFin m)) (b : Bit z.Spect) : Prop where
  mid : Mid s m
  yorth : hpOrth F.air.home y
  borth : hpOrth F.air.home b
  orth : hpOrth b y

structure Cast (F : Cab z) (s : Slot) (y : HP z.Spect (HFin m)) (b : Bit z.Spect)
    (h : Steps z) : Prop extends Stock F s y b where
  yfree : hpFree y h
  bfree : hpFree b h
  free : hpFree F.air.home h
  small (i) : h i * Pas.tick ≼ hsqrt s.a
  far (i) : (m : ℝˢ) ≤ |(h i : ℝˢ)|

namespace Cast
variable (c : Cast F s y b h)
include c

def fan : Fan z s m where
  toBlade := c.mid.blade
  b := b
  y := y
  orth := c.orth
  h := h
  fb := c.bfree
  fy := c.yfree
  space i := ⟨c.far i,c.mid.reach (c.small i)⟩
  l := 0
  d := drive


lemma ready : Pas.Ready y h :=
  ⟨c.mid.vol,fun i => c.mid.load (c.small i), c.yfree⟩

lemma right_eq : c.fan.right = drive • hpNode y := by
  change iconst _ (0 : ℤˢ) + drive • hpNode y = _
  rw [show iconst z.Spect (0 : ℤˢ) = 0 from by standardize; rfl,zero_add]

lemma right_short (i) : hpNode y i * Pas.tick ≺ hsqrt s.a :=
  c.mid.short (by xtrop only [c.mid.below,hpNode_bdd y i])

lemma right_signal : Agree s c.fan.right 0 (iconst _ 0) := by
  intro i
  rw [c.right_eq, Arr.smul_apply,Arr.zero_apply,iconst_apply,add_zero,sub_zero]
  push_cast
  rw [mul_comm,mul_div_assoc]; exact c.right_short i

lemma left_signal (hs : ∀ i, h i * Pas.tick ≺ hsqrt s.a) :
    Agree s c.fan.left 0 (iconst _ 0) := by
  intro i
  have t := c.right_signal i
  rw [Arr.zero_apply,iconst_apply,add_zero,sub_zero] at t
  rw [Arr.zero_apply,iconst_apply,add_zero,sub_zero]
  change ((((c.fan.right + drive • h) i) : ℝˢ) / _) ≺ _
  rw [Arr.add_apply,Arr.smul_apply]
  push_cast
  rw [add_div,mul_comm,mul_div_assoc,← tick_def]
  xtrop only [t,hs i]


lemma right : Rig F s c.fan.right := by
  rw [c.right_eq]
  refine ⟨c.mid.ready.good,fun i => ?_,c.yorth.node.smul _⟩
  rw [Arr.smul_apply]
  exact Mid.wave (by xtrop only [c.right_short i])

lemma jump : Rig F s (drive • h) := by
  refine ⟨c.mid.ready.good,fun i => ?_,c.free.smul _⟩
  rw [Arr.smul_apply]
  exact Mid.wave (c.small i)

lemma cut : Cut F c.fan :=
  ⟨c.borth,c.right.add c.jump,c.right⟩

local notation "M" => F.torch.mast s
local notation "R" => F.torch.roll s y h
local notation "Y" => F.lamp s q
local notation "D" => c.fan.rotor

lemma short_hit [Keeps z] (port : F.PortEnd) (n : NS q) (hs : ∀ i, h i * Pas.tick ≺ hsqrt s.a) :
    Fog 2 ((D).hook F.torch s • M c.fan.left • Y) (M c.fan.right • Y) := by
  rw [← tack_zero F c.mid.ready.good, ← tack_zero F c.mid.ready.good]
  have bz := Breeze.zero F c.mid.ready.good
  have f : hpFree b (0 : Paint z.Spect) := by standardize; intro; intros; rfl
  apply c.cut.sew port n bz bz f f 0 (c.left_signal hs) c.right_signal
  rw [join_zero]
  exact floats_zero c.mid.ready n c.cut.line


lemma roll_hit (n : NS q) :
    Fog 2 ((D).hook F.torch s • M c.fan.left • Y)
      (M c.fan.right • R • Y) := by
  let G := F.torch.gun s
  let B := z.helm s
  let T := F.torch.yaw s
  let r := c.fan.right
  let j := drive • h
  have g := F.torch.trio (live c.mid.ready.good)
  have e : G r * R = B.shift y (-h) * (G r * G j) := by
    change G c.fan.right * (z.helm s).move (F.torch.gun s) y h = _
    unfold r
    rw [g.gun.move_rev c.ready,Board.wheel_eq,c.right_eq]
    simp only [mul_assoc,G,B,j,mul_inv_cancel_left]
  rw [Rotor.hook,c.fan.left_eq,c.fan.right_eq,c.fan.rotor_gap,c.fan.rotor_page,
      ← mul_smul,mul_assoc,mul_assoc,← g.gun_eq c.cut.left.load,mul_smul]
  have s0 := (F.lamp_skid c.mid.ready.good n).slip c.right.load c.jump.load
  have a := ((s0.mono (w:=2) (by xtrop)).symm.fog.smul (B.shift y (-h))).smul ((T r)⁻¹)
  rw [← mul_smul (B.shift y (-h)),← mul_smul (B.shift y (-h)),← e] at a
  replace e : (T r)⁻¹ • (G r * R) • Y = M r • R • Y := by
    unfold G T; rw [g.gun_eq c.right.load,mul_smul,mul_smul,inv_smul_smul]
  rw [e] at a
  exact a


lemma short [Keeps z] (port : F.PortEnd) (n : NS q) (hs : ∀ i, h i * Pas.tick ≺ hsqrt s.a) :
    Fog 2 (R • Y) Y := by
  have a := ((c.roll_hit n).symm.trans (c.short_hit port n hs)).smul (M c.fan.right)⁻¹
  rwa [inv_smul_smul,inv_smul_smul] at a

lemma floats [Keeps z] (pas : F.PAS) (n : NS q) (a : Breeze F s x)
    (win : Fog 2 (R • Y) (puff F s x • Y))
    {k : Steps z} (t : Rig F s k) :
    Floats z s (tack F s q k x) := by
  have g := c.mid.ready
  apply Floats.retack _ g n c.right t a
  apply c.cut.fly.handoff F.torch (floats_zero g n c.cut.left) (floats_zero g n c.right)
      (tack_still F g n _ _)
  · rw [tack_zero F g.good]
    exact (win.symm.smul _).trans (c.roll_hit n).symm
  · exact tack_bound pas g.2.1 n n (.zero F g.good) a _
