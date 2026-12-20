/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Wash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

open scoped HX.Sizes

variable [PlaceAPI]
variable {z : Archive} {s : Slot}
variable {m : ℕˢ} {D : Rotor z.Spect m}

structure Fly (z : Archive) (s : Slot) (D : Rotor z.Spect m) : Prop
    extends Rated z s D where
  step : D.a ≺ 1
  slim : D.θ ≺ 1

namespace Fly

omit [PlaceAPI]

variable (f : Fly z s D)
include f

lemma wire : (z.helm s).Covers LoadsMat := z.wire f.ready.live

lemma sorted (i) :
    Blur ((D.sorted z s (first _ i)).wash D.a) ((z.helm s).band D.plug i).flag := by
  apply Blur.rinsed f.valid.a_pos.le f.valid.a f.step _ (Sub.flag_within _)
  have st : Stacks (z.main.G.res (Q 1000000)) (z.helm s) :=
    ⟨by unfold PackLog; rtrop only [z.spect_mod], f.wire.slim⟩
  have t := f.valid.faint st (f.ready.mass z) (by trop) f.slim i
  rw [f.valid.sorted_eq]
  have u : Blur ((z.main.rampX s).scale D.a f.valid.ma) 0 := by
    rw [Blur,Flag.nd_zero]
    have b := z.main.rampX_box (s:=s)
    have c := b.scale D.a f.valid.ma
    have k := (c.unitPt (by trop [f.step])).norm_sq
    rtrop [f.step, f.ready.mass z]
  simpa using u.add t

variable (T : Torch z)

def packet := f.wire.send D.plug ((D.gate T s).wash D.a)

lemma within : (f.packet T).Within 0 1 :=
  f.wire.send_within D.plug (Flag.wash_within f.valid.a_pos.le f.valid.a
    (f.valid.gate_box f.ready.live T))

lemma flies : Blur (f.packet T) (D.hook T s).graph.flag := by
  have h := f.sorted false
  rw [first_false] at h
  rw [packet, ← D.lift_sorted, ← f.valid.sling T f.ready.live f.size,
    Blur, f.wire.send_nd (f.ready.mass z)]
  rw [Flag.wash, ← Iso.move_scale, ← Iso.move_shift,Iso.nd_move]
  exact h

end Fly

namespace Fly

variable [Keeps z]
variable (f : Fly z s D) {T : Torch z}
include f

lemma quota (i) {X Y : (z.main.X s).Flag} {reel : HPrime → Shift z.Spect}
    (per : ∀ p, Shot z s p → D.Periodic p (reel p))
    (x : Cargo T s D (first _ i) reel X) (y : Cargo T s D (first _ i) reel Y)
    (d : X.nd Y ≼ 1)
    {A B} (a : Blur A (f.wire.send D.plug X)) (b : Blur B (f.wire.send D.plug Y)) :
    let H := (D.hook T s).graph.flag
    let L := f.wire.send D.plug ((z.helm s).band D.plug i).flag
    A.npair H - B.npair H =ₐ[2] A.npair L - B.npair L := by
  intro H L
  have v := f.ready.mass z
  have c : (f.wire.send D.plug X).nd (f.wire.send D.plug Y) ≼ 1 := by
    rw [f.wire.send_nd v]; exact d
  have q := (f.flies T).symm.change_gate c
  rw [packet, f.wire.send_np v, f.wire.send_np v] at q
  have q := q.trans ((Flag.match_wash
    (f.toRated.quota (D.first_free i) per x y d) D.a).trans ((f.sorted i).change_gate d))

  have n {Z} (g : Flag.Within (V:=z.main.X s ×ₕ z.main.X s) Z 0 1) : Z.nnorm ≼ 1 := by
    have t : Z.box 1 := g.mono (by norm_num) le_rfl
    rtrop only [(t.unitPt z.main.G.mod_one).norm_sq,(Obj.mass_unitView_le (z.main.X s ×ₕ z.main.X s))]
  have nh : H.nnorm ≼ 1 := n (Sub.flag_within _)
  have nl : L.nnorm ≼ 1 := n (f.wire.send_within _ (Sub.flag_within _))
  have sub {a b c d : z.main.G.R} (p : a =ₐ[2] b) (q : c =ₐ[2] d) : a-c =ₐ[2] b-d := by
    xtrop only [p,q]
  refine (sub (a.pair nh) (b.pair nh)).trans (q.trans ?_)
  simpa only [L,f.wire.send_np v] using (sub (a.pair nl) (b.pair nl)).symm
