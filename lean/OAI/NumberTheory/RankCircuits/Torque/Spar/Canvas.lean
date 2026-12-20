/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Hose

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Spool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag}

lemma mist_iff : Mist 2 X Y ↔ Blur X Y := by constructor <;> intro h <;> xtrop only [h]

lemma ramp_blur {A : NSA.Obj.{0}} [HIdx A] [Testable A] [Nonempty A] {b : Board A V}
    {u v : A → V.Flag} (f : Ramp b X u) (g : Ramp b Y v)
    (h : ∀ i, Blur (u i) (v i)) : Blur X Y :=
  mist_iff.mp (f.mist g (by xtrop) fun i => mist_iff.mpr (h i))

end


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}


namespace Shot

variable {p : HPrime}
local notation "Y" => lens z s p (F.lamp s q)

lemma focus_puff (j : Shot z s p) (b : Breeze F s x) (X) :
    lens z s p (puff F s x • X) =
      j.deck.swing F.torch F.air.home x • lens z s p X :=
  b.caravan.engrave j.land _ X

lemma focus_gun (j : Shot z s p) (b : Rig F s l) (X) :
    lens z s p (F.torch.gun s l • X) =
      j.deck.gun F.torch l • lens z s p X :=
  (Caravan.gun F.torch b.load).engrave j.land _ X

/-- scalar shutter. -/
def Open (F : Cab z) (q : HParam) (s : Slot) (p : HPrime) :=
  ∀ (x : ℝˢ) (l : ℤˢ), x ≼ hsqrt s.a → (p.nat : ℤˢ) ∣ l →
    (l/shearBase-x) ≺ hsqrt s.a →
    Blur (lens z s p (F.move s x q))
      (lens z s p (F.torch.gun s (iconst _ l) • F.lamp s q))


lemma flap (j : Shot z s p) (o : Open F q s p) (n : NS q) (b : Breeze F s x) (a : Rig F s l)
    (d : ∀ i, (p.nat : ℤˢ) ∣ l i) (t : ∀ i, (l i/shearBase - x i) ≺ hsqrt s.a) :
    Blur (j.deck.swing F.torch F.air.home x • Y) (j.deck.gun F.torch l • Y) := by
  inhabit z.Spect.El
  have u : Linen j.deck.helm Y := (j.hold.skid F n).toLinen
  have v := u.ramp_port (margin F.air.home default)
  have g := (j.deck.trio F.torch).gun
  apply ramp_blur (v.smul (g.route_glide b.ready (margin_orth ..))) (v.smul (g.route_port a.load _))
  intro i
  rw [b.free.margin_at i,a.free.margin_at i]
  let c := Margin.val i
  rw [← j.focus_gun (Rig.const F a.good (a.small c)),
      ← j.focus_puff (Breeze.const F b.good (b.small c))]
  exact o _ _ (b.small c) (d c) (t c)


lemma rigged (j : Shot z s p) (o : Open F q s p)
    (n : NS q) (a : Rig F s k) (b : Breeze F s x)
    (h : Agree s k x w) (f : hpFree F.air.home w) :
    Blur (lens z s p (tack F s q k x))
      (j.grip F.torch k (spool k w p) • Y) := by
  have r := h.rig j a b f
  have e := j.flap o n b r (fun i => by rw [Arr.sub_apply]; exact (spool_bound k w p i).1)
    (fun i => by rw [Arr.sub_apply]; push_cast; exact h.turn j i)
  have m : lens z s p (tack F s q k x) =
      j.deck.mast F.torch k • lens z s p (puff F s x • F.lamp s q) :=
    (Caravan.mast F.torch a.load).engrave j.land _ _
  rw [m,j.focus_puff b]
  apply (e.act _).trans
  rw [grip,mul_smul]
  have skid : Skid _ j.deck.helm (j.deck.gun F.torch) Y := j.hold.skid F n
  have h := skid.slip a.load r.load
  rw [add_sub_cancel] at h
  have u := (j.deck.trio F.torch).gun_eq a.load
  rw [u,mul_smul,mul_smul] at h
  replace h := (mist_iff.mp (h.mono (by xtrop))).act ((j.deck.yaw F.torch k)⁻¹)
  rw [inv_smul_smul] at h
  exact h

end Shot

lemma tack_cargo {m} {D : Rotor z.Spect m}
    (port : F.PortEnd)
    (r : Ready s)
    (n : NS q) (a : Rig F s D.k) (b : Breeze F s x)
    (h : Agree s D.k x w) (f : hpFree F.air.home w)
    (zipped : Floats z s (tack F s q D.k x)) (o) :
    Cargo F.torch s D o (spool D.k w) (tack F s q D.k x) := by
  obtain ⟨S,pool,g⟩ := port s r.good r.2.1 q n
  apply Cargo.lamp q n F zipped pool
  intro p m j
  have a' : pencilWidth = (z.main.n : ℝˢ) := rfl
  have u : Shot.Open F q s p :=
    g p m _ (by trop only [a',r.1,j.rounds.2,j.large]) j.hold.2.2.2
  exact j.rigged u n a b h f
