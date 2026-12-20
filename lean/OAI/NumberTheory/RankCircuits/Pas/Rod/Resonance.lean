/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Rod.Gear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

namespace Pas
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {z : G.R} {X Y : V.Flag} {s u v u' v' : V.Aut}

lemma Mist.unsmul (s : V.Aut) (h : Mist z (s • X) (s • Y)) : Mist z X Y := by
  simpa using h.smul s⁻¹

lemma Mist.join (h : Mist z (u • Y) (u' • Y)) (h' : Mist z (v • Y) (v' • Y))
    (e : Commute u v') (e' : Commute u' v') :
    Mist z ((u*v) • Y) ((u'*v') • Y) := by
  rw [mul_smul]
  refine (h'.smul u).trans ?_
  rw [← mul_smul,e.eq,e'.eq,mul_smul,mul_smul]
  exact h.smul _

lemma Mist.still (h : Mist z (u • Y) Y) (h' : Mist z (v • Y) Y) :
    Mist z ((u*v) • Y) Y := by rw [mul_smul]; exact (h'.smul _).trans h

lemma Draft.still (l : Loft Y) (d : Draft s u v) (hs : Mist 2 (s • Y) Y)
    (h : Mist 2 (u • Y) Y) : Mist 2 (v • Y) Y := by
  refine ((hs.smul v).symm).trans ?_
  rw [← mul_smul]
  exact ((dust_mist l d).symm.mono (by trop)).trans (hs.still h)


end Pas

namespace Assembly.Cab
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} (F : Cab z) (K : Deck z p X)


local notation "a" => traceP z.E p
local notation "P" => (p.nat:ℤˢ)
local notation "D" => (P - a + 1)

variable (g : Gear) (j : ℤ) (i o r : Fin 12)

def trine (k : Steps z) : X.Aut :=
  F.ride K g j i (P • k) *
    F.ride K g (j+1) o ((-a) • k) *
    F.ride K g (j+2) r k

private def crowns (k : Steps z) : X.Aut :=
  F.cog K g j i (P • k) *
    F.cog K g (j+1) o ((-a) • k) *
    F.cog K g (j+2) r k

local notation "T" => F.torch

private def hymn (k : Steps z) : X.Aut :=
  crowns F K g j i o r k *
    K.play T (playback T p (hpGet F.air.tank) (g.stride • k))

lemma trine_direct (k) :
    F.trine K .direct j i o r k = K.play T (triple T p (std j) k) := by
  rw [trine,K.play_triple,ride,ride,ride,std_add,std_add]

  rw [show std (1:ℤ) = 1 by standardize; rfl,
    show std (2:ℤ) = 2 by standardize; rfl]

structure Voices (i o r : Fin 12) : Prop where
  hi : i < 8
  ho : o < 8
  hr : r < 8
  io : i ≠ o
  ir : i ≠ r
  opr : o ≠ r

variable {F g i o r} {k : Steps z}
variable (hp : ((p.nat:ℤˢ):ℝˢ) ≼ₐ[pasFuel] 1) (ha : ((-traceP z.E p:ℤˢ):ℝˢ) ≼ₐ[pasFuel] 1)
  (h : Voices i o r)
include hp ha h

private lemma trine_fact (m : F.Ribbon g k) :
    F.trine K g j i o r k =
      crowns F K g j i o r k * F.trine K .direct j i o r (g.stride • k) := by
  have mp := m.smul hp
  have ma := m.smul ha
  have s (d : ℤˢ) : d • (g.stride • k) = g.stride • (d • k) := by
    exact smul_comm ..
  rw [trine, ← mp.cog_mul K j h.hi, ← ma.cog_mul K (j+1) h.ho, ← m.cog_mul K (j+2) h.hr,
    trine,ride,ride,ride,s,s (-a)]
  rw [(ma.cross K mp (j+1) h.ho j).symm.mul_mul_mul_comm,
    ((m.cross K mp (j+2) h.hr j).mul_right (m.cross K ma (j+2) h.hr (j+1))).symm.mul_mul_mul_comm]

  rfl

namespace Boiler
variable {K} (B : Boiler F K)
local notation "Y" => B.steam
local notation "siren" => F.trine K g j i o r
local notation "song" => F.hymn K g j i o r

private lemma voice (m : F.Ribbon g k) :
    Mist 2 (siren k • Y) (song k • Y) := by
  rw [trine_fact K j hp ha h m, trine_direct, mul_smul, hymn, mul_smul]
  exact ((B.accompany (m.tank.smul _) m.stride (m.stride.smul hp)
    (m.stride.smul ha) _).mist.smul _).mono (by trop)

include B in
private lemma slides {b} (hb : g.Fits b) :
    Draft (K.helm.shift F.keys (iconst _ b))
      (song (hpNode F.keys))
      (song (hpNode F.keys + iconst _ b)) := by
  apply Draft.mul _ (B.draft_playback (F.air.orth_tank_wing _ _).symm.get g.stride hb.raw)
  apply Draft.mul ((draft_cog K F g j h.hi hb hp).mul (draft_cog K F g (j+1) h.ho hb ha))
  simpa only [one_smul] using draft_cog K F g (j+2) h.hr hb (d:=1) (by push_cast; trop)


local notation "N" => hpNode F.keys
local notation "M" => F.ride K g

/-- Three tones sampled at a small node grid suffice for relation at any step. -/
lemma extrap
    (u : Mist 2 (M j i (P • N) • Y) Y)
    (v : Mist 2 (M (j+1) o ((-a) • N) • Y) Y)
    (w : Mist 2 (M (j+2) r N • Y) Y)
    {b} (hb : g.Fits b) :
    Mist 2 (siren (iconst _ b) • Y) Y := by
  let d := iconst z.Spect b
  have n : F.Ribbon g N := .node
  have s : F.Ribbon g d := .const hb
  have t := n.add s
  have node : Mist 2 (siren N • Y) Y := (u.still v).still w
  have atPlus : Mist 2 (siren (N+d) • Y) Y :=
    (B.voice j hp ha h t).trans
      ((B.slides j hp ha h hb).still B.loft
        ((B.linen.shift vol_volExtra (.const hb.raw) (.const ..)).mono (by trop))
        ((B.voice j hp ha h n).symm.trans node))
  refine (Mist.trans ?_ atPlus)
  have g₀ {k l e f} (kR : F.Ribbon g k) (lR : F.Ribbon g l) (hf : f < 8)
      (z : Mist 2 (M e f k • Y) Y) :
      Mist 2 (M e f l • Y) (M e f (k+l) • Y) := by
    rw [add_comm k]
    refine Mist.trans ?_ (B.ride_add lR kR e hf)
    rw [mul_smul]
    exact z.symm.smul _

  have u' := g₀ (n.smul hp) (s.smul hp) h.hi u
  have v' := g₀ (n.smul ha) (s.smul ha) h.ho v
  rw [← smul_add] at u' v'
  exact (u'.join v'
      ((s.smul hp).ride_comm K (t.smul ha) h.hi h.ho (.inr h.io))
      ((t.smul hp).ride_comm K (t.smul ha) h.hi h.ho (.inr h.io))).join
    (g₀ n s h.hr w)
    (((s.smul hp).ride_comm K t h.hi h.hr (.inr h.ir)).mul_left
      ((s.smul ha).ride_comm K t h.ho h.hr (.inr h.opr)))
    (((t.smul hp).ride_comm K t h.hi h.hr (.inr h.ir)).mul_left
      ((t.smul ha).ride_comm K t h.ho h.hr (.inr h.opr)))
