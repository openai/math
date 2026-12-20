/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Stock
public import OAI.NumberTheory.RankCircuits.Pas.Align

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {x : Paint z.Spect}
  {m : ℕˢ} {y : HP z.Spect (HFin m)} {b : Bit z.Spect} {h : Steps z}


namespace Stock

variable [Keeps z]
variable (p : Stock F s y b) (port : F.PortEnd) (n : NS q)
include p port n

local notation "Y" => F.lamp s q

lemma far_short {i : ℤˢ} (small : i * Pas.tick ≺ hsqrt s.a) (far : (m : ℝˢ) ≤ |(i : ℝˢ)|) :
    Fog 2 (F.torch.roll s y (iconst _ i) • Y) Y := by
  have f {A} (x : HP z.Spect A) : hpFree x (iconst _ i) := by standardize; intro; intros; rfl
  have g : Cast F s y b (iconst _ i) :=
    ⟨p,f _,f _,f _,fun _ => by rw [iconst_apply]; xtrop only [small],
      fun _ => by rw [iconst_apply]; exact far⟩
  exact g.short port n (fun _ => by rw [iconst_apply]; exact small)

lemma far_by_pair (i : ℤˢ) (nn : 0 ≤ i) (lt : i < volLong) :
    Fog 2 (F.torch.roll s y (iconst _ i) • Y) Y := by
  have pp : 0 ≤ (i : ℝˢ) := by exact_mod_cast nn
  have l : (i : ℝˢ) < volLong := by exact_mod_cast lt
  let k : ℤˢ := m
  have e : (k : ℝˢ) = m := by unfold k; push_cast; rfl

  have a : k * Pas.tick ≺ hsqrt s.a := p.mid.short (by xtrop only [p.mid.below,e])
  have a' : ((i+k : ℤˢ) : ℝˢ) * Pas.tick ≺ hsqrt s.a :=
    p.mid.short (by push_cast; xtrop only [e,pp,l,p.mid.below])
  have hk := p.far_short port n a (by rw [e]; exact le_abs_self _)
  have hi := p.far_short port n a' (by push_cast; rw [e]; cash only [pp])
  have m := p.mid.short (i:=(i : ℝˢ)) (by xtrop only [pp,l])
  have e := (F.lamp_skid p.mid.ready.good n).add
    (.const p.mid.vol y (p.mid.load (i:=i) (by xtrop only [m])))
    (.const p.mid.vol y (p.mid.load (i:=k) (by xtrop only [a])))
  rw [mul_smul, show iconst z.Spect i + iconst _ k = iconst _ (i+k) by standardize; rfl] at e
  exact (hk.symm.smul _).trans (((e.mono (by xtrop)).fog).trans hi)

lemma match_scalar {i : ℤˢ} (l : (i : ℝˢ) ≼ₐ[pasFuel] pencilWidth) :
    Fog 2 (F.torch.roll s y (iconst _ i) • Y) (F.torch.roll s F.air.home (iconst _ i) • Y) := by
  have d := F.lamp_skid p.mid.ready.good n
  exact d.tuned.align d.toLinen (by xtrop) p.yorth.symm vol_volLong p.mid.below
    (p.far_by_pair port n) l


omit port n [Keeps z] in
lemma margins (i) :
    let u := margin (hpPair F.air.home y p.yorth) i
    hpOrth F.air.home u ∧ hpOrth y u := by
  have o := margin_orth (hpPair F.air.home y p.yorth) i
  have a := o.sub_left hpFst
  have b := o.sub_left hpSnd
  have u : hpSub (hpPair F.air.home y p.yorth) hpFst = F.air.home := by
    standardize; apply Port.pair_sub_fst
  have v : hpSub (hpPair F.air.home y p.yorth) hpSnd = y := by
    standardize; apply Port.pair_sub_snd
  rw [u] at a; rw [v] at b
  exact ⟨a,b⟩

lemma match_roll (l : Pas.Ready F.air.home h) (l' : Pas.Ready y h) :
    Fog 2 (F.torch.roll s y h • Y) (F.torch.roll s F.air.home h • Y) := by
  inhabit z.Spect.El
  have o := p.margins default
  have u := lamp_ramp F p.mid.ready.good n (margin (hpPair F.air.home y p.yorth) default)
  have g := (F.torch.trio (live p.mid.ready.good)).gun
  apply (u.smul (g.route_move l' o.2)).fog (u.smul (g.route_move l o.1)) (by xtrop)
  have f : hpFree (hpPair F.air.home y p.yorth) h := by
    have a := l.free; have b := l'.free
    standardize with a b; exact a.pair b _
  intro i
  rw [f.margin_at]
  exact p.match_scalar port n (l.loads _)


end Stock

@[internal] def dodge {S : NSA.Obj.{0}} (m : ℕˢ) (k : Shift S) : Shift S :=
  ★(fun i => if k i < 0 then k i - m else k i + m)

omit [PlaceAPI] in
lemma dodge_free {S A : NSA.Obj.{0}} {p : HP S A} {f : Paint S} (h : hpFree p f) :
    hpFree p (dodge m (tickMany f)) := by
  standardize with h
  intro i a; simp [h _ _]

omit [PlaceAPI] in
lemma dodge_step {S : NSA.Obj.{0}} (m) (k : Shift S) (i) :
    |(dodge m k i : ℝˢ) - k i| ≤ m ∧ (m : ℝˢ) ≤ |(dodge m k i : ℝˢ)| := by
  standardize
  dsimp
  have p : 0 ≤ (m : ℝ) := by positivity
  split
  · next h =>
      have e : (k i : ℝ) < 0 := by exact_mod_cast h
      push_cast; constructor
      · rw [abs_le]; constructor <;> linarith
      · rw [le_abs]; right; linarith
  · next h =>
      have e : 0 ≤ (k i : ℝ) := by exact_mod_cast not_lt.mp h
      push_cast; constructor
      · rw [abs_le]; constructor <;> linarith
      · rw [le_abs]; left; linarith

namespace Stock

variable (p : Stock F s y b)
include p

lemma cast_dodge (a : Breeze F s x) (u : hpFree y x) (v : hpFree b x) :
    Cast F s y b (dodge m (tickMany x)) where
  toStock := p
  free := dodge_free a.free
  yfree := dodge_free u
  bfree := dodge_free v
  far i := (dodge_step ..).2
  small i := by
    have e := p.mid.short (i:=(m : ℝˢ)) (by xtrop only [p.mid.below])
    have t := (dodge_step m (tickMany x) i).1
    rw [tickMany_apply] at t
    trop only [e,t,a.small i,a.good]


lemma floats [Keeps z] (pas : F.PAS) (port : F.PortEnd) (n : NS q)
    {k} (t : Rig F s k) (a : Breeze F s x)
    (u : hpFree y x) (v : hpFree b x) :
    Floats z s (tack F s q k x) := by
  have c := p.cast_dodge a u v
  have l : Pas.Ready F.air.home _ := ⟨vol_volLong,c.ready.loads,c.free⟩
  apply c.floats pas n a _ t
  apply (p.match_roll port n l c.ready).trans
  have e := (F.lamp_skid a.good n).near l a.ready fun i => by
    xtrop only [(dodge_step m (tickMany x) i).1,p.mid.below]
  exact (e.mono (by xtrop)).fog

end Stock

/-- Freeness off the mix port suffices for reaching any limited tack. -/
lemma fair [Keeps z] (pas : F.PAS) (port : F.PortEnd) (r : Ready s) (n : NS q)
    {k} (t : Rig F s k) (a : Breeze F s x)
    (mix : ∀ {A} {u : HP z.Spect A}, hpOrth F.air.mix u → hpFree u x) :
    Floats z s (tack F s q k x) := by
  obtain ⟨m,h⟩ := r.mid
  have p : Stock F s (F.air.wing (std 4) h.cabin) F.air.probe :=
    ⟨h,F.air.orth_wing (by standardize; decide), (F.air.orth_probe_wing ..).symm,
      F.air.orth_probe_wing ..⟩
  exact p.floats pas port n t a (mix (F.air.orth_mix_wing ..)) (mix F.air.orth_mix_probe)
