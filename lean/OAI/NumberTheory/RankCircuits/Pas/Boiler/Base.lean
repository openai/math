/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Motion.Cruise
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Caravan

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Assembly.Cab
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
set_option synthInstance.maxSize 4096

variable [PlaceAPI] {z : Archive} {p : HPrime} {X : z.main.H.Obj}


/-- Root specialization dossier. -/
structure Boiler (F : Cab z) (K : Deck z p X) where
  s : Slot
  d : Landing z s p .canon
  good : s.Good gS
  e : ℕˢ
  limit : e ≤ volLong
  depth : K.depth e = 0
  logp : p.log ≼ₐ[Q 20000000] 1
  fare : 1 ≼ₐ[Q 20000000] z.main.fare p e
  size : z.main.G.res (z.main.fare p e * s.nu) ≼ X.dim
  f : z.main.Y s p .canon ⟶ₕ X
  surj : f.Surjective
  link : d.deck.Link K f
  q : HParam
  ns : NS q
  mult : ℝˢ
  bound : mult ≼ₐ[Q 1000] 1

namespace Boiler
variable {F : Cab z} {K : Deck z p X} (B : Boiler F K)

lemma mod : z.main.G.Mod B.mult := by trop only [B.bound]

def heat (Y : (z.main.X B.s).Flag) : X.Flag :=
  (B.surj.push (z.main.dyHome B.s p .canon Y)).scale B.mult B.mod

def steam : X.Flag := B.heat (F.lamp B.s B.q)

lemma heat_caravan {u w} (h : Caravan u w) (Y) :
    B.heat (u B.s • Y) = w _ _ K • B.heat Y := by
  rw [heat,(h.taxi B.d).dy,(h.across B.link).push,heat,Flag.smul_eq,Flag.smul_eq,Iso.move_scale]

attribute [local trop_trigger hintCast] hintCast_hnatCast

lemma vaulted : z.main.Vaulted pin B.s p B.e := by
  have he : (B.e:ℝˢ) ≤ volLong := by exact_mod_cast B.limit
  exact ⟨⟨by trop only, by trop only [B.good], B.d.prime, by trop only [B.logp],
    by trop only [B.logp,he]⟩, by trop only [B.good], by trop only [B.fare]⟩


lemma ratio :
    (z.main.vault B.s p B.e).volumeUnit ≼ X.dim := by
  have h := B.vaulted.volume
  rw [← Scale.res_mul (by trop only [B.vaulted]) (by trop only [B.good])] at h
  trop only [B.size,h,B.vaulted.volume_large]

include B
lemma large : 1 ≼ₐ[z.main.G.res pin.v] X.dim := by
  trop only [B.ratio,B.vaulted.volume_large]

lemma volume : X.volumeUnit = X.dim := by
  apply volumeUnit_eq
  rtrop only [B.large,X.dim_nonneg]


private lemma fac :
    ∃ g, Hom.comp g (z.main.vl B.s p B.e) = B.f := by
  have k : (z.main.powY B.s p .canon B.e).range ≤ B.f.ker := by
    rw [HX.Obj.Sub.le_iff, ← B.d.depth]
    intro x hx
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
    rw [Hom.mem_ker, ← Hom.comp_apply, B.link.depth, B.depth]
    simp
  exact ⟨B.f.desc _ k,by ext x; rw [Hom.comp_apply]; exact B.f.desc_proj _ k x⟩


local notation "brew" => fun Y => B.surj.push (z.main.dyHome B.s p Mode.canon Y)
local notation "vat" => z.main.engrave B.s p B.e

lemma brew_d₁ (Y Z) : (brew Y).d₁ (brew Z) ≤ (vat Y).d₁ (vat Z) := by
  obtain ⟨g,r⟩ := B.fac
  suffices h : ∀ Y Z, (brew Y).over (brew Z) ≤ (vat Y).over (vat Z) from add_le_add (h ..) (h ..)
  intro Y Z
  unfold Station.engrave
  layer t
  simp only [Hom.Surjective.cut_push]
  rw [← r,Hom.image_comp,Hom.image_comp]
  exact g.leak_image_le _ _


local notation "δ" => z.main.G.res (Q 1600)

private lemma heat_d₁ {Y Z} (h : (vat Y).nd₁ (vat Z) ≺ₐ[δ] 1) :
    (B.heat Y).nd₁ (B.heat Z) ≺ₐ[δ] 1 := by
  rw [Flag.nd₁_eq] at h
  rw [Flag.nd₁_eq,B.volume,heat,heat,Flag.d₁_scale]
  have r : z.main.G.res B.mult ≼ₐ[δ] 1 := by rtrop only [B.bound]
  trop only [h,r,B.ratio,B.brew_d₁ Y Z,(brew Y).d₁_nonneg (brew Z), (z.main.vault B.s p B.e).volumeUnit_pos]


lemma box_brew : (brew (F.lamp B.s B.q)).box amplitude := by
  unfold Station.dyHome Curve.Bundle.dy
  dsimp only
  rw [dite_eq_left (show p ∈ z.main.roof.primes from B.d.prime)]
  exact ((F.lamp_box B.s B.ns).map _).map B.surj.cutMap

lemma loft : Loft B.steam :=
  ⟨by trop, B.volume, (B.box_brew.scale B.mult B.mod).mono (by trop only [B.bound])⟩


lemma lift_mist {u v w t} (h : Caravan u w) (k : Caravan v t)
    (m : Mist δ (u B.s • F.lamp B.s B.q) (v B.s • F.lamp B.s B.q)) :
    Mist δ (w _ _ K • B.steam) (t _ _ K • B.steam) := by
  apply Mist.of_d₁ (by trop) (by trop) (B.loft.move _) (B.loft.move _)
  rw [steam,← B.heat_caravan h,← B.heat_caravan k]
  apply B.heat_d₁
  let Y := u B.s • F.lamp B.s B.q
  let Z := v B.s • F.lamp B.s B.q
  have s := F.lamp_stable (s:=B.s) (by trop only [B.good]) B.ns
  have y := s.move B.d.slot (by trop) (h.neat B.s)
  have z' := s.move B.d.slot (by trop) (k.neat B.s)
  have t := (B.vaulted.contract y z').nd₁ (B.vaulted.contract z' y)
  have l : Y.nd₁ Z ≺ₐ[δ] 1 := by
    change Mist δ Y Z at m
    unfold Flag.nd₁
    trop only [m, Y.unitPt.d₁_le_d Z.unitPt, (z.main.X B.s).mass_unitView_le,
      Scale.R.sqrt_props (z.main.X B.s).unitView.mass]
  unfold Flag.nd₁ at l t ⊢
  unfold Station.band Scale.res' at t
  unfold Y Z at l
  rtrop only [l,t]


lemma lift_bye {u : (z.main.X B.s).End} {v : (z.main.Y B.s p .canon).End} {w : X.End}
    (spec : (z.main.home B.s .canon).Spec (z.main.home B.s .canon) p u v)
    (link : B.f.comp v = w.comp B.f)
    (h : ∀ t, u.image ((F.lamp B.s B.q).cut t) ⊆ₐ[pin] (F.lamp B.s B.q).cut t) :
    Bye B.steam w := by
  obtain ⟨g,r⟩ := B.fac
  have key (t) : w.image ((brew (F.lamp B.s B.q)).cut t)
      ⊆ₐ[pin] (brew (F.lamp B.s B.q)).cut t := by
    rw [Hom.Surjective.cut_push,z.main.cut_dyHome _ B.d.prime,← Hom.image_comp,
      ← link,Hom.image_comp]
    refine LeAt.trans (.of_le (B.f.image_mono (spec.red_image _))) ?_
    rw [← r,Hom.image_comp,Hom.image_comp]
    rw [Hom.image_leAt]
    exact LeAt.trans (B.vaulted.room.inclusion (h t)) (.of_le (g.gc.le_u_l _))
  have unscaled : Bye (brew (F.lamp B.s B.q)) w :=
    Bye.of_cut ⟨by trop, B.volume, B.box_brew.mono (by trop)⟩ _
      (fun t => by rw [B.volume]; rtrop only [B.large,(key t).tiny])
  unfold Bye at *
  rw [unit_leak] at unscaled
  rw [unit_leak,steam,heat,Flag.leak_scale,mul_div_assoc]
  rtrop only [B.bound,unscaled]


lemma linen : Linen K.helm B.steam where
  toLoft := B.loft
  fueled := K.fueled
  log := by unfold PackLog; rtrop only [z.spect_mod]
  seat P h :=
    B.lift_bye (B.d.spec_seat h) (B.link.seat P)
      ((F.dawn_ret B.ns).seatY (by trop only [B.good]) h)


lemma slip : Slip δ (K.mast F.torch) B.steam := by
  intro k l hk hl
  have m := B.lift_mist
    ((Caravan.mast F.torch hk).mul (Caravan.mast F.torch hl))
    (Caravan.mast F.torch (hk.add hl)) (F.lamp_slip B.good B.ns hk hl)
  exact m


lemma skid : Skid δ K.helm (K.gun F.torch) B.steam :=
  (K.trio F.torch).skid B.linen (by rtrop) B.slip

lemma skid_tag (j) :
    Skid δ K.helm ((K.retag j).gun F.torch) B.steam := by
  have h := (K.retag j).trio F.torch
  rw [K.retag_helm,K.retag_mast] at h
  exact h.skid B.linen (by rtrop) B.slip

end Boiler
