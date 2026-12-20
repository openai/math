module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Function NumberField Filter Topology

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}

structure Stop (b : Emb K) (S : Finset Nat.Primes) where
  q : Nat.Primes
  τ : GQ
  off : q ∉ S
  route : τ⁻¹ * fr q * τ ∈ b.den

namespace Stop
variable {b : Emb K}

def f (x : Stop b S) : b.den := ⟨_,x.route⟩
def v (x : Stop b S) : V K := post x.q (x.τ • b)
def pen (x : Stop b S) : D K := x.v.atom

lemma prime (x : Stop b S) : x.v.p = x.q := post_p ..

lemma away (x : Stop b S) : Away (over K S) x.pen :=
  Away.atom (by rw [mem_over,x.prime]; exact x.off)

omit [NumberField K] in
lemma mem (x : Stop b S) : fr x.q ∈ (x.τ • b).den :=
  (b.den_smul ..).mpr x.route

lemma degree (sky : ClearSky K S) (x : Stop b S) : x.v.f = 1 :=
  ((sky _ x.off).fixed _).mp x.mem

lemma hue (sky : ClearSky K S) (x : Stop b S) (χ : Hum K) :
    χ.tint x.pen = χ.val b x.f.val := by
  rw [pen,χ.atom,χ.ping_eq (v := x.v) (sky _ x.off) _ rfl,degree sky,pow_one,χ.move _ x.mem]
  rfl

variable [IsTotallyComplex K]

lemma make {A : Type} [AddCommGroup A] {r : D K →+ A}
    (b : Emb K) (sky : ClearSky K S) (h : Smooth (over K S) r)
    {J} (hj : Away (over K S) J) :
    ∃ x : Stop b S, r x.pen = r J := by
  obtain ⟨w,⟨d,e⟩,off⟩ := ((h.find hj).and_eventually
    (V.p_cofinite.eventually (fresh S))).exists
  obtain ⟨c,ec⟩ := send (v := w) rfl
  obtain ⟨τ,rfl⟩ := b.trans c
  exact ⟨⟨w.p,τ,off,(b.den_smul ..).mp (((sky _ off).fixed _).mpr
    (by rw [ec,d]))⟩,show r (post w.p (τ • b)).atom = _ by rwa [ec]⟩

lemma triangle [Ells] (sky : ClearSky K S) (ne : S.Nonempty)
    {C : Type} [CommGroup C] [Finite C] (α : b.den →* C)
    (lc : ∀ᶠ g in 𝓝 (1:GQ), ∀ h, α ⟨g,h⟩ = 1)
    (unram : ∀ p ∉ S, ∀ g ∈ inertia p, ∀ t : GQ, ∀ h, α ⟨t⁻¹*loc p g*t,h⟩ = 1)
    (x y z : Stop b S) (e : α y.f = α z.f)
    {A : Type} [AddCommGroup A] {r : D K →+ A} (hr : Smooth (over K S) r) :
    ∃ w : Stop b S, α w.f = α x.f ∧
      r w.pen = r x.pen + r y.pen - r z.pen := by
  have hum (ν : Additive C →+ Phase) : ∃ t : Tint K, Smooth (over K S) t ∧
      ∀ w : Stop b S, t w.pen = ν (.ofMul (α w.f)) := by
    let c (g : GQ) := if h : g ∈ b.den then ν (.ofMul (α ⟨g,h⟩)) else 0
    obtain ⟨χ,s⟩ := Hum.extend b c (by
      intro g hg h hh
      dsimp only [c]
      rw [dite_eq_left hg,dite_eq_left hh,dite_eq_left (b.den.mul_mem hg hh),
        show (⟨g*h,_⟩ : b.den) = ⟨g,hg⟩*⟨h,hh⟩ from rfl,map_mul]
      exact map_add ν _ _) (lc.mono fun g e h ↦ by simp [c,h,e])
    have good : χ.On S := by
      intro p m g hg a
      obtain ⟨t,rfl⟩ := b.trans a
      have u := (b.glass_iff _).mp (sky _ m) _ hg t
      rw [χ.hush_smul]
      exact ⟨u,by rw [s _ u]; simp [c,u,unram p m _ hg t]⟩
    refine ⟨χ.tint,(Ells.law ne good).smooth.post χ.tones.subtype,fun w ↦ ?_⟩
    rw [hue sky,s _ w.f.prop]; exact dite_eq_left w.f.prop
  choose t h ht using hum
  have mix : Smooth (over K S) (AddMonoidHom.pi t) := by
    choose n hn using h
    let _ := Fintype.ofFinite (Additive C →+ Phase)
    exact ⟨Finset.univ.sup n,fun x hx ↦ funext fun ν ↦
      hn ν x (hx.mono (deep_mono le_rfl (Finset.le_sup (Finset.mem_univ ν))))⟩
  obtain ⟨w,hw⟩ := make b sky (hr.prod mix) ((x.away.add y.away).sub z.away)
  rw [map_sub,map_add] at hw
  refine ⟨w,?_,congrArg Prod.fst hw⟩
  change Additive.ofMul (α w.f) = Additive.ofMul (α x.f)
  refine sub_eq_zero.mp (tone_separate fun ν ↦ ?_)
  rw [map_sub,sub_eq_zero]
  have e' : t ν w.pen = t ν x.pen + t ν y.pen - t ν z.pen :=
    congrFun (congrArg Prod.snd hw) ν
  rwa [ht,ht,ht,ht,e,add_sub_cancel_right] at e'

omit [IsTotallyComplex K]
variable {F : Type} [Field F] [NumberField F]

def below (x : Stop b S) (i : F →+* K) : Stop (b.comp i) S :=
  ⟨x.q,x.τ,x.off,congrArg (fun c : Emb K ↦ c.comp i) x.route⟩

lemma below_v (x : Stop b S) (i : F →+* K) : x.v.below i = (x.below i).v :=
  below_post ..

lemma lift (sky : ClearSky K S) (x : Stop b S)
    {i : F →+* K} {Q} (h : Cover i Q) :
    fly i (lay S (x.below i).pen) = tracks.sweep Q (lay S x.pen) := by
  rw [pen,← below_v]
  exact h.fly_split S (sky _ x.off) x.v x.prime
    ⟨x.v,rfl,by rw [below_v,degree sky,degree (sky.below i)]⟩
