module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Meter
public import OAI.NumberTheory.RankCircuits.XL.Seed.Nest
public import OAI.NumberTheory.RankCircuits.XL.Seed.Seal
public import OAI.NumberTheory.RankCircuits.XL.Gal.TW
public import OAI.NumberTheory.RankCircuits.XL.North.Eddy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S : Finset Nat.Primes}

structure Dispatcher (a : Gal.Anchor p) (S : Finset Nat.Primes)
    (K : Type) [Field K] [NumberField K] where
  b : Emb K
  send : GQ →* Deck K
  sends (g) : b.Sends g (send g)
  L : Spy p (Deck K)
  bar (g) : (L.R (send g)).val = a.bar.rho g
  hm : p ∈ S
  sky : ClearSky K S

lemma dispatch (hp : (p:ℕ)=3 ∨ (p:ℕ)=5) (had : a.bar.Adequate)
    (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (Dispatcher a S K) := by
  let r := a.bar.rho.toHomUnits
  have val (g) : (r g).val = a.bar.rho g := rfl
  have iff (g) : g ∈ r.ker ↔ a.bar.rho g = 1 :=
    ⟨fun e ↦ congrArg Units.val (show r g = 1 from e),fun e ↦ Units.ext e⟩
  have op : IsOpen (r.ker : Set GQ) := by
    rw [show _ = a.bar.rho ⁻¹' {1} from Set.ext iff]
    exact (isOpen_discrete _).preimage a.bar.continuous
  obtain ⟨K,f,n,b,eb⟩ := Emb.nest r.ker op
  obtain ⟨send,s⟩ := b.sender (.id GQ) (fun g ↦ b.sends_exists g (by
    rw [eb]
    intro z hz
    rw [MonoidHom.mem_ker] at hz ⊢
    rw [map_mul,map_mul,map_inv,hz,mul_one,inv_mul_cancel]))
  change ∀ g, b.Sends g (send g) at s
  have onto : Surjective send := fun t ↦
    let ⟨g,h⟩ := b.sent t; ⟨g,(s g).unique h⟩
  have ker (g) : send g = 1 ↔ g ∈ r.ker := by rw [(s _).ker,eb]
  let R := send.liftOfSurjective onto ⟨r,fun g ↦ (ker g).mp⟩
  have e (g) : R (send g) = r g := by simp [R]

  have bar (g) : (R (send g)).val = a.bar.rho g := by rw [e,val]
  have det (g) : dm (R (send g)) = cycl₁ p g := Units.ext (by
    rw [dm_val,bar,GRes.det_rho])
  refine ⟨K,f,n,⟨b,send,s,⟨R,?_,?_,?_,hp⟩,bar,hm,?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro x
    obtain ⟨g,rfl⟩ := onto x
    rw [e]; exact (ker _).mpr
  · intro u
    obtain ⟨g,-,eg⟩ := cycl₁_onto_inertia p u
    exact ⟨_,(det _).trans eg⟩
  · refine top_unique (had.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_,(det _).trans hg,bar g⟩
  · intro q h
    rw [b.glass_iff,eb]
    intro g hg u
    have eg : r (loc q g) = 1 := (iff _).mpr (hur _ h _ hg)
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,eg,mul_one,inv_mul_cancel]

namespace Dispatcher
variable (d : Dispatcher a S K)

lemma onto : Surjective d.send := fun t ↦
  let ⟨g,h⟩ := d.b.sent t; ⟨g,(d.sends g).unique h⟩

lemma ker (g) : d.send g = 1 ↔ g ∈ d.b.den := (d.sends g).ker

lemma small (g) : ∀ᶠ h in 𝓝 g, d.send h = d.send g :=
  (d.b.eventually_smul g).mono fun h e ↦ (d.sends h).unique (by
    rw [Emb.Sends,e]; exact d.sends g)

lemma det (g) : dm (d.L.R (d.send g)) = cycl₁ p g :=
  Units.ext (by rw [dm_val,d.bar,GRes.det_rho])

lemma nightshade (g : GQ) :
    dm (d.L.R (d.send (g⁻¹*conjInf*g))) ≠ 1 := by
  rw [d.det,map_mul,map_mul,mul_comm _ (cycl₁ p g),map_inv,
    mul_inv_cancel_left,cycl₁_conjInf]
  intro e
  have e : (-1 : ZMod p) = 1 := congrArg Units.val e
  exact d.L.two (by rw [← one_add_one_eq_two,add_eq_zero_iff_neg_eq,e])

include d in
lemma night : IsTotallyComplex K := d.b.dark_iff.mpr fun g h ↦
  d.nightshade g (by rw [(d.ker _).mpr h,map_one,map_one])

lemma unram {q : Nat.Primes} (m : q ∉ S) (g) (h : g ∈ inertia q) :
    d.send (loc q g) = 1 :=
  (d.ker _).mpr (d.sky q m g h d.b)

lemma subcover (Q : Subgroup (Deck K)) (h : ∀ t ∈ Q, dm (d.L.R t) = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyComplex F)
      (i : F →+* K), Cover i Q ∧
        ∀ g, g ∈ (d.b.comp i).den ↔ d.send g ∈ Q := by
  obtain ⟨F,f,n,c,e⟩ := Emb.nest (Q.comap d.send)
    (isOpen_iff_mem_nhds.mpr fun g m ↦ (d.small g).mono fun u e ↦ by
      change d.send u ∈ Q; rw [e]; exact m)
  have iff (g) : g ∈ c.den ↔ d.send g ∈ Q := by rw [e]; rfl
  obtain ⟨i,rfl⟩ := Emb.pull (show d.b.den ≤ c.den from
    fun g m ↦ (iff g).mpr (by rw [(d.ker _).mpr m]; exact Q.one_mem))
  refine ⟨F,f,n,(d.b.comp i).dark_iff.mpr fun g m ↦
    d.nightshade g (h _ ((iff _).mp m)),i,(d.b.cover_iff ..).mpr fun g ↦ ?_,iff⟩
  rw [iff]
  refine ⟨fun m ↦ ⟨_,m,d.sends g⟩,?_⟩
  rintro ⟨t,mt,s⟩
  rwa [(d.sends g).unique s]

lemma killed (Q : Subgroup (Deck K)) (hp : Nat.card Q = p) (t) (m : t ∈ Q) :
    t ^ (p:ℕ) = 1 := by
  rw [← hp]
  exact congrArg Q.subtype (show (⟨t,m⟩ : Q) ^ Nat.card Q = _ from pow_card_eq_one')

lemma order_p (Q : Subgroup (Deck K)) (hp : Nat.card Q = p) (t) (m : t ∈ Q) :
    dm (d.L.R t) = 1 := Units.ext (by
  rw [← ZMod.pow_card (dm (d.L.R t)).val,← Units.val_pow_eq_pow_val,← map_pow,← map_pow,
    killed Q hp t m,map_one,map_one])

lemma poem (b : Breath K S) : d.L.Poem (b.turn 1) := by
  intro Q g gen hp e _
  obtain ⟨F,f,n,tc,i,h,-⟩ := d.subcover Q (d.order_p Q hp)
  exact e.vivid _ (h.rigid b d.sky 1 gen _ (fun t _ ↦ e.central t))

def noon : Rim K := InfinitePlace.mk d.b.air

lemma times (w : Rim K) : ∃ t, rims t d.noon = w := by
  obtain ⟨b,e⟩ := Emb.air.surjective w.embedding
  obtain ⟨g,rfl⟩ := d.b.trans b
  rw [← w.mk_embedding,← e]
  refine ⟨(d.send g)⁻¹,InfinitePlace.ext _ _ fun x ↦ ?_⟩
  rw [rims_apply,inv_inv]
  change ‖North.arch (d.b _)‖ = _
  rw [(d.sends g).apply]; rfl

lemma atNoon : rims (d.send conjInf) d.noon = d.noon := by
  refine InfinitePlace.ext _ _ fun x ↦ ?_
  rw [rims_apply,show (d.send conjInf)⁻¹ = d.send conjInf from
    inv_eq_of_mul_eq_one_right (by rw [← sq,← map_pow,conjInf_sq,map_one])]
  change ‖North.arch (d.b _)‖ = _
  rw [(d.sends _).apply,arch_conjInf,Complex.norm_conj]; rfl

lemma step (g : GQ) (q) :
    ports (d.send g)⁻¹ (post q d.b) = post q (g • d.b) := by
  rw [ports_post]; exact congrArg (post q) (d.sends g)

lemma visit (v : V K) : ∃ t, ports t (post v.p d.b) = v := by
  obtain ⟨b,e⟩ := Seed.send (v := v) rfl
  obtain ⟨g,rfl⟩ := d.b.trans b
  exact ⟨_,(d.step g _).trans e⟩

lemma p_free (v : V K) (m : v.p ∉ S) (c : d.L.Crisp (d.send (fr v.p)))
    (t : Deck K) (z : t^(p:ℕ) = 1) (e : ports t v = v) : t = 1 := by
  obtain ⟨u,h⟩ := d.visit v
  let k := u⁻¹ * (t * u)
  have hk : ports k (post v.p d.b) = post v.p d.b := by
    rw [ports.mul,ports.mul,h,e]
    exact (congrArg (ports u⁻¹) h.symm).trans (ports.inv_act ..)
  rw [ports_post] at hk
  obtain ⟨n,hn⟩ := ((d.sky _ m).fiber ..).mp hk.symm
  have power : d.send (fr v.p)^n = k⁻¹ := by
    rw [← map_zpow]
    exact (d.sends _).unique (by rw [Emb.Sends,inv_inv]; exact hn.symm)
  have kill : k ^ (p:ℕ) = 1 := by
    change (MulAut.conj u⁻¹ t) ^ (p:ℕ) = 1
    rw [← map_pow,z,map_one]
  have one : k = 1 := by
    rw [← orderOf_eq_one_iff,← Nat.dvd_one,← c.cop.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (orderOf_dvd_of_pow_eq_one kill)
    rw [← orderOf_inv k]
    exact orderOf_dvd_of_mem_zpowers ⟨_,power⟩
  simpa [k] using congrArg (fun y ↦ u * y * u⁻¹) one

structure Good (n : ℕ) (q : Nat.Primes) : Prop where
  off : q ∉ S
  mod : (q:ℕ) ≡ 1 [MOD (p:ℕ)^n]
  crisp : d.L.Crisp (d.send (fr q))

lemma aux {n T} (h : ∀ q ∈ T, d.Good n q) : a.Aux S n T := by
  refine ⟨Finset.disjoint_left.mpr (fun _ m ↦ (h _ m).off),fun q m ↦ ⟨(h _ m).mod,?_⟩⟩
  have r := (h _ m).crisp.reg
  rw [d.bar] at r
  exact r

def meter {n T} (h : ∀ q ∈ T, d.Good n q) : d.L.Meter T where
  arch := d.b.air
  noon := d.noon
  day := d.send conjInf
  flip := by rw [d.bar,a.sigma]
  atNoon := d.atNoon
  times := d.times
  spot q := ⟨post q.val d.b,by rw [mem_over,post_p]; exact q.prop⟩
  ring q := d.send (fr q.val)
  clear q := (h _ q.prop).crisp
  toll q := Subtype.ext (by
    have e := d.step (fr q.val) q.val
    rw [fr,post_loc] at e
    exact (congrArg (ports _) e.symm).trans (ports.act_inv ..))
  reach v := let ⟨t,e⟩ := d.visit v.val; ⟨⟨_,mem_over.mp v.prop⟩,t,Subtype.ext e⟩
  rims_free Q hp v := by
    obtain ⟨F,f,n,tc,i,h,-⟩ := d.subcover Q (d.order_p Q hp)
    exact h.rims_free _
  patch_free Q hp v t m e :=
    let u := h _ (mem_over.mp v.prop)
    d.p_free _ u.off u.crisp t (killed Q hp t m) (congrArg Subtype.val e)
