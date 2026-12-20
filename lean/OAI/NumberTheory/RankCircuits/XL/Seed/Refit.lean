module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Dispatcher
public import OAI.NumberTheory.RankCircuits.XL.Seed.Stop
public import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)

def cyl (p : Nat.Primes) (n : ℕ) : GQ →* (ZMod ((p:ℕ)^n))ˣ :=
  (Units.map (PadicInt.toZModPow n).toMonoidHom).comp (cycl p)

lemma cyl_val (n g) : (cyl p n g).val = PadicInt.toZModPow n (cycl p g).val := rfl

lemma cyl_small (n) (g) : ∀ᶠ h in 𝓝 g, cyl p n h = cyl p n g :=
  ((((continuous_toZModPow n).comp (Units.continuous_val.comp (continuous_cycl p))).continuousAt
    (x := g)).eventually (show ∀ᶠ x in 𝓝 _, x = (cyl p n g).val from
      (isOpen_discrete {_}).mem_nhds rfl)).mono
    fun _ e ↦ Units.ext e

lemma cyl_kill (n g) (e : cycl₁ p g = 1) :
    cyl p n (g ^ ((p:ℕ)^n)) = 1 := by
  let x := (cycl p g).val
  have hx : PadicInt.toZMod x = (1 : ZMod p) := congrArg Units.val e
  have dvd : ((p:ℕ) : ℤ_[p]) ^ n ∣ x ^ ((p:ℕ)^n) - 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (p:ℕ),pow_mul,← geom_sum_mul,pow_succ']
      apply mul_dvd_mul _ ih
      rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod,RingHom.mem_ker]
      simp [hx]
  have w := map_dvd (PadicInt.toZModPow n) dvd
  rw [map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_dvd_iff,
    map_sub,map_one,sub_eq_zero] at w
  exact Units.ext (by rw [cyl_val,map_pow,Units.val_pow_eq_pow_val]; exact w)

include d in
lemma distinct {q} (m : q ∉ S) : p ≠ q := fun e ↦ m (e ▸ d.hm)

lemma refit {g} (c : d.L.Crisp g) (n) :
    ∃ h, d.send h = g ∧ cyl p n h = 1 := by
  obtain ⟨h,rfl⟩ := d.onto g
  obtain ⟨k,x,y⟩ := Nat.chineseRemainder (c.cop.pow_right n) 1 0
  refine ⟨h^k,?_,?_⟩
  · rw [map_pow,← pow_mod_orderOf,x,pow_mod_orderOf,pow_one]
  · obtain ⟨j,rfl⟩ := Nat.modEq_zero_iff_dvd.mp y
    rw [pow_mul,map_pow,cyl_kill _ _ ((d.det _).symm.trans c.det),one_pow]

lemma gather [Chebot] {g} (c : d.L.Crisp g) (n)
    (T : Finset Nat.Primes) :
    ∃ q ∉ T, q ∉ S ∧ ∃ τ, d.send (τ⁻¹ * fr q * τ) = g ∧
      cyl p n (τ⁻¹ * fr q * τ) = 1 := by
  obtain ⟨h,rfl,e⟩ := d.refit c n
  obtain ⟨q,gt,t,u,v⟩ := Chebot.often h _ ((d.small h).and (cyl_small (p := p) n h))
    ((T ∪ S).sup Subtype.val)

  have m : q ∉ T ∪ S := fun a ↦ gt.not_ge (Finset.le_sup a)
  rw [Finset.mem_union,not_or] at m
  exact ⟨q,m.1,m.2,t⁻¹,by rw [inv_inv]; exact u,by rw [inv_inv]; exact v.trans e⟩

lemma cyl_conj (n) (t h) :
    cyl p n (t⁻¹ * h * t) = cyl p n h := by
  rw [map_mul,map_mul,mul_comm _ (cyl p n t),map_inv,mul_inv_cancel_left]

lemma receive {g} (c : d.L.Crisp g) {q} (m : q ∉ S)
    {n τ} (u : d.send (τ⁻¹ * fr q * τ) = g)
    (v : cyl p n (τ⁻¹ * fr q * τ) = 1) : d.Good n q := by
  refine ⟨m,?_,?_⟩
  · have e := congrArg Units.val v
    rw [cyl_conj,cyl_val,fr,cycl_frob (d.distinct m),map_natCast] at e
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]; exact e
  · simpa [← u,mul_assoc] using c.conj (d.send τ)

lemma another [Chebot] (n) (T : Finset Nat.Primes) : ∃ q ∉ T, d.Good n q := by
  obtain ⟨g,c⟩ := d.L.exists_crisp
  obtain ⟨q,o,m,τ,u,v⟩ := d.gather c n T
  exact ⟨q,o,d.receive c m u v⟩

lemma transfer [Ells] [Chebot] {g} (c : d.L.Crisp g)
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (i : F →+* K) (den : ∀ h, h ∈ (d.b.comp i).den ↔ d.send h ∈ Subgroup.zpowers g)
    {A : Type} [AddCommGroup A] {r : D F →+ A}
    (hr : Smooth (over F S) r) (n)
    (zero : ∀ w : Stop (d.b.comp i) S, d.Good n w.q → r w.pen = 0)
    (y z : Stop d.b S) (e : y.q = z.q) :
    r (y.below i).pen = r (z.below i).pen := by
  let H := (d.b.comp i).den
  let Q := Subgroup.zpowers g
  let _ : CommGroup Q := IsCyclic.commGroup
  let α := ((d.send.comp H.subtype).codRestrict Q (fun h ↦ (den _).mp h.prop)).prod
    ((cyl p n).comp H.subtype)

  obtain ⟨q,-,m,τ,u,v⟩ := d.gather c n ∅
  let x : Stop (d.b.comp i) S :=
    ⟨q,τ,m,(den _).mpr (by rw [u]; exact Subgroup.mem_zpowers _)⟩

  have lc : ∀ᶠ h in 𝓝 (1:GQ), ∀ k, α ⟨h,k⟩ = 1 :=
    ((d.small 1).and (cyl_small (p := p) n 1)).mono fun h hh _ ↦
      Prod.ext (Subtype.ext (hh.1.trans (map_one _))) (hh.2.trans (map_one _))

  have quiet : ∀ l ∉ S, ∀ h ∈ inertia l, ∀ t : GQ, ∀ k, α ⟨t⁻¹*loc l h*t,k⟩ = 1 := by
    intro l ml h hh t _
    refine Prod.ext (Subtype.ext ?_) ?_
    · change d.send (t⁻¹*loc l h*t) = 1
      rw [map_mul,map_mul,map_inv,d.unram ml _ hh,mul_one,inv_mul_cancel]
    · change cyl p n (t⁻¹*loc l h*t) = 1
      rw [cyl_conj]
      exact Units.ext (by rw [cyl_val,cycl_unram (d.distinct ml) hh,Units.val_one,map_one,Units.val_one])

  have eq : α (y.below i).f = α (z.below i).f := by
    refine Prod.ext (Subtype.ext (((d.ker _).mpr y.route).trans
      ((d.ker _).mpr z.route).symm)) ?_
    exact (cyl_conj ..).trans ((congrArg (fun q ↦ cyl p n (fr q)) e).trans
      (cyl_conj ..).symm)

  obtain ⟨w,hw,t⟩ := Stop.triangle (d.sky.below i) ⟨_,d.hm⟩ α lc quiet x _ _ eq hr
  have good := d.receive c w.off (τ := w.τ) (n := n)
    ((congrArg (fun j ↦ j.1.val) hw).trans u)
    ((congrArg Prod.snd hw).trans v)
  rw [zero w good,zero x (d.receive c m u v),zero_add] at t
  exact sub_eq_zero.mp t.symm

lemma switcheroo (x : Stop d.b S) (t : Deck K) :
    ∃ y : Stop d.b S, y.q = x.q ∧ lay S y.pen = tracks t (lay S x.pen) := by
  obtain ⟨b,e⟩ := Seed.send ((ports_p t x.v).trans x.prime)
  obtain ⟨τ,rfl⟩ := d.b.trans b
  have m := ((d.sky _ x.off).fixed (τ • d.b)).mpr (by rw [e,ports_f,x.degree d.sky])
  refine ⟨⟨x.q,τ,x.off,(d.b.den_smul ..).mp m⟩,rfl,?_⟩
  change lay S (post x.q (τ • d.b)).atom = _
  rw [e,← tracks_atom]; rfl
