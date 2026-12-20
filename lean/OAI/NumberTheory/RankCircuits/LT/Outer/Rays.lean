module

public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.LT.Arch.Auxiliary
import OAI.NumberTheory.RankCircuits.LT.Base.Boxes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

def Fan (x : (Ade K)ˣ) (P : ∀ p : Primes, Spot K (some p) → Prop) : Prop :=
  ∀ U ∈ 𝓝 (1 : (Ade K)ˣ), ∃ᶠ p in cofinite,
    ∃ v, P p v ∧ v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), ∃ u ∈ U,
        Ade.diagU a = v.P * x * Ade.postU none z * u

lemma split_of_one (t : Flight K L) {p : Primes} (w : Spot L (some p))
    (d : w.deg = 1) :
    t.Split (w.under t.i) ∧ (w.under t.i).deg = 1 ∧ t.stretch (w.under t.i) = 1 := by
  rw [t.deg (w := w) rfl,mul_eq_one] at d
  refine ⟨?_,d⟩
  by_contra n
  have := d.2
  rw [Flight.stretch,ite_eq_right n] at this
  exact t.prime.ne_one this

variable {x : (Ade L)ˣ} {P : ∀ p : Primes, Spot L (some p) → Prop}

lemma Fan.down (fan : Fan x P) (t : Flight K L)
    {Q : ∀ p : Primes, Spot K (some p) → Prop}
    (norm : t.NAU x = 1)
    (step : ∀ᶠ p in cofinite, ∀ w, P p w → t.stretch (w.under t.i) = 1 →
      Q p (w.under t.i)) :
    Fan 1 Q := by
  intro U hU
  have c : Continuous t.NAU := Units.continuous_map (Ade.continuous_normMap _)
  have c1 := c.tendsto 1
  rw [map_one] at c1
  apply (fan (t.NAU ⁻¹' U) (c1 hU)).mp
  filter_upwards [step] with p hp
  rintro ⟨w,hw,d,a,z,u,m,e⟩
  obtain ⟨-,d',s⟩ := split_of_one t w d
  refine ⟨_,hp _ hw s,d',t.NU a,t.NBU none z,t.NAU u,m,?_⟩
  have ea : Ade.diagU (t.NU a) = t.NAU (Ade.diagU a) :=
    Units.ext (Ade.normMap_diag ..).symm
  have ez : t.NAU (Ade.postU none z) = Ade.postU none (t.NBU none z) :=
    Units.ext (Ade.normMap_post ..)
  rw [ea,e,map_mul,map_mul,map_mul,t.NAU_P rfl,s,pow_one,ez,norm]

lemma Fan.aux (fan : Fan 1 P) (t : Flight K L)
    {S : Set Primes} (cof : S ∈ cofinite) :
    t.Aux S P := by
  intro U hU
  have core : {u : (Ade L)ˣ | ∀ v : Place L, v.readU u ∈ v.intU} ∈ 𝓝 1 :=
    Ade.ripU_place.box_mem
      (fun v => (v.spot.intU_open.mem_nhds (by simp)))
      (Eventually.of_forall fun _ => Set.Subset.rfl)
  have each : {u : (Ade L)ˣ | ∀ q ∈ Sᶜ, u.val (some q) ∈ U q} ∈ 𝓝 1 :=
    ((show Sᶜ.Finite from cof).eventually_all).mpr fun q _ => by
      have c := ((Ade.continuous_get (some q)).comp Units.continuous_val).tendsto
        (1 : (Ade L)ˣ)
      rw [Function.comp_apply,Units.val_one,map_one] at c
      exact c (hU q)

  obtain ⟨p,⟨w,hw,d,a,z,u,⟨hu,hb⟩,e⟩,hp⟩ :=
    ((fan _ (inter_mem core each)).and_eventually (eventually_mem_set.mpr cof)).exists
  rw [mul_one] at e
  have key : Ade.diag a.val = w.place.post w.pi * Ade.post none z.val * u.val :=
    congrArg Units.val e
  have norm (q : Primes) (v : Spot L (some q)) :
      ‖v.diag a.val‖ = ‖v.place.read (w.place.post w.pi)‖ := by
    have ud : ‖v.place.read u.val‖ = 1 := Spot.intU_iff.mp (hu v.place)
    have zd : v.place.read (Ade.post none z.val) = 1 := by
      change v.read (Ade.post none z.val (some q)) = 1
      rw [Ade.post_apply_of_ne (by simp),map_one]
    change ‖v.place.spot.diag _‖ = _
    rw [← Place.read_diag,key,map_mul,map_mul,zd,mul_one,norm_mul,ud,mul_one]
  refine ⟨p,hp,w,hw,(split_of_one t w d).1,a.val,?_,?_,?_⟩
  · rw [norm, Place.read_post]
    exact congrArg _ w.coe_pi
  · intro q v hv; rw [norm, Place.read_post_of_ne hv,norm_one]
  · intro q nq
    have ne : some q ≠ some p := fun he => nq ((Option.some.inj he).symm ▸ hp)
    change Ade.diag a.val = Ade.post _ (w.post w.pi) * _ * _ at key
    rw [← Ade.diag_apply,key,Ade.mul_apply,Ade.mul_apply,Ade.post_apply_of_ne ne,
      Ade.post_apply_of_ne (by simp),one_mul,one_mul]
    exact hb q nq

end OAI.NumberTheory.RankCircuits.LT.Outer
