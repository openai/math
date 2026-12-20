module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Metronome
public import OAI.NumberTheory.RankCircuits.LT.Base.Dial
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift

/-!
# Synchronizing knobs with a finite beat upstairs and downstairs

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Globalize local membership at the finite places. -/
lemma globalize (H : Subgroup (Ade E)ˣ) (hc : IsClosed (H : Set (Ade E)ˣ))
    (y : (Ade E)ˣ)
    (hy : ∀ p : Nat.Primes, ∀ v : Spot E (some p), v.place.postU (v.place.readU y) ∈ H) :
    y / (∏ v : Spot E none, v.place.postU (v.place.readU y)) ∈ H := by
  let A := (_root_.Set.range (Spot.place (r:=none) (K:=E)))
  let b := Ade.placeU E
  have i : Function.Injective (Spot.place (r:=none) (K:=E)) := by
    intro v w h; simpa [Spot.place] using h
  have a := b.batch_clip i Finset.univ y
  rw [Bank.batch, Finset.coe_univ, image_univ, Finset.noncommProd_eq_prod] at a
  change y / (∏ v : Spot E none, b.send v.place (b.get v.place y)) ∈ H
  simp only [Bank.read_apply] at a
  rw [a]
  convert show b.clip Aᶜ y ∈ H from ?_ using 1
  · exact (div_eq_iff_eq_mul').mpr (b.clip_mul_compl A y).symm
  refine hc.mem_of_tendsto (b.finite_clip (b.clip Aᶜ y)) (.of_forall fun s => ?_)
  rw [b.clip_noncommProd, Finset.noncommProd_eq_prod]
  refine H.prod_mem fun v _ => ?_
  rw [b.get_clip]
  split
  · rename_i hv
    rcases v with ⟨_|p,v⟩
    · exact (hv ⟨v,rfl⟩).elim
    · exact hy p v
  · rw [map_one]; exact H.one_mem

variable {S : Set Nat.Primes} {P : ∀ p : Nat.Primes, Spot E (some p) → Prop}
    {t : Flight F E}

lemma bridge_aux (aux : t.Aux S P)
    (H : Subgroup (Ade E)ˣ) (hc : IsClosed (H : Set (Ade E)ˣ))
    (diag : ∀ x : Eˣ, Ade.diagU x ∈ H)
    (good : ∀ p ∈ S, ∀ (v : Spot E (some p)) (z : v.Fˣ),
      ‖(z:v.F)‖ = 1 → v.place.postU z ∈ H)
    (bad : ∀ p ∉ S, ∀ v : Spot E (some p),
      ∀ᶠ z in 𝓝 1, v.place.postU z ∈ H) :
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ x : ∀ v : Spot E none, v.Fˣ, (∏ v : Spot E none, v.place.postU (x v)) * w.P ∈ H := by
  let s p := {y | p ∉ S → ∀ v : Spot E (some p), ∀ z : v.Fˣ,
    (z:v.F) = v.read y → v.place.postU z ∈ H}
  have m p : s p ∈ 𝓝 1 := by
    apply eventually_all.mpr; intro hp
    apply eventually_all.mpr; intro v
    have n := bad p hp v
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap,eventually_comap] at n
    exact (show Tendsto v.read (𝓝 1) (𝓝 1) by simpa using v.continuous_read.tendsto 1).eventually n
  obtain ⟨p,hp,w,pw,sp,α,π,out,near⟩ := aux s m
  have nz : α ≠ 0 := fun e => w.norm_p_pos.ne' (by rw [← π,e,map_zero,norm_zero])
  let a := Units.mk0 α nz
  let y := Ade.diagU a / w.P
  have loc q (v : Spot E (some q)) : v.place.postU (v.place.readU y) ∈ H := by
    have val : (v.place.readU (Ade.diagU a) : v.F) = v.diag α := v.place.read_diag α
    rcases eq_or_ne v.place w.place with e|e
    · have qp : q = p := Option.some.inj (congrArg Place.row e)
      subst q
      have vw : v = w := by simpa [Spot.place] using e
      subst v
      apply good p hp w
      have pi : w.place.readU w.P = w.pi := Units.ext (w.place.read_post w.pi.val)
      unfold y
      rw [map_div,pi, Units.val_div_eq_div_val, norm_div, val, π]
      simpa using div_self w.norm_p_pos.ne'
    · have ew : v.place.readU w.P = 1 := Units.ext (Place.read_post_of_ne e w.pi.val)
      unfold y
      rw [map_div,ew,div_one]
      by_cases hq : q ∈ S
      · apply good q hq v
        rw [val]; exact out q v e
      · exact near q hq hq v _ (by rwa [Spot.read_diag])
  refine ⟨p,hp,w,pw,sp,fun v => v.place.readU y,?_⟩
  convert H.div_mem (diag a) (globalize H hc y loc) using 1
  dsimp only [y]
  rw [div_div_eq_mul_div,mul_comm (Ade.diagU a),mul_div_assoc,div_div_cancel]

lemma cplx_pow (v : Spot F none) (d : v.deg = 2) (z : v.Fˣ) (n : ℕ) (hn : n ≠ 0) :
    ∃ y, y ^ n = z := by
  let e := v.cplx d
  obtain ⟨y,eq⟩ := complex_power n hn (Units.map e.toMonoidHom z)
  refine ⟨Units.map e.symm.toMonoidHom y,?_⟩
  rw [← map_pow,eq]
  exact Units.ext (e.symm_apply_apply _)

lemma arch_pow (v : Spot F none) (z : v.Fˣ) (sq : IsSquare (z:v.F)) (n : ℕ) (hn : n ≠ 0) :
    ∃ y, y ^ n = z := by
  rcases v.arch_cases with d|d
  · let e := v.real d
    let x := Units.map e.toMonoidHom z
    obtain ⟨y,eq⟩ := real_power n hn x (lt_of_le_of_ne (sq.map e).nonneg x.ne_zero.symm)
    refine ⟨Units.map e.symm.toMonoidHom y,?_⟩
    rw [← map_pow,eq]
    exact Units.ext (e.symm_apply_apply _)
  · exact cplx_pow v d z n hn

lemma send_order (t : Flight F E) {r} (w : Spot E r) (z : w.Fˣ) :
    t.NAU (w.place.postU z) = (w.under t.i).place.postU (t.NSpotU rfl z) :=
  Units.ext (Ade.normMap_spot _ rfl (z:w.F))

lemma synchronize (aux : t.Aux S P) (ac : AllComplex E)
    (goodF : ∀ p ∈ S, Good F p) (goodE : ∀ p ∈ S, Good E p)
    (wE : Windows E) (wF : Windows F) :
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ b : Chimes (Spot E none), b.response ≠ 0 ∧
        b.Mutes S wE univ id w ∧
        b.Mutes S wF (range t.NAU) (Spot.under t.i) (w.under t.i) := by
  let H := rest S wE ⊓ (rest S wF).comap t.NAU
  have c := Units.continuous_map (Ade.continuous_normMap t.i)
  have cl : IsClosed (H : Set (Ade E)ˣ) :=
    (rest_closed S wE).inter ((rest_closed S wF).preimage c)
  have diag x : Ade.diagU x ∈ H := by
    refine ⟨rest_diag _ _ _,?_⟩
    change t.NAU _ ∈ rest S wF
    rw [show t.NAU (Ade.diagU x) = Ade.diagU (t.NU x) from
      Units.ext (Ade.normMap_diag _ _)]
    exact rest_diag ..
  have gd p (hp : p ∈ S) (v : Spot E (some p)) (z : v.Fˣ) (hz : ‖(z:v.F)‖ = 1) :
      v.place.postU z ∈ H := by
    refine ⟨rest_good _ _ hp v z hz, ?_⟩
    change t.NAU _ ∈ rest S wF
    rw [send_order]
    refine rest_good S wF hp _ _ ((t.norm_NSpot rfl (z:v.F)).trans ?_)
    rw [hz, one_pow]
  have bd p (hp : p ∉ S) (v : Spot E (some p)) :
      ∀ᶠ z in 𝓝 1, v.place.postU z ∈ H := by
    have n : Tendsto (t.NSpotU (w:=v) rfl) (𝓝 1) (𝓝 1) :=
      map_one (t.NSpotU (w:=v) rfl) ▸
        (Units.continuous_map (Spot.continuous_normMap t.i rfl)).tendsto 1
    filter_upwards [rest_bad S wE hp v, n.eventually (rest_bad S wF hp (v.under t.i))]
      with z he hf
    refine ⟨he, ?_⟩
    change t.NAU _ ∈ rest S wF
    rwa [send_order]
  obtain ⟨p,hp,w,pw,sp,x,hx⟩ := bridge_aux aux H cl diag gd bd
  have sq v : IsSquare (x v) := by
    obtain ⟨y,e⟩ := cplx_pow v (ac v) (x v) 2 (by decide)
    exact ⟨y, by rw [← e, pow_two]⟩
  have pe : t.NAU w.P = (w.under t.i).P := by
    rw [t.NAU_P rfl]; simp [Flight.stretch, sp]
  obtain ⟨b,nz,k⟩ := exists_killer (fun v : Spot E none => logSize (v.place.postU (x v)))
  refine ⟨p,hp,w,pw,sp,b,nz,k.mutes (goodE p hp) trivial (by simp) x sq (fun _ => rfl) hx.1,
    k.mutes (goodF p hp) ⟨_,pe⟩ ?_ (fun v => t.NSpotU rfl (x v))
      (fun v => (sq v).map _) ?_ ?_⟩
  · intro v z hz
    obtain ⟨y,e⟩ := arch_pow (v.under t.i) z hz _ t.prime.ne_zero
    rw [← e,map_pow]
    exact ⟨_, t.NAU_map _⟩
  · intro v
    rw [← send_order]
    exact congrArg Real.log (Ade.normMap_mass _ _).symm
  · have h := hx.2
    change t.NAU _ ∈ rest S wF at h
    rw [map_mul,map_prod,pe] at h
    simpa only [send_order] using h

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
