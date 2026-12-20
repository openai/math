module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Amplifier
import OAI.NumberTheory.RankCircuits.XL.Seed.Seal
import OAI.NumberTheory.RankCircuits.XL.Seed.Puff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Filter
variable {K : Type} [Field K] [NumberField K]

lemma over_mono {S T : Finset Nat.Primes} (h : S ⊆ T) : over K S ⊆ over K T :=
  fun _ m ↦ mem_over.mpr (h (mem_over.mp m))

namespace Hum
variable {χ η : Hum K} {S T : Finset Nat.Primes}
  {A B : Type} [AddCommGroup A] [AddCommGroup B] {q : D K →+ A} {r : D K →+ B}

structure Footprint (χ : Hum K) (S : Finset Nat.Primes) (q : D K →+ A) : Prop where
  quotient : IsSmoothQuot (over K S) q
  card : Nat.card A = χ.order
  zero (v : V K) : v.p ∉ S → χ.ping v = 0 → q v.atom = 0

lemma Footprint.mono (h : χ.Footprint S q) (s : S ⊆ T) : χ.Footprint T q :=
  ⟨h.quotient.mono (over_mono s),h.card,fun v hv ↦ h.zero v (mt (@s _) hv)⟩

section
variable [IsTotallyComplex K]

lemma density_ping (χ : Hum K) :
    Density (fun v ↦ χ.ping v = 0) (χ.order : ℝ)⁻¹ := by
  obtain ⟨L,f,n,i,Q,h⟩ := χ.amplify
  have := night i
  rw [← h.card]
  exact h.cover.density_split.congr ((V.p_cofinite.eventually χ.usual).mono (fun _ ↦ h.split _))

lemma footprint (ns : S.Nonempty) (hχ : χ.On S) :
    ∃ (A : Type) (_ : AddCommGroup A) (q : D K →+ A), χ.Footprint S q := by
  obtain ⟨L,f,n,i,Q,h⟩ := χ.amplify
  obtain ⟨_,gen⟩ := h.cyclic
  obtain ⟨b,-⟩ := breath_exists L ns one_pos
  have g : ClearSky L S := fun _ e ↦ h.glass (hχ _ e)
  exact ⟨b.Mint Q 0, inferInstance, h.cover.signet b 0, h.cover.quotient b g,
    (h.cover.uniform b g 1 gen).1.trans h.card,
    fun v hv z ↦ h.cover.signet_split b 0 v (g _ hv) ((h.split v (hχ _ hv)).mpr z)⟩

lemma Footprint.transfer (h : χ.Footprint S q) (k : η.Footprint S r)
    (smooth : Smooth (over K S) (χ.tint - η.tint))
    {J : D K} (hj : Away (over K S) J) (agree : χ.tint J = η.tint J)
    (hz : q J = 0) : r J = 0 := by
  have e := V.p_cofinite (K := K) |>.eventually (fresh S)
  obtain ⟨v,⟨_,z,m⟩,hv⟩ := ((h.quotient.meet χ.density_ping
    (e.mono fun _ hv ↦ h.zero _ hv) (by rw [h.card])
    (smooth.prod k.quotient.smooth) hj hz).and_eventually e).exists
  rw [← show r v.atom = r J from congrArg Prod.snd m]
  refine k.zero v hv ?_
  simpa [agree, atom,z] using congrArg Prod.fst m

lemma quot_of_smooth (h : Smooth (over K S) χ.tint) :
    IsSmoothQuot (over K S) χ.palette := by
  let t := over K S
  have z : Smooth t χ.palette :=
    let ⟨n,p⟩ := h; ⟨n, fun x hx ↦ Subtype.ext (p x hx)⟩
  let F := awayImage t χ.palette
  have le : (Nat.card F : ℝ)⁻¹ ≤ (χ.order : ℝ)⁻¹ :=
    (z.toImage_quot.density 0).le χ.density_ping ((fresh t).mono fun v hv _ e ↦ by
      rw [← χ.atom, ← χ.palette_val, ← (Away.atom hv).toImage_val,e]
      rfl)
  have card : Nat.card χ.tones ≤ Nat.card F := by
    rw [inv_le_inv₀ (by exact_mod_cast Nat.card_pos) (by exact_mod_cast χ.order_pos)] at le
    exact_mod_cast le
  have eq : F = ⊤ := AddSubgroup.eq_of_le_of_card_ge le_top (by simpa)
  exact ⟨z,fun a ↦ (show a ∈ F by rw [eq]; trivial)⟩

end

lemma Footprint.promote (h : χ.Footprint S q)
    (dead : ∀ J, Away (over K S) J → χ.tint J = 0 → q J = 0) :
    IsSmoothQuot (over K S) χ.palette := by
  have := h.quotient.finite
  choose f away right using h.quotient.onto
  let j := χ.palette ∘ f
  have ret (J) (hj : Away (over K S) J) (a) (e : χ.palette J = j a) : q J = a :=
    let z := dead _ (hj.sub (away a)) (by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val e)
    by simpa only [map_sub,right,sub_eq_zero] using z
  have inj : Function.Injective j :=
    fun a b e ↦ (right a).symm.trans (ret _ (away a) b e)
  have onto : Function.Surjective j := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite χ.tones
    exact ((Fintype.bijective_iff_injective_and_card j).mpr ⟨inj,
      by simpa only [order,Nat.card_eq_fintype_card] using h.card⟩).2
  have hit (J) (hj : Away (over K S) J) : χ.palette J = j (q J) :=
    let ⟨_,e⟩ := onto (χ.palette J); by rw [ret J hj _ e.symm,e]
  constructor
  · obtain ⟨n,k⟩ := h.quotient.smooth
    exact ⟨n, fun x hx ↦ by
      rw [hit _ (by simpa [deep_bad] using hx.away), k x hx,
        ← map_zero q, ← hit 0 (Away.zero _),map_zero]⟩
  · intro y
    obtain ⟨a,rfl⟩ := onto y
    exact ⟨_,away a,rfl⟩

end Hum
