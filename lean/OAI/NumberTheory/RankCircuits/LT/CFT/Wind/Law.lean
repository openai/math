module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Gen
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Soft
public import OAI.NumberTheory.RankCircuits.LT.CFT.Rim
public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette
import Mathlib.Topology.Algebra.Group.Units

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    (a : Emb K)
    (χ : a.den →* ℂ)
    (cont : Continuous χ)
    (fin : (Set.range χ).Finite)

include cont fin

private lemma hum :
    ∃ H : Hum K, ∀ g : a.den, glow (H.val a g.1) = χ g := by
  have ev : ∀ᶠ g in 𝓝 1, χ g = 1 := by
    filter_upwards [(cont.tendsto 1).eventually
      ((fin.sdiff (t:={1})).isClosed.isOpen_compl.eventually_mem (by simp))]
      with g hg
    exact of_not_not (fun ne => hg ⟨Set.mem_range_self _,ne⟩)
  rw [nhds_subtype] at ev
  obtain ⟨U,n,b⟩ := ev
  have norm (g) : ‖χ g‖ = 1 := by
    have := fin.to_subtype
    obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => Set.rangeFactorization χ (g^i))
    have e : ‖χ g‖ ^ i = ‖χ g‖ ^ j := by
      rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow]
      exact congrArg (fun x => ‖x.val‖) h
    have pos : 0 < ‖χ g‖ := norm_pos_iff.mpr ((Group.isUnit g).map χ).ne_zero
    rcases lt_trichotomy ‖χ g‖ 1 with h|h|h
    · exact (ne ((pow_right_strictAnti₀ pos h).injective e)).elim
    · exact h
    · exact (ne ((pow_right_strictMono₀ h).injective e)).elim
  let v (g : GQ) : Phase := if h : g ∈ a.den then
    .ofMul ⟨χ ⟨g,h⟩,mem_sphere_zero_iff_norm.mpr (norm _)⟩ else 0
  have eq (g) (hg) : glow (v g) = χ ⟨g,hg⟩ := by rw [show v g = _ from dite_eq_left hg]; rfl
  obtain ⟨H,e⟩ := Hum.extend a v
    (fun g hg h hh => glow_injective (by rw [eq _ (a.den.mul_mem hg hh),
      glow_add, eq _ hg, eq _ hh, ← map_mul]; rfl))
    ((eventually_mem_set.mpr n).mono fun g m hg =>
      glow_eq_one.mp ((eq _ hg).trans (b m)))
  exact ⟨H,fun g => by rw [e _ g.prop]; exact eq _ _⟩

lemma law [Gust] [Ells] (tc : AllComplex K) :
    ∃ θ : Ide K →* ℂ,
      Continuous θ ∧ Set.range θ ⊆ Set.range χ ∧
      (∀ y, θ (Ade.diagU y) = 1) ∧
      ∀ᶠ p in cofinite, ∀ g : GQ,
        let v := Spot.of (some p) (g • a)
        ∃ h, θ v.P = χ ⟨g⁻¹ * fr p ^ v.deg * g, h⟩ := by
  have := allComplex_iff_tc.mp tc
  obtain ⟨H,e⟩ := hum a χ cont fin
  obtain ⟨S,hS,s⟩ := ((dodge H.usual).and
    (eventually_ge_atTop ({⟨2,Nat.prime_two⟩} : Parcel))).exists
  obtain ⟨n,r⟩ := (Ells.law (S:=S) ⟨_,s (Finset.mem_singleton_self _)⟩ hS).smooth
  obtain ⟨d,hd,m⟩ := near_of_soft (S:=S) (F:=deep (over K S) n) (by simp)
  let f : Ide K →* ℂ :=
    { toFun := fun x => glow (H.tint (bill x))
      map_one' := by rw [bill_one,map_zero,glow_zero]
      map_mul' := fun x y => by rw [bill_mul,map_add,glow_add] }
  have fx (x) : f x = glow (H.tint (bill x)) := rfl
  obtain ⟨θ,prin,t,l⟩ := correct (S:=S) f (by
    filter_upwards [tip_soft hd] with y hy
    rw [fx,bill_diag,glow_eq_one]
    exact congrArg Subtype.val (r y (m _ hy)))
  refine ⟨θ, continuous_of_continuousAt_one _ ?_, l.trans ?_, prin, ?_⟩
  · rw [ContinuousAt,map_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [t.filter_mono nhds_head, bill_flat] with x h b
    rw [h,fx,b,map_zero,glow_zero]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨g,h,z⟩ := H.tint_mem (bill x) a
    exact ⟨⟨g,h⟩, by rw [fx, ← z]; exact (e ⟨g,h⟩).symm⟩
  · filter_upwards [fresh S] with p hp g
    let v := Spot.of (some p) (g • a)
    have vp : Seed.post p (g • a) = v.prime := (Spot.prime_of ..).symm
    have G := (hS p hp).glass
    have gm : fr p ^ v.deg ∈ (g • a).den := by
      rw [glass_deg v G, ← vp]; exact G.fixes _
    refine ⟨(a.den_smul ..).mp gm, ?_⟩
    rw [← e, tip t (trunk_P hp v), fx,bill_P v G,H.atom,
      H.ping_eq G _ vp, ← glass_deg v G, H.move g gm]
