module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Shipping
public import OAI.NumberTheory.Langlands.Subline.SublineCovered

/-! # Chart on the special stage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open GD Pennon

variable {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T} {B : Cloak M n}
    {ι : Type} [Finite ι] {A : R.Alg}

namespace Pharos
variable {c : S.Center} {h : S.Fits 1 l} {I : B.Hinge}
    (g : c.Pharos h I ι)

variable [Grass.API] (w : c.Breeze)

abbrev chord (y : B.Q.space A) := g.z.d.coords.spur (B.q.app y)

section
variable (x : S.atlas l A) (hx : c.a.Hits ((coords c h).app x))

abbrev haven (hx : c.a.Hits ((coords c h).app x)) : c.a.tile R.p R.k A := ⟨_,hx⟩

def reelback : (c.a.stars ..).obj (haven x hx) →ₗ[A] (Option ι → A) :=
  (Canopy.cleave A ι).symm.toLinearMap.comp
    (((g.r.get.appL x).prodMap LinearMap.id).comp ((c.a.shine ..).appL (haven x hx)))

abbrev horizon (c : S.Center) :=
  Pennon.push (c.a.shine_split R.p R.k) ≫ Pennon.pull _ _

lemma covered (y : B.Q.space A) (e : B.Q.map.app y = x)
    (b : Subline A ((c.a.stars ..).obj (haven x hx)))
    (k : (horizon c).app ⟨haven x hx,b⟩ = (g.kite w).app y) :
    Subline.Covered (g.reelback x hx) (g.chord y) b := by
  subst x
  have sub := congrArg Subline.sub (eq_of_heq (Sigma.mk.inj k).2)
  rintro _ ⟨u,rfl⟩
  have hu : (g.bubble w).v.hom.app y u ∈ ((horizon c).app ⟨haven _ hx,b⟩).2.sub := by
    exact sub.ge ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := hu

  change (c.a.shine ..).app (haven _ hx) v.1 = _ at hv
  refine ⟨v.1,v.2,(Canopy.cleave A ι).symm_apply_eq.mpr ?_⟩
  refine (congrArg (((g.r.get.appL (B.Q.map.app y)).prodMap LinearMap.id)) hv).trans
    (Prod.ext (g.r.follow g.dart g.red _ _ (congrArg (·.app y) B.q_base) u) rfl)

end

abbrev stellar (c : S.Center) := perfection.proj R.p (Pennon (c.a.stars R.p R.k))

lemma chart [PerfectRing A R.p] (x : I.C A)
    (hx : c.a.Hits ((coords c h).app (I.c.app x)))
    (j : B.Q.space ⟶ c.a.starlight R.p R.k)
    (base : ∀ {y}, I.p.app y = x → (c.a.lofty ..).app (j.app y) = haven _ hx)
    (k : j ≫ c.a.starboard R.p R.k = g.kite w)
    (s) (hs : (c.a.lofty ..).app s = haven _ hx) :
    ∃! y, j.app y = s ∧ I.p.app y = x := by
  let z := haven _ hx
  let f := g.reelback _ hx
  have line (u) (hu : (c.a.lofty ..).app u = z) : ∃ b, (stellar c).app u = ⟨z,b⟩ := by
    rw [← hu]
    exact ⟨_,rfl⟩
  have cc y (e : I.p.app y = x) : ∃ b, (stellar c).app (j.app y) = ⟨z,b⟩ ∧
      Subline.Covered f (g.chord y) b := by
    obtain ⟨b,hb⟩ := line _ (base e)
    refine ⟨b,hb,g.covered w _ hx y ?_ _ ?_⟩
    · rw [← g.z.base,comp_app,e]
    · exact (congrArg (horizon c).app hb.symm).trans (congrArg (·.app y) k)
  obtain ⟨b₀,h₀⟩ := line s hs
  have hf a : ∃ b, Subline.Covered f a b := by
    obtain ⟨y,e,rfl⟩ := (g.z.spokes A x a).exists
    obtain ⟨b,-,p⟩ := cc y e
    exact ⟨b,p⟩
  obtain ⟨l,hl⟩ := Subline.chart_of_covered f hf
    (by rw [show Nat.card (Option ι) = Nat.card ι + 1 by
      let := Fintype.ofFinite ι
      simp [Nat.card_eq_fintype_card],g.card]; exact c.a.stars_rank _ _ _) b₀
  have iff_y y (e : I.p.app y = x) : g.chord y = l ↔ j.app y = s := by
    obtain ⟨b,hb,p⟩ := cc y e
    have inj : Function.Injective ((stellar c).app (A := A)) := (perfection.proj_bijective R.p).1
    rw [hl _ _ p,← inj.eq_iff,hb,h₀]
    exact ⟨congrArg (Sigma.mk z),fun h => eq_of_heq (Sigma.mk.inj h).2⟩
  obtain ⟨y,⟨e,q⟩,u⟩ := g.z.spokes A x l
  exact ⟨y,⟨(iff_y y e).mp q,e⟩,fun t h => u t ⟨h.2,(iff_y t h.2).mpr h.1⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos
