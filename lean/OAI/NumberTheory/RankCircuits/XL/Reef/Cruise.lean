module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Voyage
public import OAI.NumberTheory.RankCircuits.XL.Reef.Gale
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Analytic Auto Filter
open scoped Matrix Topology

namespace Jet

variable {E : WeierstrassCurve ℚ}

/-- Adelic family of connected points. Nonconstant in the base component. -/
structure Cruise (E : WeierstrassCurve ℚ) where
  go : GA → Harbor E X
  turn (a : CX) (g : GA) : go (a.ga * g) = Pt.act (companion a) (go g)
  smooth : ∀ᶠ u in 𝓝 1, ∀ g, go (g * u) = go g
  fresh : (go 1).x ∉ Set.range constX

lemma cruise [Globe] (P : Harbor E Xcyc) (hx : Transcendental ℚ P.x) :
    Nonempty (Cruise E) := by
  let Q := Pt.act Xcyc.subtype P
  obtain ⟨m,hm,hm'⟩ := Xcyc_smooth P.x.prop
  obtain ⟨n,hn,hn'⟩ := Xcyc_smooth P.y.prop
  let L := Level.full (m*n)
  have mn := mul_ne_zero hm.ne' hn.ne'
  let f (a : CX) := Pt.act (companion a) Q
  have fixed (a : CX) (ha : a.ga ∈ L.ga) : f a = Q := Pt.ext (Pt.act_eq_zero ..)
    (by rw [show (f a).x = _ from Pt.x_act _ _, show Q.x = _ from Pt.x_act ..]
        exact hm' a (Level.ga_mono (Level.full_anti mn (dvd_mul_right ..)) ha))
    (by rw [show (f a).y = _ from Pt.y_act _ _, show Q.y = _ from Pt.y_act ..]
        exact hn' a (Level.ga_mono (Level.full_anti mn (dvd_mul_left ..)) ha))

  have move (a b : CX) : f (a*b) = Pt.act (companion a) (f b) := by
    unfold f
    rw [map_mul]
    exact (Pt.act_act ..).symm
  have compare (a b : CX) (h : a.ga⁻¹ * b.ga ∈ L.ga) : f b = f a := by
    rw [← mul_inv_cancel_left a b,move,fixed _ h]
  have lift (g : GA) : ∃ a : CX, a.ga = g :=
    let ⟨σ,hσ⟩ := surjective_cyclC (dpos g)
    ⟨⟨g,σ,hσ.symm⟩,rfl⟩
  choose b hb using lift
  refine ⟨⟨fun g => f (b g), fun a g => ?_, ?_, ?_⟩⟩
  · rw [← move]
    exact compare _ _ (by simp [hb])
  · filter_upwards [(Level.good_full (m*n)).isOpen_ga.mem_nhds (one_mem _)] with u hu g
    exact compare _ _ (by simpa [hb] using hu)
  · rw [fixed _ (by rw [hb]; exact one_mem _),show Q.x = _ from Pt.x_act ..]
    exact Xcyc_not_const hx

namespace Cruise

variable {p : Nat.Primes} [Globe] [E.IsElliptic] [Geometry]
  (c : Cruise E) {W : GRep p} (r : Realization E W)

lemma tied (a : CX) (g : GA) (k v) :
    cxCV a • strand r (c.go g) k v =
      strand r (c.go (a.ga * g)) k (W.rho (cxCV a).base *ᵥ v) := by
  rw [c.turn]
  let s := MulSemiringAction.toRingEquiv CX X a
  exact strand_transport r _ s (fun z => by
    rw [cxCV_base,arch_resC]
    exact smul_constX ..) _ (fun _ _ _ h => h.smul a) _ k v

lemma tied_rat (γ : QG) (g : GA) (k v) :
    strand r (c.go (irat γ * g)) k v = γ • strand r (c.go g) k v := by
  have h := c.tied r (Duo.rat cyclC γ) g k v
  rw [cxCV_rat,Duo.rat_base,map_one,Matrix.one_mulVec] at h
  exact h.symm

def send (k : ℕ) : Lane p →ₗ[ℤ_[p]] Sect (V p) where
  toFun v := {
    toFun := fun g => strand r (c.go g) k v
    equivariance := fun _ _ => c.tied_rat r _ _ _ _
    smooth := c.smooth.mono (fun _ h g => by rw [h g])
  }
  map_add' x y := Sect.ext fun g => map_add (strand r (c.go g) k) x y
  map_smul' x y := Sect.ext fun g => map_smul (strand r (c.go g) k) x y

lemma send_apply (k v g) : c.send r k v g = strand r (c.go g) k v := rfl

lemma send_action_base (a : CV) (k v) :
    a.base • c.send r k v = c.send r k (W.rho a.base *ᵥ v) := by
  refine Sect.ext fun g => ?_
  rw [← mul_inv_cancel_left a.ga g, sect_action, send_apply, send_apply]
  obtain ⟨b,rfl⟩ := surjective_cxCV a
  exact c.tied r b _ k v

def braid : Tack.Braid W (Sect (V p)) where
  send := c.send r
  kill k v := Sect.ext fun g => strand_kill r (c.go g) k v
  compat k v := Sect.ext fun g => strand_compat r (c.go g) k v
  action σ := c.send_action_base r (Duo.diag cyclHat σ)
  level := by
    obtain ⟨n,hn,h⟩ := Level.full_basis_ga.eventually_iff.mp c.smooth
    exact ⟨n,hn,fun _ _ => (Sect.fixed_iff ..).mpr
      (fun _ hu g => by rw [send_apply,send_apply,h hu g])⟩
  nonvanish := by
    obtain ⟨n,hn,h⟩ := home_exists (c.go 1)
    have := strand_nonzero r c.fresh h (by omega) (by
      rintro k _ hh ⟨z,rfl⟩
      exact ⟨z,ReturnLaw.descent p hn hh,rfl⟩)
    obtain ⟨k,v,hv⟩ := this
    exact ⟨k,v,fun he => hv (DFunLike.congr_fun he 1)⟩
