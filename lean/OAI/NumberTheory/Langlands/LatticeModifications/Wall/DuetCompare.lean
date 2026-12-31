module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Strike

/-!
# Duets give price comparisons
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace Ordnance
open AG Lab

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {s : Interval} {g : Chord B τ B ρ}
    {c : B.ChartBook ρ} {b' : B.ChartBook τ}
    {ν : b'.Stamp} {ω : c.Stamp}
    {a k : ℂ}

lemma Duet.eq {f : Chord A σ B ρ} {u v}
    (d : Duet c f g s u v)
    {b : A.ChartBook σ} {μ : b.Stamp}
    (ru : u.Reached b) (rv : v.Reached b')
    (l : s.Listener ω)
    (up : b.FromBelow c f.call f.width a μ ω)
    (vp : b'.FromBelow c g.call g.width k ν ω) :
    a * u.price μ = (s.ratio * k) * v.price ν := by
  obtain ⟨x,h,i,j,-,-,m⟩ := d
  have e := l.eq h (i.eligible u.eligible) (j.eligible v.eligible) m
  rwa [ru.price_external up i,rv.price_external vp j,← mul_assoc] at e

lemma Offer.reached_test {b : A.ChartBook σ} {u : A.Offer σ} (h : u.Valid b)
    {V c} (test : u.CanTest V c) (δ) :
    (u.test δ c).Reached b :=
  h.reach δ (test.2.pay h.patrol h.co test.1)


lemma Duets.eq
    {f : Chord (A.usingLabels B.D) σ B ρ}
    {b : (A.usingLabels B.D).ChartBook σ} {μ : b.Stamp} {u v}
    (d : Duets A c f g s u v)
    (hu : u.Valid b) (tm : b.Trusted μ) {F} (pu : u.Receipt μ F)
    (hv : v.Valid b') (tn : b'.Trusted ν) {G} (pv : v.Receipt ν G)
    (l : s.Listener ω)
    (up : b.FromBelow c f.call f.width a μ ω)
    (vp : b'.FromBelow c g.call g.width k ν ω) :
    a • F = (s.ratio * k) • G := by
  obtain ⟨t,h⟩ := d
  apply h.ext
  rintro V co x ⟨ux,vx,h⟩ hx
  exact pu.pair hu tm pv hv tn co ux co vx rfl t fun δ =>
    (h δ).eq (Offer.reached_test hu ux δ) (Offer.reached_test hv vx _) l up vp

end Ordnance

namespace WT.Chamber
open AG AG.Space Ordnance

variable {R : Roster} {S T : Shape R}
    (A : Ordnance S) (B : Ordnance T)
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {d : Dial S σ} {D : Dial T τ} {i : R.I} {j : ℕ}
    [ChowBM R.k] [Biv (Space R.k)]
    [R.Valid] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma compare {e E p q}
    (H : Chamber (A.usingLabels B.D) d i j e p)
    (K : Chamber B D i j E q)
    (C : Canvas B.D)
    {b : B.ChartBook ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ}
    {g : Chord B τ B ρ}
    {s : Interval}
    {L : MarkCH C.rep (S.profile i).word →ₗ[ℂ] MarkCH C.rep (T.profile i).word}
    {a k : ℂ}
    {μ ν ω}
    (t : ((A.usingLabels B.D).alcove d).Trusted μ)
    (u : (B.alcove D).Trusted ν)
    (l : s.Listener (b := b) ω)
    (up : ((A.usingLabels B.D).alcove d).FromBelow b f.call f.width a μ ω)
    (vp : (B.alcove D).FromBelow b g.call g.width k ν ω)
    (duet : ∀ r (x : Input S i r), ∃ (r' : ℕ) (y : Input T i r'),
      (∀ w, L (MarkCH.inject C.rep x w) = MarkCH.inject C.rep y w) ∧
      (∀ o z, p x o → q y z → Duets A b f g s o z))
    (z) :
    a * strike (A := A.usingLabels B.D) C p μ z = s.ratio * k * strike C q ν (L z) := by
  suffices a • strike (A := A.usingLabels B.D) C p μ = ((s.ratio * k) • strike C q ν).comp L from
    DFunLike.congr_fun this z
  refine MarkCH.inject_ext _ fun r x w => ?_
  obtain ⟨r',y,hy,d⟩ := duet r x
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    hy,H.strike_inject (A := A.usingLabels B.D) C t,K.strike_inject C u]
  obtain ⟨o,ho,po⟩ := H.got t x
  obtain ⟨z,hz,pz⟩ := K.got u y
  have e := (d o z ho hz).eq (H.valid _ _ ho) t po (K.valid _ _ hz) u pz l up vp
  have eq := congrArg C.wider e
  rw [map_smul,map_smul] at eq
  exact DFunLike.congr_fun eq w

end WT.Chamber

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
