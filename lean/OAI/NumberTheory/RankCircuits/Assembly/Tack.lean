/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Swell

public import OAI.NumberTheory.RankCircuits.Assembly.Zephyr
public import OAI.NumberTheory.RankCircuits.NSA.Whisk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param ScaleSeq Filter
open scoped Whisk

section
omit [PlaceAPI]

open Cardinal in
instance : Common (fixed Param) := ⟨by
  standardize
  have e : Function.Injective (fun p : Param => (p.h,p.v,p.θ,p.c)) := by
    intro p q h; simp at h; ext <;> tauto
  exact (mk_le_of_injective e).trans (by simp [mk_prod,mk_real])⟩

/-- Coordinates limited at given scale. -/
@[trop_unfold] def MCoords (ω : ℝˢ) (p : HParam) :=
  p.h ≼ₐ[ω] 1 ∧ p.v ≼ₐ[ω] 1 ∧ p.θ ≼ₐ[ω] 1 ∧ p.c ≼ₐ[ω] 1

theorem mcoords (ω) {p : HParam} (hp : NS p) : MCoords ω p := by
  rw [HParam.ns_iff] at hp
  trop

/-- Frequency is moderate with moderate inverse. -/
@[trop_unfold] def MF (ω : ℝˢ) (s : Slot) :=
  s.a ≼ₐ[ω] 1 ∧ 1 ≼ₐ[ω] s.a

/-- Fine width and thickness above thread; width on thread scale. -/
@[trop_unfold] def Tack (ω : ℝˢ) (s : Slot) :=
  s.Good gS ∧ MF ω s ∧ s.ell ≼ thread ∧ thread ≼ s.ell ∧ thread ≤ s.t

end

namespace Cab

variable {F : Cab z} {s : Slot} {p q : HParam} {a b : Param}

theorem PAS.near_sky (r : F.PAS) (h : LeanBand s) (hp : Near p a) :
    (F.orbit s p).unitPt.d (F.sky s a) ≺ 1 := by
  have e := HParam.ρ_near (.of_std z.rankR) hp (near_std a)
  simp only [Param.ρ_self] at e
  unfold sky
  unfold HasSt at e
  rw [EmbedStd.zero] at e
  have m : z.main.G.res (HParam.ρ (std z.rankR) p (std a)) ≺ 1 := by rtrop only [e]
  trop only [r.upper h.1 h.2 (show NS p from ⟨_,hp⟩) (ns_std a),m]


theorem PAS.near (r : F.PAS) (h : LeanBand s) (sh : Sheet z.rankR (F.sky s))
    (hp : Near p a) (hq : Near q b) :
    HasSt ((F.orbit s p).nd (F.orbit s q)) (ρ z.rankR a b) := by
  trop only [r.near_sky h hp,r.near_sky h hq,sh a b,
    (F.orbit s p).unitPt.abs_d_sub_pair (F.sky s a) (F.orbit s q).unitPt (F.sky s b)]

theorem PAS.exact (r : F.PAS) (h : LeanBand s) (sh : Sheet z.rankR (F.sky s))
    (hp : NS p) (hq : NS q) :
    ((F.orbit s p).nd (F.orbit s q)).val =ₐ[2] HParam.ρ (std z.rankR) p q := by
  obtain ⟨_,a⟩ := hp
  obtain ⟨_,b⟩ := hq
  exact AlmostEq.trans (HasSt.val.mpr (r.near h sh a b))
    (AlmostEq.symm (HParam.ρ_near (.of_std z.rankR) a b))


variable [SQ.Passage] [SQ.PassagePlus]

theorem Lit.spread (r : F.Lit) :
    ∀ᶠ ω in Swell, ∀ s : Slot, ∀ p q, MF ω s → (s.ell ≼ₐ[ω] thread) → (thread ≼ₐ[ω] s.ell) →
    s.t = thread → MCoords ω p → MCoords ω q →
    ((F.orbit s p).nd (F.orbit s q)).val =ₐ[ω] HParam.ρ (std z.rankR) p q := by
  have hG : ⊥ < Camp.main.G := by trop only
  unfold MF MCoords
  apply swPair
  apply swPair
  apply swIntro
  intro f
  whisk
  intro i a b c d hp hq
  have n : Needle (ifst (ifst (f i))) := ⟨a.1,a.2,b,c,d⟩
  exact r.pas.exact (by trop [n.good]) (r.needle n)
    (HParam.ns_iff.mpr hp) (HParam.ns_iff.mpr hq)


theorem Lit.tack (r : F.Lit) :
    ∀ᶠ ω in Swell, ∀ s, Tack ω s → Sheet z.rankR (F.sky s) := by
  filter_upwards [r.spread] with ω e
  intro s h p q
  rcases h with ⟨gs,m,b,c,d⟩
  let k := Slot.mk s.I thread (by trop only) s.b_le
  have i : k.I = s.I := Slot.I_mk ..
  have j : k.t = thread := Slot.t_mk ..
  have a : k.a = s.a := congrArg HB.a i
  have w : k.ell = s.ell := congrArg HB.ell i
  have gk : k.Good gS := by trop
  have sharp : HasSt ((F.sky k p).d (F.sky k q)) (ρ z.rankR p q) := by
    apply HasSt.val.mp
    unfold sky
    have e₁ := e k _ _ (by trop) (by trop) (by trop) j
      (mcoords ω (ns_std p)) (mcoords ω (ns_std q))
    rw [show HParam.ρ (std z.rankR) (std p) (std q) = std (ρ z.rankR p q) by standardize; rfl] at e₁
    trop only [e₁]
  exact AlmostLE.antisymm (r.pas.short (by trop) p q)
    ((AlmostEq.symm sharp).le.trans (r.pas.thicker gk gs a (congrArg HB.b i)
      (by trop) (j.trans_le d) (ns_std p) (ns_std q)))
