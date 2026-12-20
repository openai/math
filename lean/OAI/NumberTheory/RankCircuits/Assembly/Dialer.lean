/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Hoard
public import OAI.NumberTheory.RankCircuits.Assembly.Note
public import OAI.NumberTheory.RankCircuits.Assembly.SectorArc

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq Param Filter

/-- Reference mesh for wide radial slants. -/
def wing : Dial := ⟨QN 60000, by trop only, by rw [testable_iff_card,hcard_hFin]; trop⟩

@[trop_unfold] abbrev feather := (Q 60000)⁻¹

variable (q : Strip) {ε : ℝˢ}

section
omit [PlaceAPI]

lemma wing_n : (wing.n : ℝˢ) = Q 60000 := rfl

lemma wing_nonempty : Nonempty wing.Arc := by
  have p : 0 < (wing.n:ℝˢ) := by trop only [wing_n]
  unfold Dial.Arc
  generalize wing.n = k at *
  suffices ∃ i : HFin k, True from ⟨this.choose⟩
  standardize with p
  exact ⟨⟨0,by exact_mod_cast p⟩,trivial⟩

lemma Pace.site (p : Pace ε) : (q.slot ε).Good deskScale :=
  q.slot_good p.1 (by trop only [p]) (by trop only [p])

lemma Pace.rib (p : Pace ε) (a : wing.Arc) : Treble feather ((q.slot ε).sector a) := by
  have n := q.s_pos
  shadow_part ℝˢ at n
  refine ⟨Slot.sector_good _ (by trop only [p.site q]) (by trop only [wing_n]) a, ?_⟩
  trop only [(q.slot ε).sector_posn a,q.slot_a ε,n,(q.slot ε).sector_ell a,wing_n]

lemma Strip.arc_freq (a : wing.Arc) :
    ((q.slot ε).sector a).a = (q.arc wing a).a := by
  rw [Slot.a,q.sector_I]

variable {p p' : Param}

lemma Strip.near_slant {w} (h : w ≺ 1) (p) (a) :
    Near (q.slant wing p w a) p := by
  simpa [Strip.slant] using HParam.shear_near (near_std p) (q.bias_zero wing h a)

lemma Strip.slant_reduce (r : ℝˢ) (p p') (w w') (a) :
    HParam.dsq r (q.slant wing p w a) (q.slant wing p' w' a) =
    HParam.dsq r (q.slant wing p (w-w') a) (std p') := by
  unfold Strip.slant
  rw [show q.bias wing (w-w') a = q.bias wing w a - q.bias wing w' a from sub_div ..]
  generalize q.bias wing w a = k
  generalize q.bias wing w' a = k'
  standardize
  rw [←dsq_shear _ _ _ (-k'),shear_shear,shear_shear,add_neg_cancel,shear_zero]
  rfl

lemma Strip.curve_zero (r p p') :
    q.curve wing r 0 p p' = std (dsq r p p') := by
  unfold Strip.curve
  have h (a) : HParam.dsq (std r) (q.slant wing p 0 a) (std p') = std (dsq r p p') := by
    rw [Strip.slant,Strip.bias,zero_div]
    standardize
    rw [shear_zero]
  simp_rw [h]
  exact hexpect_const ..

end

namespace Cab

/-- Radial precision packet. -/
structure Flight (F : Cab z) (ε : ℝˢ) : Prop where
  pace : Pace ε
  tone : F.Tone feather ε

lemma Lit.flight [SQ.Passage] [SQ.PassagePlus] {F : Cab z} (r : F.Lit) :
    ∀ᶠ ε in Slow, F.Flight ε :=
  (slow_pace.and (r.tone (by trop only))).mono (fun _ h => ⟨h.1,h.2⟩)

lemma orbit_slant (F : Cab z) (p : Param) (hp : p.θ = 0) (w) (a : wing.Arc) :
    F.orbit ((q.slot ε).sector a) (q.slant wing p w a) =
      F.move ((q.slot ε).sector a) w (std p) := by
  rw [Strip.slant,F.orbit_shear,show HParam.θ (std p) = 0 by standardize; exact hp,
    zero_mul,add_zero,Strip.bias, ← q.arc_freq (ε:=ε),div_mul_cancel₀]
  have h := ((q.slot ε).sector a).a_pos
  standardize with h
  exact (Real.sqrt_pos.mpr h).ne'

variable {F : Cab z}

lemma Flight.pair (f : F.Flight ε) (p p' : Param) (hp : p.θ = 0) (hp' : p'.θ = 0)
    {w w'} (h : w ≺ 1) (h' : w' ≺ 1) :
    (F.move (q.slot ε) w (std p)).nd (F.move (q.slot ε) w' (std p')) ^ 2
      =ₐ[(z.main.G.res ε)⁻¹] z.main.G.res (q.curve wing z.rankR (w-w') p p') := by
  let A := fun s => F.move s w (std p)
  let B := fun s => F.move s w' (std p')
  let d := fun s => (A s).nd (B s)^2
  let k := fun a => HParam.dsq (std z.rankR) (q.slant wing p (w-w') a) (std p')
  have km (a) : z.main.G.Mod (k a) := by
    have t : HasSt (k a) (dsq z.rankR p p') :=
      HParam.dsq_near (.of_std _) (q.near_slant (by trop only [h,h']) p a) (near_std _)
    trop only [t]
  have : Nonempty (HFin wing.n) := wing_nonempty
  have pool : d (q.slot ε) =ₐ[z.main.G.res gS.v]
      ravg (fun a : HFin wing.n => d ((q.slot ε).sector a)) :=
    (F.project_move (ns_std p) w).squared (F.project_move (ns_std p') w')
      (by trop only [f.pace.site q]) (by trop only [wing_n])
  change d (q.slot ε) =ₐ[_] z.main.G.res (hexpect wing.law k)
  refine AlmostEq.trans (by rtrop only [pool,f.pace] :
    d (q.slot ε) =ₐ[(z.main.G.res ε)⁻¹]
      ravg (fun a : HFin wing.n => d ((q.slot ε).sector a))) ?_
  have kl : Legal k := by unfold k; legal
  unfold hexpect
  rw [← reval_res _ kl km]
  change _ =ₐ[_] ravg (fun a : HFin wing.n => z.main.G.res (k a))
  apply means_close (by unfold d A B; legal) (Scale.legal_res_of_mod kl km)
  intro a
  have t : (d ((q.slot ε).sector a)).val =ₐ[ε⁻¹] k a := by
    have u := f.tone.orbit (f.pace.rib q a) _ _
      ⟨p,q.near_slant h p a⟩ ⟨p',q.near_slant h' p' a⟩
    rw [orbit_slant q F p hp,orbit_slant q F p' hp',q.slant_reduce] at u
    exact u
  rtrop only [t,f.pace,km a]

theorem Flight.swept (f : F.Flight ε) (G : Gear z.rankR) :
    Swept q wing G (z.main.G.res ε) ε
      (fun v => (F.lamp (q.slot ε) (std (G.east v))).unitPt)
      (fun v => (F.lamp (q.slot ε) (std (y v))).unitPt)
      (F.move (q.slot ε) ε (std (G.east 0))).unitPt := by
  have live : z.main.Live (q.slot ε) := by trop only [f.pace.site q]
  have zero : (0:ℝˢ) ≺ 1 := by trop only
  refine ⟨z.rankR_pos,by rtrop only [f.pace],by rtrop only [f.pace],
    ?_,?_,?_,?_⟩
  · rw [HasSt, EmbedStd.one]
    rw [AlmostEq,div_sub_one (by rtrop only [f.pace])]
    rtrop only [f.pace]
  · intro v
    have t := Flight.pair q f (G.east 0) (G.east v) rfl rfl f.tone.tiny zero
    rw [F.move_zero live,sub_zero] at t
    exact t
  · intro v
    have t := Flight.pair q f (G.east 0) (y v) rfl rfl f.tone.tiny zero
    rw [F.move_zero live,sub_zero] at t
    exact t
  · intro v
    rw [Arena.Pt.d_comm]
    have t := Flight.pair q f (G.east v) (y v) rfl rfl zero zero
    rw [F.move_zero live,F.move_zero live,sub_zero,q.curve_zero,Scale.res_std] at t
    exact t
