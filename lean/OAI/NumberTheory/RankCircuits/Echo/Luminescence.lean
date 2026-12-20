/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Optical
public import OAI.NumberTheory.RankCircuits.Weave.Arcs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

/-- Slot flag receiving all source evaluations. -/
def Receives (k : Setup z) (s : Slot) (Z : k.space.Flag) (V : (z.X s).Flag) :=
  ∀ t v, k.Filament v → (z.ev s v).image (k.source v (Z.cut t)) ⊆ₐ[k.f] V.cut t

theorem Portrait.receives [Soundness] [Tight] {s Z V C}
    (b : k.Portrait s Z V) (hs : s.Good k.f) (j : k.CleanFlag C Z) : k.Receives s Z V :=
  fun t _ h => (b.cut t).ev_source hs (j.cut t) h.1 h.2

theorem Receives.arc {s u Z V} (r : k.Receives s Z V)
    (hs : z.Live s) (hu : u ≤ s) :
    k.Receives u Z (z.arcFlags s u V) := by
  intro t v h
  rw [←z.res_ev hs hu h.width, Hom.image_comp, z.cut_arcFlags hs hu]
  exact (r t v h).im _

/-- The contact-image guarantee, at every compatible aperture. -/
def Illuminates (k : Setup z) (p : HPrime) (w : ℝˢ) (Z : k.space.Flag)
    (I : (fieldOf z p w 1).Flag) :=
  ∀ ⦃s V⦄, k.Receives s Z V → ∀ ⦃a b h⦄
    (r : Fits (Aperture.mk p a b w h) z s)
    (l : (Aperture.mk p a b w h).depth z ≤ barLength z 1),
    ∀ t, (r.ok.panelBar l).image (I.cut t) ⊆ₐ[k.f] (Aperture.mk p a b w h).φCut z s (V.cut t)


variable {p : HPrime} {w : ℝˢ}

theorem Scroll.illuminates (u : Scroll k p w) {Z} (hz : k.FixedFlag Z)
    {i} (hi : i < u.n) :
    k.Illuminates p w Z (((u.step hi).contact 1).map ((u.draw (i+1)).map Z)) := by
  intro s V v a b h r l t
  have e := (((u.restart (i+1) (hz.cut t)).1.weaken_eye (show k.f ≤ k.J by trop)).im
    (z.ev s _)).trans (v t _ (u.filament _))
  rw [CutMap.cut_map, CutMap.cut_map, Sub.leAt_eye]
  have le := r.contact_leak (u.step hi) l (u.draw (i+1) (Z.cut t)) (V.cut t)
  have m : barLength z 1 = 1 := by unfold barLength Scale.res'; xrtrop
  xrtrop only [le,e.tiny,m]


/-- Section charge lemma. Total discrepancy in projected digits is
paid for from global cost, minus the section cost of some flag in
the box. Depth normalized to one. -/
theorem Pilot.rebate [Tight] {X A} (g : k.Pilot w X A)
    (hp : z.Has p) (wp : 0 < w) (wm : k.f.Mod w) (wr : k.f.Mod w⁻¹)
    {c : z.G.R} (cn : 0 ≤ c) (cm : k.f.Mod c)
    {C Z} (clean : k.CleanFlag C Z) {B} (box : Z.box B) :
    ∃ (I : (fieldOf z p w 1).Flag) (F : (z.V w).Flag),
      I.box B ∧ F.box B ∧ k.Illuminates p w Z I ∧
      -(z.sec w).dg F / z.G.res w + c * F.nd A ^ 2 + (Z.ntr - I.tr / z.G.res w)
        ≤ₐ[z.G.res k.f.v]
      k.height Z + c * Z.nd X ^ 2 := by
  obtain ⟨u⟩ := Scroll.exists_scroll hp wp wm wr
  obtain ⟨i,hi,s⟩ := u.score_slope g clean cn cm
  have step := u.score_step g clean cn cm hi
  dsimp only at step
  refine ⟨_, (u.step hi).headGrade.map ((u.draw (i+1)).map Z),
    ?_, ?_, u.illuminates clean.fixed hi, ?_⟩
  · exact (box.map _).map _
  · exact (box.map _).map _
  · rw [Flag.nd_sq, Obj.volumeUnit_eq _ (by rtrop [z.dim_V u.fwidth.width]),
       z.dim_V u.fwidth.width]
    have wpos : 0 < z.G.res w := by rtrop
    have m : (z.G.res w)⁻¹ ≼ₐ[z.G.res k.f.v] 1 := by rtrop
    xtrop -triggers only [step,s,wpos,m]

end OAI.NumberTheory.RankCircuits.SQ.Setup
