/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Eyes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

omit [PlaceAPI] in
private lemma approximate {v : z.main.G.R} {x y : ℝˢ}
    (X : gS.Mod x) (Y : gS.Mod y)
    (m : v.val =ₐ[gS.v] x * y) :
    v =ₐ[z.main.G.res gS.v] z.main.G.res x * z.main.G.res y := by
  rw [← Scale.res_mul (by trop) (by trop)]
  rtrop

abbrev film (_S : Stage F ξ ε r) (w) := z.main.arc r.p w r.a r.b

def dens (_S : Stage F ξ ε r) (t) :=
  z.main.G.res ((F.ret y₀).density (t / ε⁻¹))

lemma arc_tag (W : Size w ε) (ha : r.Tag ε i a) :
    z.main.arc r.p w a.a a.b = S.film w :=
  (S.ok W W).arc (ha.aligned w w) ((S.regular W).width z)

include S

lemma range_free (W : Size w ε) :
    (S.film w).range.Free z.main.B (S.rate w) := by
  have o := S.ok W W
  exact z.main.arc_free o.has ((S.regular W).width z) o.pos o.le o.band

lemma density_slot (ha : r.Tag ε i a) (t) :
    ((S.cold a).cut t).dim =ₐ[z.main.G.res gS.v] S.rate (a.t*r.p.log) * S.dens t := by
  have m : gS.Mod a.mu := by trop [S.sound ha]
  rw [S.cut_cold,S.rate_bar ha,dens]
  let u := t / ε⁻¹
  have d := ((F.ret y₀).density_bound u).2.2
  have q := S.dawn.densityY (VF.good_pin (S.sound ha)) m u
  exact approximate m d q

lemma reel_arc (W : Size w ε) (H : Size h ε) (t) :
    VF.mass (z.main.G.res h) ((S.film w).image (S.reel w t))
        =ₐ[z.main.G.res gS.v] z.main.G.res h * (S.rate w * S.dens t) ∧
    (S.film w).image (S.reel w t)
        ⊆ₐ[gS] VF.seen (z.main.G.res h) (S.reel w t) := by
  have o := S.ok W H
  have v : VF.SliceOK r.p r.a r.b := ⟨o.pos,o.le,o.band⟩
  obtain ⟨m,k⟩ := S.dawn.arc_reel (S.inspect H) (S.regular W) v (t / ε⁻¹)
  refine ⟨?_,(LeAt.of_le le_sup_left).trans k⟩
  rw [mul_right_comm, mul_assoc] at m
  rw [mul_left_comm (VF.share _ _ _), ← mul_assoc w] at m
  change (VF.mass _ ((S.film w).image (S.reel w t))).val =ₐ[_] h * (w * r.panelMass * _) at m
  have d := ((F.ret y₀).density_bound (t / ε⁻¹)).2.2
  have g := S.e
  have p := S.mat
  have x := S.xi
  have b : gS.Mod (w*r.panelMass) := by trop only [W,g,p,x]
  rw [rate,dens,← Scale.res_mul]
  · exact approximate (by trop only [H,g]) (by trop only [b,d]) m
  all_goals trop only [b,d]
