/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Span.Voice
public import OAI.NumberTheory.RankCircuits.Pas.Motion.Retie

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096

namespace VF.Arrival
variable {z : Archive} {L T H : Slot} {p : HPrime} {k : ℕˢ}
variable (a : Arrival z L T H p k)
include a

lemma depth_scale :
    hitDepth L T p * L.mu / hitDim L T p =ₐ[gS.v] 1 ∧
    hitDepth' L T p * L.mu / hitDim L T p =ₐ[gS.v] 1 := by
  have u : L.t / T.t =ₐ[gS.v] 0 := by trop only [a.error_low]

  have e : T.a ≤ T.mu / T.nu ∧ T.mu / T.nu ≤ T.b := by
    constructor
    · rw [le_div_iff₀ T.nu_pos,mul_comm]; exact (le_div_iff₀ T.a_pos).mp T.nu_bounds.2
    · rw [div_le_iff₀ T.nu_pos,mul_comm]; exact (div_le_iff₀ T.b_pos).mp T.nu_bounds.1
  have g : T.mu / T.nu / T.a =ₐ[gS.v] 1 ∧ T.mu / T.nu / T.b =ₐ[gS.v] 1 := by
    simp only [AlmostEq]
    rw [div_sub_one T.a_pos.ne',div_sub_one T.b_pos.ne']
    trop only [T.rel_width,e,T.b_le,a.error_low,a.pair.align.ell]
  have m : L.mu = L.t * (T.mu / T.t) := by
    rw [Slot.mu,Slot.mu,a.pair.align.ell]; field_simp [T.t_pos.ne']
  have f :
      hitDepth L T p * L.mu / hitDim L T p = (1 + L.t/T.t) * (T.mu / T.nu / T.a) ∧
      hitDepth' L T p * L.mu / hitDim L T p = (1 - L.t/T.t) * (T.mu / T.nu / T.b) := by
    rw [m,hitDepth,hitDepth',hitDim]
    constructor <;> field_simp [L.t_pos.ne',p.log_pos.ne',T.t_pos.ne']
  rw [f.1,f.2, add_mul,sub_mul]
  trop only [g,u]

local notation "γ" => z.main.G.res gS.v
local notation "Ω" => z.main.G

lemma factor :
    let f := fun x => (Ω).res x * (z.main.X L).volumeUnit / (z.main.Lens L T p).volumeUnit
    f (hitDepth L T p) =ₐ[γ] 1 ∧ f (hitDepth' L T p) =ₐ[γ] 1 := by
  rw [a.unit_lens,a.dim_lens, Station.volume_X L (by trop only [a.good_low])]
  have d : (Ω).Mod (hitDim L T p) := by trop only [a.sized]
  have m : (Ω).Mod L.mu := by trop only [a.good_low]
  have i : ¬(Ω).Tiny (hitDim L T p) := by trop only [a.sized]
  have cast (x) (h : (Ω).Mod x) (e : x * L.mu / hitDim L T p =ₐ[gS.v] 1) :
      (Ω).res x * (Ω).res L.mu / (Ω).res (hitDim L T p) =ₐ[γ] 1 := by
    rw [← Scale.res_mul h m,← Scale.res_div (h.mul m) d i]
    rtrop only [e]
  apply And.intro (cast _ (by trop only [a.pair.depth_mod]) a.depth_scale.1)
  exact cast _ (by trop only [a.pair.low,a.pair.high,a.pair.has]) a.depth_scale.2

end VF.Arrival

namespace Pas

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {U : C.Obj} {V : D.Obj}
variable {X Y : U.Flag} {A B : V.Flag}

lemma nd_le {b : ℝˢ} (hb : G.Mod b) (hx : X.box b) (hy : Y.box b) :
    X.nd Y ≤ 2 * |G.res b| := by
  have h (W : U.Flag) (hw : W.box b) : W.unitPt.norm ≤ |G.res b| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    refine (hw.unitPt hb).norm_sq.trans ?_
    exact mul_le_of_le_one_right (sq_nonneg _) U.mass_unitView_le
  rw [two_mul]
  exact (X.unitPt.d_le _).trans (add_le_add (h _ hx) (h _ hy))

lemma nd_nonneg (X Y : U.Flag) : 0 ≤ X.nd Y := Arena.Pt.d_nonneg ..

lemma nd_mod (g : gS ≤ G) (hx : X.box amplitude) (hy : Y.box amplitude) :
    X.nd Y ≼ₐ[G.res gS.v] 1 := by
  rtrop only [g,nd_le (by trop only [g]) hx hy, nd_nonneg X Y]


lemma acoustic {a b c r : G.R} (hc : 0 < c)
    (l : a * c / V.volumeUnit =ₐ[r] 1) (h : b * c / U.volumeUnit =ₐ[r] 1)
    (m : X.nd Y ≼ₐ[r] 1) (n : A.nd B ≼ₐ[r] 1)
    (raw : a * X.chordSq Y ≤ b * A.chordSq B) :
    X.nd Y ^ 2 ≤ₐ[r] A.nd B ^ 2 := by
  have e : a * c / V.volumeUnit * X.nd Y ^ 2 ≤
      b * c / U.volumeUnit * A.nd B ^ 2 := by
    rw [Flag.nd_sq_chord,Flag.nd_sq_chord,div_mul_div_comm,div_mul_div_comm,
      mul_comm V.volumeUnit,mul_right_comm a,mul_right_comm b]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right raw hc.le)
      (mul_pos U.volumeUnit_pos V.volumeUnit_pos).le
  have x := l.mul_right (show X.nd Y ^ 2 ≼ₐ[r] 1 by trop only [m])
  have y := h.mul_right (show A.nd B ^ 2 ≼ₐ[r] 1 by trop only [n])
  trop only [e,x,y]

lemma Mist.nd_sq {Z W : U.Flag} {r : G.R}
    (h : Mist r X Z) (k : Mist r Y W) (m : X.nd Y ≼ₐ[r] 1) :
    X.nd Y ^ 2 =ₐ[r] Z.nd W ^ 2 := by
  rw [AlmostEq,sq_sub_sq]
  trop only [h.nd k,m]
