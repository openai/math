/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic
public import OAI.NumberTheory.RankCircuits.MW.Kite.Basic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Quad

variable (a : ℝˢ) (ma : G.Mod a)

def tri (G : Scale) (s t : ℝˢ) : G.R :=
  if s < t then 1 else if s > t then 0 else 1/2
@[legal] theorem legal_tri : Legal (tri G) := by unfold tri; legal

/-- Weight = -s on (a,0]. -/
def weight (s : ℝˢ) : G.R := lineInt a 0 (tri G s) ma

@[legal] theorem legal_weight : Legal (weight a ma) := by unfold weight; legal

theorem weight_eq {s} (lo : a < s) (hi : s ≤ 0) :
    weight a ma s = -G.res s := by
  unfold weight
  have ms : G.Mod s := by trop
  have l : (Piece.pulse s 0 ms G.mod_zero 1).integral ≤ lineInt a 0 (tri G s) ma := by
    layer t
    unfold tri
    split_ifs <;> rtrop
  obtain ⟨ε,p,e⟩ := G.exists_tiny
  have m : G.Mod (s-ε) := by trop
  have u : lineInt a 0 (tri G s) ma ≤
      (Piece.pulse (s-ε) 0 m G.mod_zero 1).integral := by
    layer t
    unfold tri
    split_ifs <;> rtrop
  rw [Piece.integral_pulse] at l u
  rtrop


def defect (U : V.Sub) := (V.dim - U.dim) / V.dim

@[legal] theorem legal_defect : Legal (@defect G _ C V) := by unfold defect; legal

theorem tail_lift (X : V.Flag) (U : V.Sub) :
    mom X U - mom X ⊤ = X.lift (fun W => defect (U ⊔ W)) := by
  unfold mom Flag.moment
  layer t
  simp only [top_inf_eq,defect]
  cash only [U.dim_inf_add_sup (X.cut t), U.dim_inf_add_sup ((0 : V.Flag).cut t)]

theorem tail {X : V.Flag} (hx : X.Within a 0) (p : a ≤ 0) (U : V.Sub) :
    mom X U - mom X ⊤ =
      lineInt a 0 (fun t => defect (U ⊔ X.cut t)) ma := by
  rw [tail_lift,lift_neg_window hx p _ ma]; simp [defect]

theorem split (X : V.Flag) (s t) :
    defect (X.cut s ⊔ X.cut t) =
      tri G s t * defect (X.cut s) + tri G t s * defect (X.cut t) := by
  rcases lt_trichotomy s t with h|rfl|h
  · rw [sup_of_le_left (X.antitone h.le)]
    simp [tri,h,not_lt.mpr h.le,gt_iff_lt]
  · rw [sup_idem]
    simp [tri]; cash
  · rw [sup_of_le_right (X.antitone h.le)]
    simp [tri,h,not_lt.mpr h.le,gt_iff_lt]


theorem norm {X : V.Flag} (hx : X.Within a 0) (p : a ≤ 0) :
    dot X X / 2 = lineInt a 0 (fun t => weight a ma t * defect (X.cut t)) ma := by
  rw [dot_lift,lift_neg_window hx p _ ma]
  simp only [tail a ma hx p,weight,lineInt]
  have swap := reval_comm (G.line a 0 ma G.mod_zero) (G.line a 0 ma G.mod_zero)
    (f := fun s t => tri G s t * defect (X.cut s)) (by legal)
  tally_cash only [swap, summed[reval (G.line a 0 ma G.mod_zero)] (fun s =>
    summed[reval (G.line a 0 ma G.mod_zero)] (fun t => split X s t))]

end Quad
end OAI.NumberTheory.RankCircuits.MW
