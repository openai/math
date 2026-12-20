module

public import OAI.NumberTheory.RankCircuits.Freeze.Port
public import OAI.NumberTheory.RankCircuits.Freeze.Refraction
public import OAI.NumberTheory.RankCircuits.SPD.Double

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open SPD Arena


variable {E : EC.Env}

@[internal] def inset (p : HPanel (Dot E)) : HPanel (Port E) :=
  ★(⟨p.a, p.b, p.c.block 1⟩)

theorem inset_ns {p} (b : NS p) : NS (inset (E:=E) p) :=
  b.map' (fun p => ⟨p.a, p.b, p.c.block 1⟩) (by fun_prop) (by standardize; rfl)

variable (p q : HPanel (Dot E))

theorem inset_zero : inset (E:=E) 0 = 0 := by standardize; simp; rfl

theorem inset_swap : inset p.swap = (inset p).swap := by standardize; rfl

theorem inset_d : hdist (inset p) (inset q) = hdist p q := by
  standardize; simp [Panel.dist_eq,Panel.dsq,dsq_block]

theorem inset_view (θ τ) :
    hdist ((inset p).chamber θ) ((inset q).chamber τ) = hdist (p.chamber θ) (q.chamber τ) := by
  standardize; simp [Chamber.dist_eq,Chamber.dsq,Panel.chamber,dsq_block]

theorem inset_price (x : Dot E → ℝ) :
    (inset p).price (std (Sum.elim x 0)) = p.price (std x) := by
  standardize; simp [Panel.price,eval_block]

theorem inset_flow (x : Dot E → ℝ) (t) :
    inset (p.flow (std x) t) = (inset p).flow (std (Sum.elim x 0)) t := by
  standardize; simp [Panel.flow,arrow_block]

variable {g : Scale} {A : Arena g} {V : A.Obj} {Y : HPanel (Port E) → V.Pt}

theorem mirror_inset (h : HMirror Y) : HMirror (fun p => Y (inset p)) := by
  intro p q b c
  rw [← inset_d]
  exact h (inset_ns b) (inset_ns c)

theorem calibrated_inset {J : Loss V} {x : Dot E → ℝ}
    (h : HCalibrated Y (std (Sum.elim x 0)) J) :
    HCalibrated (fun p => Y (inset p)) (std x) J where
  matches_price _ b := by rw [← inset_price]; exact h.matches_price (inset_ns b)
  supports _ b _ u e l := by rw [inset_flow,← inset_price]; exact h.supports (inset_ns b) u e l

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
