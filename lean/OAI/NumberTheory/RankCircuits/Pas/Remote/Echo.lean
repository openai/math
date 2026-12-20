/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Span.Radar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096

namespace Pas
variable (z : Archive)

def echo (q r : Param) (x : ℝ) :=
  Param.ρ z.rankR (q.shear (x - (q.θ - r.θ))) r

def slopeCost (q : Param) := Real.sqrt (2*Real.exp (q.v-q.h))
lemma slopeCost_nn (q) : 0 ≤ slopeCost q := Real.sqrt_nonneg _

lemma echo_speed (q : Param) (x : ℝ) : echo z q q x ≤ slopeCost q * |x| := by
  rw [echo,sub_self,sub_zero,Param.ρ_comm,slopeCost,← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (by positivity),Param.ρ]
  exact Real.sqrt_le_sqrt (Param.dsq_shear_le ..)

lemma echo_angle (q r : Param) : echo z q r (q.θ-r.θ) = Param.ρ z.rankR q r := by
  simp [echo]

lemma echo_zero (q : Param) : echo z q q 0 = 0 := by simp [echo]

lemma echo_chamber (q r : HParam) (x : ℝˢ) :
    hdist ((q.dome z.E).chamber x) ((r.dome z.E).chamber 0) =
    HParam.ρ (std z.rankR) (q.shear (x-(q.θ-r.θ))) r := by
  standardize
  rw [Chamber.dist_eq]

  rw [← Param.dsq_shear _ _ _ (-r.θ), Param.shear_shear,
      show z.rankR = Fintype.card (Dot z.E) by simp [Archive.rankR,Dot],
      ← Param.dsq_chamber]
  simp only [Param.panel_shear]
  simp only [Param.shear]
  ring_nf

variable {q r : HParam} {a b : Param}

lemma echo_near (hq : Near q a) (hr : Near r b)
    {x : ℝˢ} {y : ℝ} (hx : HasSt x y) :
    HasSt (hdist ((q.dome z.E).chamber x) ((r.dome z.E).chamber 0))
      (echo z a b y) := by
  rw [echo_chamber]
  apply HParam.ρ_near (.of_std _) _ hr
  exact HParam.shear_near hq (hx.sub (((HParam.near_iff.mp hq).2.2.1).sub
    ((HParam.near_iff.mp hr).2.2.1)))

end Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive}
open Shore
variable {F : Cab z} {s : Slot} {p : HPrime} {q r : HParam}
variable {a b : Param} {x : ℝ} {k : ℤˢ}

local notation "Ω" => z.main.G


lemma echo_low (F : Cab z) (hs : Low s) (hq : Near q a) (hr : Near r b)
    (hk : HasSt (phase s.a k) x) :
    (F.torch.gun s (iconst _ k) • F.lamp s q).nd (F.lamp s r) ≤ₐ[2]
      (Ω).ofReal (echo z a b x) := by
  have h := F.remote hs (q.ns_dome _ ⟨_,hq⟩) (r.ns_dome _ ⟨_,hr⟩) k hk.bdd
  have c : (F.torch.gun s (iconst _ k) • F.lamp s q).nd (F.lamp s r) ≤ₐ[2]
      (Ω).res (hdist ((q.dome z.E).chamber (phase s.a k)) ((r.dome z.E).chamber 0)) := by
    unfold Torch.dock Arena.Obj.act Flare.pt display at h
    rw [Arena.Obj.move_project] at h
    exact h
  rtrop only [c,echo_near z hq hr hk]
