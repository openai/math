/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Keel.Slim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


def span (z : Archive) (p : Param) : ℝ :=
  z.rankR * Real.exp (p.v+p.c)

lemma reach_std (z : Archive) (p : Param) :
    flaw z (std p) = std (coarseK z.E * span z p) := by
  have c : (p.panel (Dot z.E)).swap.charge = span z p := by
    change (Panel.diag _ _ (fun _ => _)).charge = _
    rw [Panel.charge_const]
    simp [span,Dot,Archive.rankR,Param.panel]
  rw [← c]
  unfold flaw
  standardize
  rfl

def tab (z : Archive) (p : Param) (e r : ℝ) :=
  2 * coarseK z.E ^ 2 * span z p * r^2 / e

lemma tab_limp (z : Archive) (p : Param) {e : ℝ} (he : 0 < e) :
    tab z p e p.θ ≤
    2 * coarseK z.E ^ 2 * Param.J z.rankR p / e := by
  rw [Param.J_eq,Param.L,tab,span]
  apply div_le_div_of_nonneg_right _ he.le
  have : 0 ≤ z.rankR * Real.exp (p.h + p.c) :=
    mul_nonneg z.rankR_pos.le (Real.exp_pos _).le
  cash


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {p : Param} {k l : Steps z} {v w e : ℝ}


lemma corrective (p : Param) (a : Rig F s k) (b : Rig F s l)
    (h : faces s k v) (j : faces s l w)
    {x} (zipped : Breeze F s x) (he : 0 < e) :
    ∃ (u : (z.main.X s).Aut) (c : ℝˢ),
      Capped ((u • tack F s (std p) k x).nd₁ (tack F s (std p) l x)) (e/2) ∧
      z.main.Freight s u.hom (c * s.mu) ∧
      HasSt c (tab z p e (w-v)) := by
  have ck := coarseK_pos z.E
  have cp : 0 < span z p := mul_pos z.rankR_pos (Real.exp_pos _)
  let δ := e / (2 * (coarseK z.E * span z p))
  have q : 0 < δ := by unfold δ; positivity
  have d : Kindling (std δ) := by trop only [show 0 < std δ from by standardize; exact q]
  obtain ⟨i,peak⟩ := peak_exists Classical.ofNonempty s (l-k)
  have ang : HasSt (phase s.a ((l-k) i)) (w-v) := by
    rw [Arr.sub_apply,phase_sub]
    exact (j i).sub (h i)
  refine ⟨_,_,?_,(b.sub a).freight d peak (by xtrop only [ang]),?_⟩
  · refine Capped.down (Capped.st ?_) (girder_cross (ns_std p) a b zipped d)
    have zt : flaw z (std p) * std δ = std (e/2) := by
      rw [reach_std]
      standardize
      unfold δ
      field_simp
    rw [zt]
    xrtrop

  · rw [show tab z p e (w-v) = coarseK z.E * (w-v)^2 / δ by
      unfold tab δ; field_simp]
    unfold fee
    rw [sq_abs]
    exact HasSt.div (HasSt.mul (by trop) (ang.pow 2)) (by trop) q.ne'


abbrev pullX {S : NSA.Obj.{0}} (s : Slot) (x : ℝ) : Paint S :=
  iconst S (std x * hsqrt s.a)

omit [PlaceAPI] in
lemma pull_agree (x : ℝ) (h : faces s k (v-x)) :
    Agree s k (pullX s x) (pullX s v) := by
  intro i
  rw [iconst_apply,iconst_apply]
  have eq : std (v-x) = std v - std x := by standardize; rfl
  have t : phase s.a (k i) - (std v - std x) ≺ 1 := by xtrop only [eq,h i]
  rw [show (k i : ℝˢ)/shearBase + std x * hsqrt s.a - std v * hsqrt s.a =
      (phase s.a (k i) - (std v - std x))*hsqrt s.a from by
    have p : 0 < hsqrt s.a := by xtrop
    unfold phase
    rw [sub_mul, div_mul_cancel₀ _ p.ne']
    ring]
  xtrop only [t]

variable [Keeps z] [SQ.Passage] [SQ.PassagePlus]

lemma gauge (pas : F.PAS) (port : F.PortEnd) (h : taut s)
    (p : Param) (a : Rig F s k) (b : Rig F s l)
    (hk : faces s k v) (hl : faces s l w)
    (signal x y : ℝ) (he : 0 < e) :
    Gauge (z.torque.body s 0)
      (tack F s (std p) k (pullX s x)).unitPt
      (tack F s (std p) l (pullX s y)).unitPt
      e (tab z p e (signal-x-v) + tab z p e (signal-y-w)) := by
  obtain ⟨m,f,c,sale,bit,L,R⟩ := head F h (signal-x) (signal-y)
  have zips (x) : Breeze F s (pullX s x) := .const F a.good (by xtrop)
  obtain ⟨_,_,lu,fr,ca⟩ := corrective p a c.left hk L (zips x) he
  obtain ⟨_,_,rv,gs,db⟩ := corrective p b c.right hl R (zips y) he
  apply c.fly.gauge F.torch lu rv _ h.2 sale fr ca gs db
  have free {A} (u : HP z.Spect A) x : hpFree u (pullX s x) := by standardize; intro; intros; rfl
  apply c.sew port (ns_std p) (zips x) (zips y) (free ..) (free ..) _
    (pull_agree x L) (pull_agree y R)
  apply fair pas port h.1 (ns_std p) c.line ((zips x).join c.orth (zips y))
  intro u b m
  rw [bit]
  exact Bit.free_join (m.symm.sub_right _) (free ..) (free ..)
