/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Close.Wake
public import OAI.NumberTheory.RankCircuits.Pas.PFSeam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096

namespace Assembly.Cab
variable [PlaceAPI] [SQ.Passage]
open Shore
variable {z : Archive} {s t : Slot} {F : Cab z} {p : HPrime}
variable {q r : HParam} {a b : Param}
variable {x : ℝˢ} {j : ℤˢ}
local notation "Ω" => z.main.G


variable (F)

theorem portEnd : F.PortEnd := by
  intro s hs hn q hq
  obtain ⟨S,k,c⟩ := F.catches hs hn hq
  refine ⟨S,k,?_⟩
  intro p hp e u fare x j hx d fade
  have thin : Thin volLong p e := by trop only [u]
  have h := (c p hp).sonar range_long thin fare
  trop only [h.glide_match thin hx d fade]


omit [SQ.Passage] in
private lemma diagonalize (hs : s.Good gS) (hq : NS q) (hr : NS r) :
    (F.orbit s q).nd (F.orbit s r) =ₐ[2]
    (F.move s ((q.θ-r.θ)*hsqrt s.a) q).nd (F.lamp s r) := by
  rw [← nd_smul (F.move ..) _ (F.glide s (r.θ*hsqrt s.a))]
  apply Mist.nd _ (.refl _)
  have q' := (HParam.ns_iff.mp hq).2.2.1
  have r' := (HParam.ns_iff.mp hr).2.2.1
  unfold orbit
  apply Mist.symm
  exact (F.skid_glide hs hq (by trop only [hs,r']) (by trop only [hs,q',r'])
    (by rw [sub_mul]; trop only)).mono (by trop only)


theorem pas : F.PAS where
  compose := F.lamp_compose
  upper {s q r} hs hn hq hr := by
    apply (F.diagonalize hs hq hr).le.trans
    obtain ⟨a,c⟩ := hq
    obtain ⟨b,d⟩ := hr
    have u := (HParam.near_iff.mp c).2.2.1.sub (HParam.near_iff.mp d).2.2.1
    have g := F.choose_echo hs hn c d (x:=(q.θ-r.θ)*hsqrt s.a) (y:=a.θ-b.θ)
      (by rw [mul_div_cancel_right₀ _ (by trop only)]; exact u)
    rw [echo_angle] at g
    rtrop only [g,HParam.ρ_near (.of_std z.rankR) c d]
  thicker {s t q r} hs ht ha hb hn le hq hr := by
    refine (F.diagonalize hs hq hr).le.trans (AlmostLE.trans ?_ (F.diagonalize ht hq hr).symm.le)
    rw [← ha]
    have band : s.I = t.I := by standardize with ha hb; ext <;> assumption
    exact F.choose_thicker hs hn ht band le hq hr
      (by trop only [(HParam.ns_iff.mp hq).2.2.1,(HParam.ns_iff.mp hr).2.2.1])
