module
public import OAI.NumberTheory.RankCircuits.Crystal.Stars

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s


/-! Approximate analytic logarithms of curve and zeta. -/

def defect (f : Pt → ℂ) (P Q : Pt) := f (P+Q) - (f P + f Q)

structure Echo (f : Pt → ℂ) : Prop where
  zero : f 0 = 0
  ell : ∀ P ∈ r.sky, E.T.Ell r.sky (defect f P)
  bd : ∀ P ∈ r.sky, ∀ Q ∈ r.sky, v (defect f P Q) ≤ 1

def zoom (f : Pt → ℂ) (i : ℕ) (P : Pt) := f (r.q.val^i • P) / (r.q.val:ℂ)^i

lemma idq (i : ℕ) : v ((r.q.val:ℂ)^i) = ε ^ (16*i) := by
  rw [map_pow,r.vq,pow_mul,r.size]
lemma nzq (i : ℕ) : (r.q.val:ℂ)^i ≠ 0 := by
  exact pow_ne_zero _ (by exact_mod_cast r.q.prop.ne_zero)

variable {r} {P Q A : Pt} {f : Pt → ℂ}

lemma Echo.bound (h : r.Echo f) (hp : ρ P < 1) (hq : ρ Q < 1) :
    v (defect f P Q) ≤ ρ P * ρ Q := by
  rw [←div_one (ρ Q)]
  refine E.ell_schwarz _ r.slack one_pos le_rfl (h.ell P hp)
    (by simp [defect,h.zero]) (fun X hx => ?_) hq
  rw [show defect f P X = defect f X P by unfold defect; rw [add_comm P X,add_comm (f P)]]
  simpa using E.ell_schwarz _ r.slack one_pos le_rfl (h.ell X hx)
    (by simp [defect,h.zero]) (h.bd X hx) hp

lemma Echo.mult (h : r.Echo f) (hp : ρ P < 1) (n : ℕ) :
    v (f (n • P) - n * f P) ≤ ρ P ^ 2 := by
  induction n with
  | zero => simp [h.zero]; exact sq_nonneg _
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,
      show f (n • P + P) - (n+1) * f P =
        defect f (n • P) P + (f (n • P) - n * f P) by unfold defect; ring]
    mist only [ih,h.bound (P:=n • P) (by mist only [hp]) hp]

lemma zoom_exact (hp : P ∈ r.wet) (i : ℕ) :
    ρ (r.q.val^i • P) = v ((r.q.val:ℂ)^i) * ρ P := by
  rw [←Nat.cast_pow]
  change ρ P < ε ^ 8 at hp
  exact E.rho_exact_deep _ (by mist only [hp,r.size,r.small]) _

lemma Echo.err (h : r.Echo f) (hp : P ∈ r.wet) (i : ℕ) :
    v (r.zoom f i P - f P) ≤ 1 := by
  induction i with
  | zero => simp [zoom]
  | succ i ih =>
    suffices v (r.zoom f (i+1) P - r.zoom f i P) ≤ 1 by
      rw [←sub_add_sub_cancel _ (r.zoom f i P)]
      mist only [ih,this] unfold []
    unfold zoom
    rw [pow_succ',mul_smul,pow_succ',
      ← mul_div_mul_left (f (r.q.val^i • P)) _ (show (r.q.val:ℂ) ≠ 0 by exact_mod_cast r.q.prop.ne_zero),
      ← sub_div]
    change ρ P < ε^8 at hp
    mist only [hp,r.small,zoom_exact hp i,
      h.mult (P:=r.q.val^i • P) (by mist only [hp,r.small]) r.q.val,
      r.vq,r.size, r.nzq i]

lemma Echo.add (h : r.Echo f) (hp : P ∈ r.wet) (hq : Q ∈ r.wet) (i : ℕ) :
    r.p.Same (16*i+8) (r.zoom f i (P+Q)) (r.zoom f i P + r.zoom f i Q) := by
  unfold Fog.Same Fog.B zoom
  rw [smul_add,← add_div,← sub_div,r.p.r_add]
  rw [show r.p.r (16*i) = ε^(16*i) from by
    simpa [Fog.r] using zpow_natCast ε (16*i)]
  change v (defect f _ _ / _) ≤ _ * ε ^ (8:ℤ)
  change ρ P < ε^8 at hp
  change ρ Q < ε^8 at hq
  mist only [hp,hq,r.small,zoom_exact hp i,zoom_exact hq i,r.idq i,
    h.bound (P:=r.q.val^i • P) (Q:=r.q.val^i • Q)
      (by mist only [hp,r.small]) (by mist only [hq,r.small])]

lemma Star.echo (h : r.Star A) : r.Echo (r.l A) := by
  have in_sky (P) (hp : P ∈ r.sky) (Q) (hq : Q ∈ r.sky) : P+Q ∈ r.sky := by
    change ρ P < 1 at hp
    change ρ Q < 1 at hq
    change ρ _ < 1
    mist only [hp,hq]
  refine ⟨by simp [l], fun P hp => ?_, fun P hp Q hq => ?_⟩
  · exact ((h.ell_l.translate P (fun X hx => in_sky X hx P hp)).sub
      ((E.T.ell_const (r.l A P)).add h.ell_l)).congr fun X _ => by
        rw [defect,add_comm X P]
  · unfold defect; mist only [h.l_eq hp,h.l_eq hq,h.l_eq (in_sky P hp Q hq)] unfold [defect]

variable (r)

def ice (i : ℕ) (P) := r.zoom (r.l r.beacon) i P / r.s^8

lemma ice_tap (i : ℕ) : r.Tap (r.ice i) := by
  have maps : ∀ t ∈ r.wet, (r.q.val^i) • t ∈ r.sky := by
    intro t ht
    change ρ _ < 1
    mist only [r.in_disk ht]
  constructor
  · apply ell_scale
    unfold zoom
    apply ell_scale
    simpa only [natCast_zsmul] using r.beacon_star.ell_l.pull ((r.q.val^i:ℕ):ℤ)
      (s':=r.wet) (by simpa)
  · intro P hp
    unfold ice zoom
    rw [map_div₀,map_pow,map_div₀,r.beacon_star.l_eq (maps P hp),zoom_exact hp]
    rw [mul_div_cancel_left₀ _ ((map_ne_zero v).mpr (r.nzq i))]

lemma ice_add (hp : P ∈ r.wet) (hq : Q ∈ r.wet) (i : ℕ) :
    r.p.Same (16*i) (r.ice i (P+Q)) (r.ice i P + r.ice i Q) := by
  unfold ice Fog.Same
  rw [← add_div,← sub_div]
  exact (Fog.B.div (r.beacon_star.echo.add hp hq i) (r.p.ts.pow _)).mono (by omega)

def heat (_ : Rain J) (A t) := E.T.zeta (t+A) - E.T.zeta A
def fire (i : ℕ) := r.zoom (r.heat r.beacon) i

def smoke (i : ℕ) (A t) := r.fire i t - r.heat A t

variable {r}

lemma Star.heat (h : r.Star A) : r.Echo (r.heat A) := by
  refine ⟨by simp [Rain.heat], fun P hp => ?_, fun P hp Q hq => ?_⟩
  · refine ((E.T.ell_zeta_sub (P+A) A
      (fun _ ht => r.dry_ne (r.dry_plus ht (r.dry_plus hp h.dry)))
      (fun _ ht => r.dry_ne (r.dry_plus ht h.dry))).sub
        (E.T.ell_const (r.heat A P))).congr ?_
    intro Q _
    rw [← add_assoc,add_comm Q P]
    unfold defect Rain.heat
    ring
  · change ρ P < 1 at hp
    change ρ Q < 1 at hq
    have eq : P+A+(Q+A) = P+Q+A+A := by abel
    have ds : ρ (P+Q+A+A) = 1 := by
      rw [add_assoc]
      exact r.dry_plus (by mist only [hp,hq]) h.twice.dry
    rw [show defect (r.heat A) P Q = E.T.slope (P+A) (Q+A) - E.T.slope (P+Q+A) A by
      unfold defect Rain.heat Theta.slope; rw [eq]; ring]
    mist only [r.slope (r.dry_plus hp h.dry) (r.dry_plus hq h.dry) (eq.symm ▸ ds),
      r.slope (r.dry_plus (P:=P+Q) (by mist only [hp,hq]) h.dry) h.dry ds]

lemma Star.heat_change {B} (h : r.Star A) (k : r.Star B) (hp : ρ P < 1) :
    v (r.heat A P - r.heat B P) ≤ 1 := by
  rcases eq_or_ne A B with rfl|ne
  · simp
  have d : r.Star (A-B) := ⟨(grid _).sub_mem h.1 k.1, sub_ne_zero.mpr ne⟩
  have e : P+B+(A-B) = P+A := by abel
  have e' : B + (A-B) = A := by abel
  rw [show r.heat A P - r.heat B P = E.T.slope (P+B) (A-B) - E.T.slope B (A-B) by
    unfold Rain.heat Theta.slope; rw [e,e']; ring]
  mist only [r.slope (r.dry_plus hp k.dry) d.dry (by rw [e]; exact r.dry_plus hp h.dry),
    r.slope k.dry d.dry (by rw [e']; exact h.dry)]

lemma Star.smoke (h : r.Star A) (i) : r.Drop (r.smoke i A) := by
  constructor
  · have maps (t) (ht : t ∈ r.wet) : ρ (r.q.val^i • t) < 1 := by
      mist only [r.in_disk ht]
    have h₁ := E.T.ell_zeta (s:=r.wet) ((r.q.val^i:ℕ):ℤ) r.beacon A
      (fun t ht => by rw [natCast_zsmul]; exact r.dry_ne (r.dry_plus (maps t ht) r.beacon_star.dry))
      (fun _ ht => r.dry_ne (r.dry_plus (r.in_disk ht) h.dry))
    simp only [natCast_zsmul, Int.cast_natCast] at h₁
    rw [Nat.cast_pow] at h₁
    refine (ell_scale (h₁.sub (E.T.ell_const
      (E.T.zeta r.beacon - (r.q.val:ℂ)^i * E.T.zeta A))) ((r.q.val:ℂ)^i)).congr ?_
    intro t _
    unfold Rain.smoke fire zoom Rain.heat
    rw [div_sub' (r.nzq i)]
    ring
  · intro t ht
    unfold Rain.smoke fire
    rw [←sub_add_sub_cancel _ (r.heat r.beacon t)]
    mist only [r.beacon_star.heat.err ht i, r.beacon_star.heat_change h (r.in_disk ht)]

lemma fire_add (hp : P ∈ r.wet) (hq : Q ∈ r.wet) (i : ℕ) :
    r.p.Same (16*i) (r.fire i (P+Q)) (r.fire i P + r.fire i Q) :=
  (r.beacon_star.heat.add hp hq i).mono (by omega)

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
