module
public import OAI.NumberTheory.RankCircuits.Crystal.Primitive
public import OAI.NumberTheory.RankCircuits.Crystal.Drops

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

variable {P Q A : Pt}

lemma dry_ne (h : ρ P = 1) : P ≠ 0 := by mist only [h]

lemma dry_plus (hp : ρ P < 1) (hq : ρ Q = 1) : ρ (P + Q) = 1 := by mist only [hp,hq]

lemma chord (hp : ρ P = 1) (hq : ρ Q = 1) :
    v (E.T.x P - E.T.x Q) = ρ (P+Q) * ρ (P-Q) := by
  simpa [show ∀ R, E.delta r.w R = ρ R from E.delta_good _ r.good,hp,hq]
    using E.chordal r.w (r.dry_ne hp) (r.dry_ne hq)

lemma slope (hp : ρ P = 1) (hq : ρ Q = 1) (hs : ρ (P+Q) = 1) :
    v (E.T.slope P Q) ≤ 1 := by
  mist only [E.slope_exact _ hp hq (r.dry_ne hs),hs]

def Star (_ : Rain J) (A : Pt) := A ∈ grid J.d ∧ A ≠ 0

variable {r}

lemma Star.dry (h : r.Star A) : ρ A = 1 :=
  r.dry (gridL ⟨_,h.1⟩) h.2

lemma Star.twice (h : r.Star A) : r.Star (A+A) := by
  refine ⟨(grid _).add_mem h.1 h.1, fun e => h.2 ?_⟩
  exact Sheet.common_zero (mem_grid.mp h.1) (show (2:ℕ) • A = 0 by simpa [two_smul])
    J.d_odd.coprime_two_right

variable (r)

lemma star_exists : ∃ A, r.Star A := by
  have : Nontrivial (Grid J.d) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Grid.card]
    exact one_lt_pow₀ (lt_of_lt_of_le (by decide) J.d_large) (by decide))
  obtain ⟨x,hx⟩ := exists_ne (0 : Grid J.d)
  exact ⟨x.val,x.property, fun e => hx (Subtype.ext e)⟩

def beacon : Pt := r.star_exists.choose
lemma beacon_star : r.Star r.beacon := r.star_exists.choose_spec

/-! ## Shifted coordinates -/

def l (_ : Rain J) (A t : Pt) := E.T.x (t+A) - E.T.x A

def key (A t : Pt) := r.l A t / r.s^8

abbrev sky : Set Pt := {P | ρ P < 1}

variable {r}

lemma ell_xy (h : ρ A = 1) :
    E.T.Ell r.sky (fun t => E.T.x (t+A)) ∧ E.T.Ell r.sky (fun t => E.T.y (t+A)) := by
  let g : ∀ x : Pt, x ∈ {p | p ≠ 0} → x ≠ 0 := fun _ hx => hx
  let add : ∀ t ∈ r.sky, t+A ∈ {p | p ≠ 0} :=
    fun _ ht => r.dry_ne (r.dry_plus ht h)
  exact ⟨(E.T.ell_x g).translate A add,(E.T.ell_y g).translate A add⟩

lemma dry_xy (h : ρ A = 1) :
    r.Drop (fun t => E.T.x (t+A)) ∧ r.Drop (fun t => E.T.y (t+A)) := by
  have sub : r.wet ⊆ r.sky := fun _ => r.in_disk
  exact ⟨⟨(ell_xy h).1.restrict sub, fun _ ht =>
    (E.xy_int _ (r.dry_plus (sub ht) h)).1⟩,
    ⟨(ell_xy h).2.restrict sub, fun _ ht =>
      (E.xy_int _ (r.dry_plus (sub ht) h)).2⟩⟩

lemma Star.l_eq (h : r.Star A) (hp : ρ P < 1) : v (r.l A P) = ρ P := by
  rw [l,r.chord (r.dry_plus hp h.dry) h.dry,add_sub_cancel_right,
    add_assoc,r.dry_plus hp h.twice.dry,one_mul]

lemma Star.ell_l (h : r.Star A) : E.T.Ell r.sky (r.l A) :=
  (ell_xy h.dry).1.sub (E.T.ell_const _)

lemma Star.drop_l (h : r.Star A) : r.Drop (r.l A) :=
  ⟨h.ell_l.restrict (fun _ => r.in_disk), fun _ hp =>
    (h.l_eq (r.in_disk hp)).le.trans (r.in_disk hp).le⟩

lemma ell_scale {s} {f} (hf : E.T.Ell s f) (c : ℂ) :
    E.T.Ell s (fun t => f t / c) := by
  simp_rw [div_eq_mul_inv]; exact hf.mul (E.T.ell_const _)

lemma Star.key (h : r.Star A) : r.Tap (r.key A) :=
  ⟨ell_scale h.drop_l.ell _, fun _ hp => by
    rw [Rain.key,map_div₀,map_pow,h.l_eq (r.in_disk hp)]⟩

lemma Star.l_surj (h : r.Star A) {x} (hx : v x < 1) :
    ∃ P, ρ P = v x ∧ r.l A P = x := by
  obtain ⟨B,nb,xb⟩ := E.T.x_surj (x+E.T.x A)
  have db : ρ B = 1 := (E.rho_eq_one ..).mpr ⟨nb,by
    rw [xb]; mist only [hx,E.xy_int _ h.dry]⟩
  suffices ∃ P, ρ P < 1 ∧ r.l A P = x by
    obtain ⟨P,hp,rfl⟩ := this
    exact ⟨P,(h.l_eq hp).symm,rfl⟩
  have d := r.chord db h.dry
  rw [xb,add_sub_cancel_right] at d
  rcases lt_or_ge (ρ (B-A)) 1 with y|y
  · exact ⟨_,y,by simp [l,xb]⟩
  refine ⟨-(B+A), by mist only [hx,d,y], ?_⟩
  rw [l,show -(B+A)+A = -B by abel]
  simp [xb]

lemma Star.deep_surj (h : r.Star A) {x} (hx : v x ≤ ε ^ 16) :
    ∃ P, r.Deep P ∧ r.l A P = x := by
  obtain ⟨P,d,e⟩ := h.l_surj (x:=x) (by mist only [hx,r.small])
  exact ⟨P,d.le.trans hx,e⟩

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
