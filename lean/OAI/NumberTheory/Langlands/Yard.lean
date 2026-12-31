module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Margin
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.IsRamp.RampLaw
import OAI.NumberTheory.Langlands.Search.Response

/-!
# Single axis geometry
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

open Restr Restr.Packet Fold Search Beacon

variable {K P : GField} {r : Request K P}

structure Yard (r : Request K P) where
  s : Press r
  law : s.Law
  W : ℝ
  pos : 0 < W

namespace Yard

open Probability.Langlands

variable (y : Yard r)

abbrev L := Sb (y.s.R.gen (y.s.tile y.W))

abbrev phase := r.phase y.s.star

def V := y.W / y.phase.L

def cell (g : K.G) (a b u : ℝ) := (Band.one g a b).profile (u*y.V)

def b : Beacon y.L K.G where
  P := y.phase.L
  sig g z ℓ u := y.s.ink.cue y.W (y.cell g z (z+ℓ) u)

lemma A_eq : y.b.A = K.d * y.phase.L := by
  rw [Beacon.A,← Nat.card_eq_fintype_card, K.card_G]; rfl

lemma den_eq : den y.L = K.d * y.W :=
  ((len _).sb_top _).trans (((y.law.desk.digits _ _).len_tile _).trans
    (by rw [max_eq_left y.pos.le]))

lemma dpos (K : GField) : (0:ℝ) < K.d := by
  rw [← K.card_G]
  exact Nat.cast_pos.mpr Nat.card_pos

lemma den_pos : 0 < den y.L := y.den_eq.symm ▸ mul_pos (dpos K) y.pos

variable [OrbitLaw]

lemma L_pos : 0 < y.phase.L := y.s.phase_valid.L_pos

lemma large : 1/2 ≤ y.phase.L := y.s.phase_valid.L_bound

lemma A_pos : 0 < y.b.A := y.A_eq.symm ▸ mul_pos (dpos K) y.L_pos

lemma vpos : 0 < y.V := div_pos y.pos y.L_pos

lemma coeff (u) : den y.L * (u/y.b.A) = u*y.V := by
  rw [y.den_eq,y.A_eq,V]
  have := dpos K
  have := y.L_pos
  field_simp

lemma mul_anchor : y.V * logPrime r.anchor = y.W := by
  rw [← y.law.star_L]
  exact div_mul_cancel₀ _ y.L_pos.ne'

variable {u v a a' z z' ℓ : ℝ}

lemma cell_mono (g) (ha : a' ≤ a) (hz : z ≤ z') (hu : u ≤ v) :
    y.cell g a z u ≤ y.cell g a' z' v :=
  Band.profile_mono (Band.one_mono ha hz) (mul_le_mul_of_nonneg_right hu y.vpos.le)

lemma cell_mass (g) (hu : 0 ≤ u) (h : a ≤ z) :
    (y.cell g a z u).mass = den y.L * (u/y.b.A) * (z-a) := by
  rw [y.coeff,cell,Band.mass_profile,max_eq_left (mul_nonneg hu y.vpos.le),
    Band.mass_one,max_eq_left (sub_nonneg.mpr h)]

lemma cell_scale (g a z) (hu : 0 ≤ u) (t) :
    (y.cell g a z u).scale t = y.cell g a z (t * u) := by
  rw [cell,cell,mul_assoc,Band.profile_mul _ (mul_nonneg hu y.vpos.le)]

lemma one_span (g : K.G) (h : z-a ≤ y.phase.L) :
    (Band.one g a z).span ≤ logPrime r.anchor := by
  rw [← y.law.star_L]
  have le := (Band.one_le_Ico g a z).trans
    (Band.Ico_mono le_rfl (sub_le_iff_le_add'.mp h))
  have lt : a < a + y.phase.L := by linarith [y.L_pos]
  refine (Band.span_mono le).trans ?_
  rw [Band.span,Band.left_Ico lt,Band.right_Ico lt,add_sub_cancel_left]

private lemma peak {I : Band K.G}
    (h : I.span ≤ logPrime r.anchor) (hu : 0 ≤ u) :
    FitsPeak y.s (u*y.W) (I.profile (u*y.V)) := by
  obtain ⟨_,_,_,hp⟩ := y.law.partner (mul_nonneg hu y.vpos.le) h
    (show _ ≤ u*y.W from by rw [mul_assoc,y.mul_anchor])
  exact hp.left y.law

lemma fits_cell (g) (h : z-a ≤ y.phase.L) (hu : u ≤ 1) :
    FitsPeak y.s y.W (y.cell g a z u) := by
  have hh := y.peak (y.one_span g h) zero_le_one
  rw [one_mul] at hh
  exact hh.mono y.law (y.cell_mono g le_rfl le_rfl hu)

lemma twice (h : Valid ℓ u) : 2*ℓ ≤ y.phase.L := by linarith [y.large,h.short]

lemma fits (h : Valid ℓ u) (g a) : FitsPeak y.s y.W (y.cell g a (a+ℓ) u) :=
  y.fits_cell g (by linarith [y.twice h,h.pos]) h.u_le

lemma slot_mass (h : Valid ℓ u) (g a) :
    (y.cell g a (a+ℓ) u).mass = den y.L * (u/y.b.A) * ℓ := by
  simpa only [add_sub_cancel_left] using y.cell_mass g h.u_pos.le
    (show a ≤ a+ℓ by linarith [h.pos])

lemma split (h : Valid ℓ u) (g a) : Split (y.b.sig g a ℓ u) := by
  intro t ε hε

  unfold b
  dsimp only
  rw [(y.fits h g a).ge y.law]
  split
  · exact ⟨⊥, by simpa⟩
  rcases lt_or_ge 1 t with ht|ht
  · rw [show (y.cell g a (a+ℓ) u).scale (1-t) = 0 by ext; simp [ht.le],y.law.paint.zero]
    exact ⟨⊤, by simpa⟩
  rw [y.cell_scale g a _ h.u_pos.le]
  have hu := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) h.u_pos.le) y.vpos.le
  have sp := y.one_span g (show a+ℓ-a ≤ y.phase.L by linarith [y.twice h,h.pos])
  have hs : (1-t) * u * y.V * logPrime r.anchor ≤ y.W := by
    rw [mul_assoc,y.mul_anchor]
    exact mul_le_of_le_one_left y.pos.le ((mul_le_of_le_one_left h.u_pos.le
      (by linarith)).trans h.u_le)
  obtain ⟨z,hd,hm,hp⟩ := y.law.partner hu sp hs
  refine ⟨y.s.ink.mark y.W z,?_⟩
  rw [cell,hp.apart y.law hd,rk_bot,zero_add, ← y.law.paint.join,
    gap,top_inf_eq,hp.rk_mark y.law,StepProfile.mass_sup hd,hm,← y.den_eq]
  simpa [den]

lemma grid {ι : Type} [Finite ι] (h : Valid ℓ u) (g c) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (c-ℓ) c) :
    Grid.Cogrid (fun i => y.b.sig g (x i) ℓ u) := by
  have fit := y.fits_cell g (show c+ℓ-(c-ℓ) ≤ y.phase.L by linarith [y.twice h]) h.u_le
  refine fit.grid y.law _ fun i => ⟨_,?_,rfl⟩
  exact y.cell_mono _ (hx i).1 (by linarith [(hx i).2]) le_rfl

lemma captures {t} (h : Valid ℓ u) (h' : Valid t v)
    (g x z) (hz : z ≤ x) (ht : x+ℓ ≤ z+t) :
    (y.b.sig g x ℓ u).mean * (1-u/v) ≤ (y.b.sig g z t v).pair (y.b.sig g x ℓ u) := by
  refine (y.fits h g x).lower_pair y.law (y.fits h' g z) ?_
  rw [y.cell_scale g _ _ h'.u_pos.le, div_mul_cancel₀ _ h'.u_pos.ne']
  exact y.cell_mono _ hz ht le_rfl

lemma halve (h : Valid ℓ u) (g z) :
    y.b.sig g z ℓ u = y.b.sig g z (ℓ/2) u + y.b.sig g (z+ℓ/2) (ℓ/2) u := by
  have fit := y.fits h g z
  have e : y.cell g z (z+ℓ) u = y.cell g z (z+ℓ/2) u ⊔ y.cell g (z+ℓ/2) (z+ℓ) u := by
    unfold cell
    rw [← Band.profile_sup]
    congr 1
    ext
    simp
    have := h.pos
    grind
  dsimp only [b]
  rw [show z+ℓ/2+ℓ/2 = z+ℓ by ring,e]
  rw [e] at fit
  refine fit.cue_add y.law (Band.disjoint_profile (Band.disjoint_iff.mpr ?_) _ _)
  intro _ _ h₁ h₂
  exact (Band.mem_one.mp h₁).1.2.not_ge (Band.mem_one.mp h₂).1.1

lemma pair (h : Valid ℓ u) (g : K.G) (x z) (hx : |x-z| ≤ ℓ) :
    (y.b.sig g x ℓ u).pair (y.b.sig g z ℓ u) =
      den y.L * (u/y.b.A) * (ℓ-|x-z|) / 3 := by
  have h1 : max x z + ℓ - min x z ≤ y.phase.L := by
    have := y.twice h
    grind
  have h2 := y.fits_cell g h1 h.u_le
  have fit := h2.mono y.law (sup_le
    (y.cell_mono _ (min_le_left ..) (add_le_add (le_max_left ..) le_rfl) le_rfl)
    (y.cell_mono _ (min_le_right ..) (add_le_add (le_max_right ..) le_rfl) le_rfl))
  unfold cell at fit
  have e : Band.one g x (x+ℓ) ⊓ Band.one g z (z+ℓ) =
      Band.one g (max x z) (min x z + ℓ) := by
    ext
    simp
    grind
  dsimp only [b,cell]
  rw [fit.pair y.law,e, ← cell,y.cell_mass g h.u_pos.le (by grind),
    show min x z + ℓ - max x z = ℓ - |x-z| by grind]
  rfl

lemma separate {w} (h : Valid ℓ u) (h' : u+w ≤ 1) (g x) (hx : y.b.P ≤ x)
    (R) (hR : ∀ f ∈ R, y.b.Held w f) :
    gridTogether (y.b.sig g x ℓ u) R ∧ ∀ f ∈ R, f.pair (y.b.sig g x ℓ u) = 0 := by
  let v := max w 0
  let I : Band K.G := Band.Ico 0 y.phase.L
  let X := y.cell g x (x+ℓ) u
  let Z := I.profile (v*y.V)
  have hX : FitsPeak y.s (u*y.W) X :=
    y.peak (y.one_span _ (by linarith [y.twice h,h.pos])) h.u_pos.le
  have hZ : FitsPeak y.s (v*y.W) Z := by
    refine y.peak ?_ (le_max_right ..)
    rw [← y.law.star_L]
    unfold I Band.span
    rw [Band.left_Ico y.L_pos,Band.right_Ico y.L_pos,sub_zero]
  have hd : Disjoint Z X := by
    refine Band.disjoint_profile (Band.disjoint_iff.mpr ?_) ..
    intro _ _ h₁ h₂
    exact h₁.2.not_ge (hx.trans (Band.mem_one.mp h₂).1.1)
  have fit : FitsPeak y.s y.W (Z ⊔ X) := by
    intro a
    have anchor : 0 ≤ logPrime r.anchor := y.law.star_L ▸ y.L_pos.le
    refine (mul_le_mul_of_nonneg_right (y.phase.peak_sup_le y.L_pos _ _ a) anchor).trans ?_
    rw [add_mul]
    refine (add_le_add (hZ a) (hX a)).trans ?_
    rw [← add_mul]
    exact mul_le_of_le_one_left y.pos.le (by unfold v; have := h.u_le; grind)
  have held : ∀ f ∈ R, ∃ z ≤ Z, f = y.s.ink.cue y.W z := by
    intro f hf
    obtain ⟨g,a,ℓ,_,ha,hℓ,rfl⟩ := hR f hf
    exact ⟨_, Band.profile_mono
      ((Band.one_le_Ico ..).trans (Band.Ico_mono ha hℓ))
      (mul_le_mul_of_nonneg_right (le_max_left ..) y.vpos.le),rfl⟩
  constructor
  · refine fit.grid y.law _ ?_
    rintro (_|⟨f,hf⟩)
    · exact ⟨X,le_sup_right,rfl⟩
    obtain ⟨z,hz,e⟩ := held f hf
    exact ⟨z,hz.trans le_sup_left,e⟩
  intro f hf
  obtain ⟨z,hz,rfl⟩ := held f hf
  exact (fit.mono y.law (sup_le_sup hz le_rfl)).pair_zero y.law (hd.mono_left hz)

omit [OrbitLaw] in
private lemma call {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (hd : 0 < den L) {v} (hv : 0 < v) {p} (h : IsRamp (L:=L) p (den L * v))
    {a} (ha : 0 ≤ a) :
    callPayoff (Score.ramp p).law a / den L = response (fun _ : Ax 0 => v) a := by
  have hv1 : v ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ hd,mul_one]
    exact h.le_rk_top
  have e : callPayoff (Score.ramp p).law a = den L * v * max (1-a) 0 ^ 2 / 2 := by
    rw [callPayoff]
    rcases le_total a 1 with ha'|ha'
    · rw [max_eq_left (sub_nonneg.mpr ha')]
      exact h.call ⟨ha,ha'⟩
    rw [h.integral (by fun_prop)]
    have e : (∫ x in 0..1, max (x-a) 0) = 0 := by
      refine (intervalIntegral.integral_congr (g:=fun _ => 0) ?_).trans (by simp)
      rw [Set.uIcc_of_le zero_le_one]
      exact fun x hx => max_eq_right (sub_nonpos.mpr (hx.2.trans ha'))
    rw [e,max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr ha')]
    ring
  rw [e,← responsePow_zero,responsePow_eq _ _ _ ha (fun _ => ⟨hv,hv1⟩)]
  norm_num [Ax,Nat.factorial]
  field_simp

theorem geometry : y.b.Geometry where
  P_large := y.large
  den_pos := y.den_pos
  range _ _ _ := Score.ramp_range _
  split := y.split
  mean h g z := by
    rw [← y.slot_mass h g z]
    exact ((y.fits h g z).ramp y.law).mean
  call h g z _ ha := by
    have hr := (y.fits h g z).ramp y.law
    rw [y.slot_mass h,mul_assoc] at hr
    exact call y.den_pos (mul_pos (div_pos h.u_pos y.A_pos) h.pos) hr ha
  halve := y.halve
  pair := y.pair
  grid := y.grid
  captures := y.captures
  separate := y.separate

end Yard
end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
