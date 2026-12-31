module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Arrangement

/-!
# Harmonic recovery via the middle lane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k]

namespace Hall.Music
variable {C : Canvas k} {D : C.Hall}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : D.Music H) (b : C.Baton)

/-- All chart hypotheses. -/
structure Performance : Prop where
  active : D.Active
  sound : M.Sound
  supply : D.Supply
  repertoire : M.Repertoire b

variable {M b} {S : Cof} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev rowGauge (b : C.Baton) (ρ : C.Role (right S) ι) (r : C.Rows (right S)) :=
  b.wear ρ (𝟙 _) (C.now r)

namespace Performance
variable (h : M.Performance b) (ρ : C.Role (right S) ι)
variable {p : C.Plan (C.lane S)} (r : Ramp p)

include h r

local notation "v" => M.v (i := mid S) trivial
local notation "Y" => D.cross b ρ _ p

omit h in
theorem extract_mem (a : D.Active) (sn : M.Sound) (x) : M.extract b ρ p x ∈ M.target ρ := by
  intro u
  obtain ⟨s,hs⟩ := r.deck u
  change lines (M.action u) (lines v (Y x)) = mix _ (lines v (Y x))
  rw [← lines_mix, ← a.deck_cross b ρ hs]
  refine PiLp.ext fun j => ?_
  exact (sn.natural (i := mid S) (j := mid S) trivial trivial (C.loop _ u) s (Y x j)).symm

def theta : Col ι (D.X (right S)).P →L[ℂ] (M.target ρ) :=
  (M.extract b ρ p).codRestrict _ (extract_mem ρ r h.active h.sound)

theorem theta_val (x) : (h.theta ρ r x).val = lines v (Y x) := rfl

theorem theta_row (s) (x) :
    h.theta ρ r (twist D.row (rowGauge b ρ) s x) = h.theta ρ r x := by
  obtain ⟨u,w⟩ := r.row s
  apply Subtype.ext
  unfold rowGauge
  rw [theta_val, theta_val, h.active.row_cross b ρ w]
  exact PiLp.ext fun _ => h.sound.row h.active ..

theorem independent :
    ∃ c : ℕ → C.Rows (right S), ∀ i j, i ≠ j → ∀ x y,
      ⟪twist D.row (rowGauge b ρ) (c i) x, twist D.row (rowGauge b ρ) (c j) y⟫_ℂ =
        ⟪h.theta ρ r x, h.theta ρ r y⟫_ℂ := by
  obtain ⟨c,d,w,t⟩ := r.columns
  refine ⟨c,fun i j n x y => ?_⟩
  have pair x y : ⟪Y x, Y y⟫_ℂ = ⟪x,y⟫_ℂ :=
    LinearIsometry.inner_map_map
      ⟨(Y).toLinearMap,h.active.norm_cross_lane b ρ p⟩ x y
  unfold rowGauge
  rw [← pair, h.active.row_cross b ρ (w i), h.active.row_cross b ρ (w j)]
  change _ = ⟪lines v (Y x), lines v (Y y)⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    h.sound.independent (i := mid S) trivial (d i) (d j) (t n) _ _

variable [CompleteSpace H] [Recovery]

omit r in
theorem scalar {i} (hi : Bare i) : ScalarRecovers D.row (M.v hi) :=
  Recovery.scalar (h.sound.scalar_criterion h.active h.supply hi)

omit r in
theorem v_hairpin : Hairpin v := (h.scalar (i := mid S) trivial).inverse

theorem lane_adjoint_aux (hp : Hairpin (h.theta ρ r)) (x : M.target ρ) :
    Y ((h.theta ρ r).adjoint x) = lines (v).adjoint x.val := by
  rw [← adjoint_lines]
  apply adjoint_eq_of_norm (lines (ι := ι) v) (Hairpin.lines h.v_hairpin)
  · exact congrArg Subtype.val (hp x)
  · rw [h.active.norm_cross_lane, norm_adjoint_iso _ _ (hp x)]; rfl

omit r [DecidableEq ι] in
theorem fresh_norm {o : (D.X (mid S)).Observer}
    (fr : Room.Fresh D.row o) (x : Col ι H) :
    ‖o.see (lines (v).adjoint x)‖ = ‖x‖ := by
  have fix (y) (s : C.Rows (mid S)) :
      (D.row s).travel ((v).adjoint y) = (v).adjoint y :=
    adjoint_eq_of_norm v h.v_hairpin _ _
      ((h.sound.row h.active _ s _).trans (h.v_hairpin y))
      ((D.row s).norm _ |>.trans (norm_adjoint_iso _ _ (h.v_hairpin y)))
  change ‖lines o.μ (lines (v).adjoint x)‖ = _
  rw [norm_lines _ _ (fun j => fr _ (fix (x j))), ← adjoint_lines,
    norm_adjoint_iso _ _ (Hairpin.lines h.v_hairpin x)]

theorem recovery : Recovers D.row (rowGauge b ρ) (h.theta ρ r) :=
  Recovery.general {
    regular s := h.active.costume_regular b ρ _ (C.now s)
    natural := h.theta_row ρ r
    dense := by
      intro x
      rw [closure_subtype]
      have m := h.repertoire _ _ ρ _ r x.property
      rw [Set.image_image]
      exact m
    independent := h.independent ρ r
    merge := h.supply.merge_right b ρ
    pinch := by
      obtain ⟨o,_,hp⟩ := h.supply.observer (right S)
      exact ⟨o,hp _⟩
    see hp := by
      obtain ⟨o,fr,_⟩ := h.supply.observer (mid S)
      refine ⟨o.pullback (D.jump _ p) (fun x => (h.active.norm_lane p x).le), fun x => ?_⟩
      have n := h.fresh_norm fr x.val
      rw [← h.lane_adjoint_aux ρ r hp x, Active.cross_eq, o.see_gauge, norm_mv₂] at n
      exact n
  }

/-- Definite representatives on the standard chart match definite
representatives of the very same tensors at the middle chart. -/
theorem lane_adjoint (x : M.target ρ) :
    Y ((h.theta ρ r).adjoint x) = lines (v).adjoint x.val :=
  h.lane_adjoint_aux ρ r (h.recovery ρ r).inverse x

theorem lane_represents {x : M.target ρ} {γ}
    (k : Represents (D.X (right S)) ((h.theta ρ r).adjoint x) γ) :
    Represents (D.X (mid S)) (lines (v).adjoint x.val) (D.showAt b ρ _ p γ) :=
  (h.lane_adjoint ρ r x) ▸ h.active.represents b ρ _ p k

end Performance
end Hall.Music
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
