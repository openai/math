module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax

/-!
Changing a fleck speed by a positive factor and its purchase yaw
by the same factor does not change passage of a Wax test.
Used for the CM absolute mint: the mission is minted at the
short color's own speed (<1), yet our upgraded center requires
speed ≥1. Applies with a nonempty leg index (as at P5 configurations).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter FieldSetup Query

private lemma weight_mul {n : ℕ} {E : Type} (P : Profile n E)
    [Nonempty P.Leg]
    (p s : ℝ) (w : P.Panel → ℝ) (i) :
    P.boxWeight p (fun a => s * w a) i = s * P.boxWeight p w i := by
  cases i with
  | inr i => rfl
  | inl i =>
    cases i using Fin.cases with
    | zero =>
      obtain ⟨j,ej⟩ : ∃ j : P.Leg, Fin.last _ = j.succ := by
        rcases P.boxWeight_frame p w with ⟨e,_⟩ | ⟨j,e,_⟩
        · have x : P.Leg := Classical.ofNonempty
          have h := x.isLt
          have : P.word.length = 0 := congrArg Fin.val e
          omega
        exact ⟨j,e⟩
      rw [Profile.boxWeight_zero,Profile.boxWeight_zero,ej,Fin.cases_succ,Fin.cases_succ]
      exact mul_left_comm _ _ _
    | succ i => rw [Profile.boxWeight_succ,Profile.boxWeight_succ]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def zoom (b : Blot S) (s : ℝ) : Blot S :=
  { b with w := fun i => s * b.w i }

lemma zoom_rent (b : Blot S) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (zoom b s).rent (s*x) = b.rent x := by
  have jac : (zoom b s).jac = s^S.clock.totalDim * b.jac := by
    simp only [Blot.jac, zoom, ClockData.totalDim, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  unfold Blot.rent
  rw [jac,mul_pow,show (zoom b s).area = b.area from rfl]
  rw [mul_left_comm b.area,mul_div_assoc]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')

variable [Nonempty S.Leg]

lemma zoom_spot (b : Blot S) {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    (y : q.String false) (s D : ℝ) :
    (zoom b s).spot y D = b.spot y (s*D) := by
  let A := q.arr false
  let : Nonempty A.profile.Leg := ⟨A.legEquiv.symm (Classical.ofNonempty : S.Leg)⟩
  have m : (fun i => A.boxSpeed p (zoom b s).w i * D) =
      fun i => A.boxSpeed p b.w i * (s*D) := by
    funext i
    have : A.boxSpeed p (zoom b s).w i = s * A.boxSpeed p b.w i :=
      weight_mul _ _ _ (b.w ∘ A.panelEquiv) _
    rw [this]
    ring
  unfold Blot.spot Scope.Quake.Contact Tags.String.Contact
  rw [m]; rfl

open Supply

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} (o : Outpost B) {l : S.Scope o.p}
  {y} (t : Terrain l y) {j} (c : Terrain.Needle t j)
  (b : Blot S) (w : Sigils)

lemma zoom_offers (s D : ℝ) :
    (Terrain.waxRecord o t (zoom b s) c w).offers D =
      (Terrain.waxRecord o t b c w).offers (s*D) := by
  simp only [Terrain.waxRecord,Fleck.Zone,Fleck.zone,zoom_spot]

omit [Nonempty S.Leg] in
lemma zoom_target {s} (hs : 0 < s) (x : ℝ) :
    (Terrain.waxRecord o t (zoom b s) c w).target (s*x) =
      (Terrain.waxRecord o t b c w).target x := by
  simp only [Terrain.waxRecord, zoom_rent _ hs]

lemma zoom_wax {s} (hs : 0 < s) (x : ℝ)
    {n m : ℕ} (hm : toll m ≤ toll n) (hn : toll m * s ≤ toll n)
    {k} (h : Terrain.wax o t b c x w m k) :
    Terrain.wax o t (zoom b s) c (s*x) w n k := by
  constructor
  · filter_upwards [eventually_ge_atTop 0,
      (tendsto_id.const_mul_atTop hs).eventually h.1] with D hd f
    dsimp at f
    intro u hu
    rw [zoom_offers] at hu
    rw [show s*x*D = x*(s*D) by ring]
    refine (f u hu).trans ?_
    change toll m * w.mass * (s * D) ≤ toll n * w.mass * D
    rw [show toll m * w.mass * (s * D) = toll m * s * w.mass * D by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn w.mass_pos.le) hd
  · rw [zoom_target _ _ _ _ _ hs]
    exact h.2.trans <| mul_le_mul_of_nonneg_right (by gcongr) (t.unit_pos _ _).le

omit [GenericKit] [VelocityKit] in
lemma zoom_toll {s : ℝ} (hs : 0 < s) (n : ℕ) : ∃ m, toll m ≤ toll n ∧ toll m * s ≤ toll n := by
  obtain ⟨m,p,q⟩ := exists_toll_lt (div_pos (toll_pos n) hs) n
  exact ⟨m,toll_anti p,(le_div_iff₀ hs).mp q.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
