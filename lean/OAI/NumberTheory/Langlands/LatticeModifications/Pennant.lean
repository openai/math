module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Battalion
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Monic

/-!
# The monic ceremony via a measured relation

Here is the exact criterion on a peak stage, and the deduction
of a monic certificate. The criterion is local to the stage;
obtaining a desk certificate can involve moving up.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall AG Tangent Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Peak Filter

/-- The polynomial wanted on the panel directions. -/
def Wall.Fan.pennant {R : Roster} {S : Shape R} (f : Fan S)
    {A : Type*} [CommRing A] [Algebra ℝ A] (z : A) (h : S.Panel → A) : A :=
  z * ∏ j, poly (S.panelDim j) (h j) (f.speed j • z)

lemma Wall.Fan.map_pennant {R : Roster} {S : Shape R} (f : Fan S)
    {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (g : A →ₐ[ℝ] B) (z : A) (h : S.Panel → A) :
    g (f.pennant z h) = f.pennant (g z) (fun j => g (h j)) := by
  simp [pennant,map_poly]

namespace Wall.Ordnance.PeakBody

variable {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S} (X : A.PeakBody f)

def Pennant : Prop :=
  ∀ (M : Span X.farm.special.gd) (z : M) (h : S.Panel → M), z.val = X.P.xi →
    (∀ j, (h j).val = X.farm.hrz (S.signed (Pi.single j 1))) →
    Dzero M (f.pennant (SymmetricAlgebra.ι ℝ M z) (fun j => SymmetricAlgebra.ι ℝ M (h j)))

end Wall.Ordnance.PeakBody

namespace Summit

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  (σ : Summit t Ω) {F G J : Face}
variable (f : Feather s F) (d : F → ℚ)

abbrev battalion := σ.F.bunker.battalion fun i => (σ.mount f d i).Q.L

def flag (i : σ.F.I) (x : t.air.shape.Panel → G → ℝ) :=
  t.fan.pennant (SymmetricAlgebra.ι ℝ _ (σ.mount f d i).xi)
    (fun j => SymmetricAlgebra.ι ℝ _ ((σ.mount f d i).inlet G (x j)))

variable {f d σ}

lemma Sound.rich (h : σ.Sound) (fg : f.Good t.rent d) : (σ.battalion f d).Rich :=
  h.policy.toPolicy.rich (L := fun i => (σ.mount f d i).Q.L)
    (fun i => (h.good fg i).healthy)
    (fun _ _ _ g v => (h.policy.pull g (f.pigment d v)).symm)

lemma rubbed_of_pennant (d : F → ℚ) {i} (P : (σ.X i).Pennant)
    {x : t.air.shape.Panel → G → ℝ} (xu : ∀ j, t.air.arrange (f.cover G (x j)) =
      t.air.shape.signed (Pi.single j 1)) :
    (σ.mount f d i).Q.Rubbed (σ.flag f d i x) := by
  unfold Counter.Rubbed flag
  simp only [Fan.map_pennant,Counter.hMark_ι]
  let Q := (σ.mount f d i).Q
  rw [Counter.color_mark]
  rw [show (fun j => Q.color (Q.mark (Q.hor ((σ.mount f d i).inlet G (x j))))) = _
    from funext fun j => Q.color_mark _]
  refine P Q.Measured _ (fun j => Q.H.rangeRestrict (Q.hor ((σ.mount f d i).inlet G (x j)))) ?_ ?_
  · change Q.H (Q.hor _) = _
    rw [Counter.H_hor]
    rw [Mount.xi, Airspace.mount_nominal, Airspace.grade_apply, Feather.paint_total,
      Feather.paint_ap,one_smul,map_zero,map_zero,map_zero,zero_add]
  · intro j
    change Q.H (Q.hor _) = _
    rw [Counter.H_hor, Airspace.mount_inlet,xu]

lemma monic_of_flag (pos : ∀ j, 0 < t.fan.speed j) {i : σ.F.I} {x : t.air.shape.Panel → G → ℝ}
    {hx : G → ℚ} {μ : ℝ}
    (cost : ∀ j a, |x j a| ≤ t.fan.speed j * (μ * hx a))
    (gone : (σ.mount f d i).Q.Vanishes (σ.flag f d i x)) :
    (σ.mount f d i).Monic S.clock.totalDim hx μ := by
  refine Mount.monic_of _ .univ _ x t.fan.speed (t.air.shape.sum_panelDim.trans t.dim)
    (fun j _ => pos j) (fun j _ => cost j) ?_
  unfold Counter.Vanishes flag at gone
  simp only [Fan.map_pennant,Counter.hMark_ι,Counter.sign_mark] at gone
  simp only [Mount.op_smul]
  exact gone

lemma flag_fixed (i j) (x : t.air.shape.Panel → G → ℝ) :
    σ.flag f d i x = σ.flag f d j x := rfl

lemma Sound.no_trace (h : σ.Sound) (sound : Counter.Battalion.SoundDzeroAPI.{1})
    (fg : f.Good t.rent d) {i x} (r : (σ.mount f d i).Q.Rubbed x) :
    ∀ᶠ j in σ.F.bunker.skyfilter, (σ.mount f d j).Q.Vanishes x :=
  @Bunker.eventually_vanishes _ _ _ _ sound σ.F.bunker _ (h.rich fg) i x r

private lemma signed_case {R : Roster} (S : Shape R) (j : S.Panel) :
    let x : S.Panel → ℝ := Pi.single j 1
    S.signed x = -x ∨ S.signed x = x := by
  dsimp
  rcases j with ⟨i,j|j⟩
  · left
    funext ⟨k,l⟩
    cases l <;> simp only [Shape.signed_inl,Shape.signed_inr,Pi.neg_apply]
    rw [Pi.single_eq_of_ne (by rintro ⟨⟩)]
    simp
  · right
    funext ⟨k,l⟩
    cases l <;> simp only [Shape.signed_inl,Shape.signed_inr]
    rw [Pi.single_eq_of_ne (by rintro ⟨⟩)]
    simp

lemma Sound.monic (h : σ.Sound) (sound : Counter.Battalion.SoundDzeroAPI.{1})
    (P : ∀ i, (σ.X i).Pennant)
    {hx : G → ℚ} {hy : J → ℚ} {c : ℚ} {μ}
    (fit : f.Fit t.rent hx hy c μ) :
    ∀ᶠ i in σ.F.bunker.skyfilter,
      (σ.mount f (Feather.overhead F hx hy c) i).Monic S.clock.totalDim hx μ := by
  let d := Feather.overhead F hx hy c
  have a := h.valid.air
  have pos (j) : 0 < t.fan.speed j := by
    rw [a.panel_speed]
    exact a.sane.native.pos _
  choose x xu cost using show ∀ j, ∃ x, t.air.arrange (f.cover G x) =
      t.air.shape.signed (Pi.single j 1) ∧ ∀ b, |x b| ≤ s.w (t.air.panel j) * (μ * hx b) by
    intro j
    obtain ⟨u,r,c⟩ := fit.panel (t.air.panel j)
    have p : t.air.arrange (f.cover G u) = Pi.single j 1 := by
      rw [r]
      funext k
      change (Pi.single (t.air.panel j) 1 : S.clock.Panel → ℝ) (t.air.panel k) = _
      simp [Pi.single_apply]
    rcases signed_case t.air.shape j with e|e
    · exact ⟨-u, by simp [e,p], by simpa only [Pi.neg_apply,abs_neg] using c⟩
    · exact ⟨u, by rw [e,p], c⟩
  obtain ⟨i⟩ := h.policy.inhabited
  have hi := rubbed_of_pennant d (P i) xu
  filter_upwards [h.no_trace sound fit.good hi] with k hk
  apply monic_of_flag pos (fun j b => by rw [a.panel_speed]; exact cost j b) (x := x)
  change (σ.mount f d k).Q.Vanishes (σ.flag f d k x)
  rw [flag_fixed k i]
  exact hk

end Summit

end OAI.NumberTheory.Langlands.LatticeModifications
