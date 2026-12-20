module
public import OAI.NumberTheory.RankCircuits.Carillon.Tally

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

variable {δ : ℝˢ} {X Y : V.Pt}

/-- Relative rise in cost at most δ, through g. -/
def Bump (δ : ℝˢ) (X Y : V.Pt) (L : Loss V) : Prop :=
  (L Y).val ≤ₐ[gS.v] (1+δ) * (L X).val

namespace Bump
variable {L M : Loss V}

theorem free (hd : 0 ≤ δ) (h : (L Y).val ≤ₐ[gS.v] (L X).val) :
    Bump δ X Y L := by
  have nn : 0 ≤ (L X).val := L.nonneg _
  unfold Bump; xtrop only [nn,hd,h]

theorem tiny (hd : 0 ≤ δ) (h : gS.Tiny (L Y).val) : Bump δ X Y L := by
  have nn : 0 ≤ (L X).val := L.nonneg _
  exact free hd (by trop)

theorem add (h : Bump δ X Y L) (k : Bump δ X Y M) :
    Bump δ X Y (L + M) := by
  unfold Bump at *
  rw [Loss.add_apply,Loss.add_apply,Scale.R.val_add,Scale.R.val_add,mul_add]
  trop only [h,k]

theorem smul (h : Bump δ X Y L) (c : ℝˢ) (b : gS.Mod c) :
    Bump δ X Y (topS.res c • L) := by
  unfold Bump at *
  rw [Loss.smul_apply,Loss.smul_apply,Scale.R.val_mul,Scale.R.val_mul,mul_left_comm (1+δ)]
  xrtrop only [h,b]

end Bump

/-- Per paid row, rate damage, penalty reset, and axial pitch
unchanged on any retired coordinate. -/
structure Damage (D : Instrument E V) (k : ℕˢ) (δ : ℝˢ) (X Y : V.Pt)
    (r : Row) (t : ℝˢ) : Prop where
  rise : D.rateAt r t Y ≤ₐ[gS.v] (1+δ) * D.rateAt r t X
  pen : gS.Tiny (D.penAt r Y)
  retired (i) : i ∉ pool k →
    D.coax r t Y (markCol i) =ₐ[gS.v] D.coax r t X (markCol i)

variable {D : Instrument E V}

namespace Damage
variable {r : Row} {t : ℝˢ} {k : ℕˢ}

theorem ignition (h : D.Damage k δ X Y r t) (hd : 0 ≤ δ) :
    Bump δ X Y (D.dense (ign E r t)) := by
  unfold ign dense; rw [band_add]
  exact Bump.add h.rise (.tiny hd h.pen)

theorem pulse (h : D.Damage k δ X Y r t) (hd : 0 ≤ δ)
    {i} (hi : i ∉ pool k) :
    Bump δ X Y (D.cost (.pulse r t i)) := by
  have ax : Bump δ X Y (D.dense (axial E r t (hsingle (markCol i) 1))) :=
    .free hd (by
      change D.coax _ _ _ _ ≤ₐ[gS.v] D.coax _ _ _ _
      trop only [h.retired _ hi])
  rw [D.cost_pulse]
  unfold dense flash
  rw [band_add,band_add,band_scale]
  exact ((ax.add (.smul h.rise _ (by trop))).add (.tiny hd h.pen)).smul _ (by trop)

end Damage

theorem bump_cost {d p} (a : Permit.Allows p d) (hd : 0 ≤ δ)
    (h : ∀ r t, d.Has r t → D.Damage p.retire δ X Y r t) :
    Bump δ X Y (D.cost d) := by
  cases d using Tag.cases with
  | idle =>
    rw [cost_idle]
    exact .tiny hd (by rw [Loss.zero_apply,Scale.R.val_zero]; trop)
  | burn f c =>
    rw [Permit.allows_burn] at a
    rw [cost_burn _ _ a.2.1]
    apply Bump.smul _ _ a.2.1.mod_g
    cases f using Fuel.cases
    · rw [fire_one]; exact (h _ _ (by simp)).ignition hd
    rw [fire_pair]
    exact ((h _ _ (by simp)).ignition hd).add ((h _ _ (by simp)).ignition hd)
  | pulse r t i =>
    rw [Permit.allows_pulse] at a
    exact (h _ _ (by simp)).pulse hd a.2.2

end Harp.Instrument
end OAI.NumberTheory.RankCircuits
