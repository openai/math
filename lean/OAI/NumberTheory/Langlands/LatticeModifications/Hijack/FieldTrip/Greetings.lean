module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Gauze

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Clearances for a trip
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Pin Digit Real Fr Traj Rates Filter FieldSetup FieldSetup.Scope MGL
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}

variable {D g : ℝ} {m : Micro} {u : ℝ} (f : FieldTrip X D g m u)

namespace FieldTrip

abbrev dial := S.dial f.color none
abbrev leg := S.clock.reads f.i.1

variable {f} {t c : ℝ} {d : S.clock.Osc → ℝ} {x : q.Pair}

def thickness (S : FieldSetup F) (n : ℕ) :=
  2 * n * Fintype.card S.clock.Panel


def coating (f : FieldTrip X D g m u) (n : ℕ) :=
  (X.center.site s).plate.glaze f.dial f.leg f.j n

lemma coat (f : FieldTrip X D g m u) (n) :
    Lacquer (f.coating n) (thickness S n) :=
  (X.center.site s).realized.glaze ..

private lemma hour (f : FieldTrip X D g m u) :
    -D ≤ f.dial.zeroHour f.leg := by
  have h (j) : -D ≤ f.color j :=
    (abs_le.mp ((show |f.color j| ≤ ‖f.color‖ by simpa using norm_le_pi_norm f.color j).trans f.norm)).1
  unfold leg
  cases f.i.1 with
  | inl i =>
    change _ ≤ sInf (Set.range f.dial.t₁)
    refine le_csInf ⟨_,i,rfl⟩ ?_
    rintro _ ⟨j,rfl⟩
    exact h (S.clock.onset (.inl j))
  | inr i =>
    exact h (S.clock.onset (.inr i))

lemma cover [HaveBridge] (ahead : q.Ahead) (hg : 0 < g) (h : Case f t c d x)
    {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C) (hh : C * exp (1 + D) ≤ (p : ℝ)^n * g) :
    (f.signal X.center).Λ = (f.signal x).Λ ∧
    Padded (u*C) (f.coating n) (f.signal X.center).M (f.signal x).M := by
  obtain ⟨a,ha,hz⟩ := f.cone
  have close := ahead.gauze ha (mul_pos f.pos hg) hz (X.antitone_shell h.zle h.depth) s
  apply Quake.Site.glaze (x := X.center.site s) (y := x.site s) (close.lat _) (mul_pos f.pos hg)
    h.label.symm hn
  rw [mul_assoc, mul_left_comm _ u]
  apply mul_le_mul_of_nonneg_left _ f.pos.le
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    change f.j - f.dial.zeroHour f.leg ≤ _
    linarith [f.recut,f.hour])) hC

private lemma post (x : q.Pair) (i : (q.shape.profile s).Panel) :
    (x.site s).plate.post i = (x.string s).post i := by
  have hx : q.Presents (x.site s).plate (x.string s) := q.presents_plate ..
  cases i with
  | inl i => exact hx.vertex _
  | inr i => exact hx.aux _

private lemma plate_near (ahead : q.Ahead) (h : Case f t c d x)
    (v : S.clock.Panel → ℝ) (vp : ∀ i, 0 < v i) (vd : ∀ i : S.clock.Osc, v i.1 ≤ d i) :
    (X.center.site s).plate.Near (x.site s).plate v := by
  have hy : q.Presents (X.center.site s).plate (X.center.string s) := q.presents_plate ..
  have hx : q.Presents (x.site s).plate (x.string s) := q.presents_plate ..
  constructor
  · intro i
    exact ⟨1, by simp [hy.z,hx.z]⟩
  · intro i
    have hh := ahead.owned h.depth ((q.shape.arr s).panelEquiv i)
      (vp _) (fun k => vd ⟨(q.shape.arr s).panelEquiv i,k⟩)
    rw [post,post]
    let d' := v ((q.shape.arr s).panelEquiv i)
    let j := q.shape.spot (fun _ => s) ((q.shape.arr s).panelEquiv i)
    have h' : Coset.Close (ideal p d') ((X.center.string s).post j) ((x.string s).post j) := hh
    rw [show j = i from (q.shape.arr s).panelEquiv.symm_apply_apply _] at h'
    exact h'
  · exact fun hE => ⟨_, one_pos, by rw [Plate.lat,Plate.lat,hy.vertex,hx.vertex,h.depth.1 hE]⟩

lemma close [HaveKinematics] (solo : Solo l) (ahead : q.Ahead) (h : Case f t c d x)
    (eq : (f.signal X.center).Λ = (f.signal x).Λ) :
    SubTo c (f.signal x).M (f.signal X.center).M := by
  obtain ⟨v,vp,vd,vc⟩ := h.chill
  have e : (f.signal X.center).See (f.signal x) 1 c :=
    solo (X.center.site s) (x.site s) h.label.symm
      (l.kinematics.sorted (subset_closure f.ord) none) h.cpos (plate_near ahead h v vp vd) vp vc
  obtain ⟨a,ha,h1⟩ := e
  rw [eq] at h1
  have ha1 : a = 1 := Period.trans_injective _ _ (h1.trans (Period.trans_one _).symm)
  subst a
  simpa using ha.sup

end FieldTrip
end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
