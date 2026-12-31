module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak.Groove
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak.Channels
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
import OAI.NumberTheory.Langlands.Fr.Span

/-!
# Proof of the shear column calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak

open Matrix FieldSetup Fr

variable {p : Nat.Primes}

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}

open Digit Coil Cursor Real Scope.Plate

section

variable {r : Type} [Fintype r] [DecidableEq r]

/-- Two complementary operators. -/
private lemma diamond {T U A B : Fr p r} {d}
    (h : T.val + U.val = 1) (g : Gap d U A B) :
    span d B ⊔ span d (T*A) = span d A := by
  have col (X : Fr p r) a : cols X.val a ∈ span d X :=
    Submodule.mem_sup_left ⟨a,rfl⟩
  have u a := g.2.span (col (U*A) a)
  have e a : cols (T*A).val a + cols (U*A).val a = cols A.val a := by
    rw [cols_apply, cols_apply, cols_apply, ← add_mulVec, Units.val_mul, Units.val_mul,
      ← Matrix.add_mul, h, Matrix.one_mul]
  apply le_antisymm
  · refine sup_le g.1.span (sup_le ?_ deep_le_span)
    rintro _ ⟨a,rfl⟩
    rw [eq_sub_of_add_eq (e a)]
    exact sub_mem (col A a) (g.1.span (u a))
  · refine sup_le ?_ (deep_le_span.trans le_sup_left)
    rintro _ ⟨a,rfl⟩
    rw [← e]
    exact add_mem (Submodule.mem_sup_right (col (T*A) a)) (Submodule.mem_sup_left (u a))

end

variable [HaveBridge]
  {a : S.QuakeShape} {s : Bool} {X : l.Plate a s}
  {i : (a.profile s).Leg}

local notation "J" => Arrangement.legEquiv (a.arr s) i
local notation "q" => a.step J
local notation "σ" => Step.factor q

/-- Step in the read lane. Here in the original turn, so with shallowness
at that turn's depth d. Standard lane grows on an upstep; dual lane on a
downstep. -/
private lemma leg_gap (hx : X.Realized) {T : Fr p S.Main} {c d}
    (ht : Split l T c) (hc : ∀ e, IsInt d (c e).val)
    (hp : ∃ z : FrameC p, (c σ).val = p.val * z ∧ ∀ f, IsInt f z)
    {u} (sh : X.Shallow u) (hd : d ≤ u) :
    let m := swapMark i (q).down
    Gap d T (l.combine (X.vertex m.1, X.vertex m.2))
      (l.combine (X.vertex i.castSucc, X.vertex i.castSucc)) := by
  dsimp only
  let z := X.z (.inl J)
  have hz : IsInt d z.val := (hx.shellac _).whole _
  have step : (q).Modifies z (X.lat i.castSucc) (X.lat i.succ) := by
    rw [← show (a.profile s).word.get i = q from (a.arr s).word_get _]
    exact hx.leg i
  refine channel ht (fun b e => ?_)
  have he : e = σ → IsInt d (c e / z).val := by
    rintro rfl
    obtain ⟨v,hv,hvi⟩ := hp
    change IsInt d ((c σ).val * (z⁻¹).val)
    rw [hv, mul_comm _ v, mul_assoc]
    refine (hvi d).mul ?_
    have er := Ideal.mul_mem_right (z⁻¹).val _ (ideal_anti hd (sh (.inl J)))
    rw [sub_mul, Units.mul_inv] at er
    simpa using (isInt_one.sub (isInt_of_mem er))
  cases b
  · cases h : (q).down
    · exact up step h hz (hc e) he
    · exact gap_self _ (hc e)
  · cases h : (q).down
    · exact gap_self _ (hc e)
    · exact (down step h hz (hc e) he).dual
  · exact gap_self _ (hc e)
  · exact gap_self _ (hc e)

variable [HaveKinematics] {t : S.clock.Color}

local notation "A" => S.dial t none
local notation "B" => S.dial t (groove S J)

private lemma at_path (ht : Ordered p a s t) (hx : X.Realized)
    {α} (ha : Splitter α l σ false)
    {j D : ℝ} (hD : 0 ≤ D)
    (sh : X.Shallow (D * exp (j - (A).t₁ J))) (u : ℝ) :
    Gap (D * exp (-u)) (Fr.rat (Period.castQ _ α))
      (X.mainM A (u+j)) (X.mainM B (u+j)) := by
  obtain ⟨c,hsp,hc,hp⟩ := ha.diagonal
  rw [mainM, mainM, groove_coil]
  refine Gap.left ?_ (((ha.commute X).map Fr.rat).mul_right
    (GeneralLinearGroup.scalar_commute ..).symm)
  have ready v := (l.kinematics.sorted (subset_closure ht) v).toReady
  rcases reading t i ht (ready _) (ready _) (u+j)
    with ⟨⟨k,z⟩,a₀,b₀⟩ | ⟨k,lo,a₀,b₀⟩
  all_goals
    refine Gap.both ?_ (align hx i a₀ ((ready _).read _)) (align hx i b₀ ((ready _).read _))
    rw [← twist_rat k]
    unfold mainAt
    apply Gap.turn
  · exact channel hsp (fun _ e => gap_self _ (hc e _))
  · refine leg_gap hx hsp (fun e => hc e _) (hp rfl) sh ?_
    have turn : exp (k * logP p) = (p : ℝ)^k := by
      rw [logP, ← Real.log_zpow, exp_log (zpow_pos (by exact_mod_cast p.prop.pos) _)]
    rw [mul_div_assoc, ← turn, ← exp_sub]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hD

variable [HaveRep]

omit [HaveBridge] in
private lemma caliber (ht : Ordered p a s t) (hx : X.Realized) (v j) :
    Fr.height (X.path (S.dial t v) none j).M = Fintype.card S.Main * (S.dial t v).mainR := by
  have e := (l.kinematics.sane hx
    (l.kinematics.sorted (subset_closure ht) v).toReady none j).mean
  change _ + (X.traj _ _).Λ.offVol p = 0 at e
  rw [offVol, ← sub_eq_add_neg, sub_eq_zero] at e
  exact e

theorem proveLeak : LeakLaw := by
  refine ⟨delay_pos, ?_⟩
  intro F _ _ S p l a s t ht X hx i α x ha hb j
  dsimp only
  constructor
  · intro D hD sh u
    obtain ⟨i,rfl⟩ := (a.arr s).legEquiv.surjective i
    cases x
    · exact sup_eq_left.mpr (at_path ht hx ha hD sh u).2.span
    · obtain ⟨β,e,hβ⟩ := hb rfl
      refine diamond ?_ (at_path ht hx hβ hD sh u)
      let f := (algebraMap ℚ_[p.val] (FrameC p)).comp (algebraMap ℚ ℚ_[p.val])
      change f.mapMatrix α.val + f.mapMatrix β.val = 1
      rw [← map_add, e, map_one]
  · rw [caliber ht hx, caliber ht hx, groove_mainR, add_sub_cancel_right]

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak
