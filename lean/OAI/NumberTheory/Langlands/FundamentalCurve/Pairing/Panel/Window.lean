module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ordinary
public import OAI.NumberTheory.Langlands.FundamentalCurve.SeeMap
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Pair
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic

/-!
# Pricing principal corrections

Suppose a principal after deletion is small at all transverse readings,
and approximately has order zero. Thus powers clear by a gate `g` raised
to a relatively small exponent. On poses seeing that gate, transverse
control gives a small cost for cleared numerators, after dyadic powering.
Using a second gate vanishing on unsafe poses gives control everywhere,
hence cheap charge.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
open CategoryTheory Sites Forms HeckeLFunctions PrimeSpectrum Filter

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k} {F : Panel K b B} {d : Deco B}

/-- A window and cutoff. -/
structure Window (F : Panel K b B) (d : Deco B) (g : B) : Prop where
  unit : IsUnit (d.mer g)
  cutoff : ∃ z : B, IsUnit (d.mer z) ∧ ∀ p, ¬ IsUnit (F.eval p g) → F.eval p z = 0

variable {g : B}

lemma Window.lands (h : F.Window d g) : Reg.Lands d.mer (basicOpen g) :=
  Orders.lands_basic _ h.unit

/-- Clearance. -/
def Clears (g : B) (ε : ℝ) (x : Reg.O (basicOpen g)) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ a : B, Reg.inc (basicOpen g) a =
    Reg.inc _ (g ^ ⌈l * ε⌉₊) * x ^ l

lemma cheap_prin {p : ℝ} {a b : B} (ha : (a,p) ∈ F.catalog) (hb : (b,p) ∈ F.catalog)
    (hunit : IsUnit (d.mer b)) {l : ℕ} (hl : 0 < l) (u : d.Merˣ)
    (eqn : d.mer a = (d.mer b) * (u : d.Mer) ^ l) :
    F.Cheap d (Trop.prin k u) (2 * (p / l)) := by
  unfold Cheap
  rw [Trop.abs_prin, two_mul]
  exact .add (.pair ha hb hunit hl u.isUnit eqn)
    (.pair hb ha (by rw [eqn]; exact hunit.mul (u.isUnit.pow _)) hl (u⁻¹).isUnit
      (by rw [eqn, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]))

lemma cheap_prin_some (v : K.Valid) (u : d.Merˣ) :
    ∃ t, F.Cheap d (Trop.prin k u) t := by
  obtain ⟨⟨a,b⟩,eqn⟩ := IsLocalization.surj d.denom
    (S := Localization d.denom) (u : d.Mer)
  obtain ⟨c,hc,hca⟩ := F.bound v a
  obtain ⟨e,he,heb⟩ := F.bound v b
  have hp : 0 < c + e + 1 := by positivity
  exact ⟨_, cheap_prin ⟨hp, hca.mono (by linarith)⟩ ⟨hp, heb.mono (by linarith)⟩
    (d.mer_unit b.2) Nat.zero_lt_one u (by rw [pow_one,mul_comm]; exact eqn.symm)⟩

variable (F)

/-- Poses seeing g. -/
abbrev Safe (g : B) := {p // IsUnit (F.eval p g)}

lemma sees_safe (p : ℕ → F.Safe g) :
    (F.reading (fun i => (p i).1)).Sees (basicOpen g) :=
  Reading.sees_of_basic le_rfl (fun i => (p i).2)

/-- Reading on a window. -/
abbrev wRead (p : ℕ → F.Safe g) :=
  (F.reading (fun i => (p i).1)).see (F.sees_safe p)

/-- Evaluation on a window. -/
abbrev wEval (p : F.Safe g) :=
  (F.wRead (fun _ => p)).eval 0

lemma wEval_inc (p : F.Safe g) (x) :
    F.wEval p (Reg.inc _ x) = F.eval p.1 x :=
  Reading.see_inc ..

lemma wRead_eval (p : ℕ → F.Safe g) (i x) :
    (F.wRead p).eval i x = F.wEval (p i) x := by
  have := Reading.eval_see_map (F.sees_safe p) (F.sees_safe (fun _ => p i)) (𝟙 _)
    le_rfl (fun _ hx _ => hx i) (AlgHom.id _ _) i 0 (fun _ => rfl) x
  erw [Reg.pullO_id, Reg.resO_refl] at this
  exact this.symm

variable {F} [Points k] [NeZero n] {m : Metering K}
  {ε : ℝ} {u : (Reg.O (basicOpen g))ˣ}

/-- A power is small at every safe pose. -/
lemma Slim.small_power (v : m.Valid) (hε : 0 < ε)
    (h : F.Slim m (basicOpen g) ε (Trop.prin k u)) :
    ∃ l : ℕ, 0 < l ∧ 1 ≤ l * ε ∧
      ∀ p : F.Safe g, m.perp (F.wEval p (↑u ^ l)) ≤ 2 * (l * ε) * K.weight p.1 := by
  have := v.regular
  have := v.transverse
  have he := uniform_power (m := K.meter) m.perp u.isUnit (2 * ε)
    (fun p : F.Safe g => K.weight p.1) (fun p => F.wEval p u)
    (fun p => ⟨F.wRead p, (F.ok v.toValid _).see _, fun _ => rfl, fun _ => wRead_eval ..,
      lt_of_le_of_lt (le_trans (OrderHomClass.monotone _
        (by rw [Trop.pair_unit]; exact sup_le (abs_nonneg _) (le_abs_self _)))
        (h _ (F.sees_safe p))) (by linarith)⟩)
  have gt : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨j,hj,hj'⟩ := (he.and (gt.eventually (eventually_ge_atTop (1/ε)))).exists
  refine ⟨2 ^ j, by positivity, by push_cast; exact (div_le_iff₀ hε).mp hj', fun p => ?_⟩
  rw [map_pow, mul_comm _ ε, ← mul_assoc]
  push_cast
  exact hj p

private lemma numerator (v : m.Valid) {a b : B} {x : Reg.O (basicOpen g)}
    (eqn : Reg.inc _ a = Reg.inc _ b * x)
    (hz : ∀ p, ¬ IsUnit (F.eval p g) → F.eval p a = 0)
    {s t : ℝ} (hst : 0 ≤ s + t) (hb : F.Bound b s)
    (hx : ∀ p : F.Safe g, m.perp (F.wEval p x) ≤ t * K.weight p.1) :
    F.Bound a (s+t) := by
  have := v.regular
  intro p
  by_cases hp : IsUnit (F.eval p g)
  · let q : F.Safe g := ⟨p,hp⟩
    have eqe : F.eval p a = F.eval p b * F.wEval q x := by
      change F.eval q.1 a = _
      rw [← wEval_inc, eqn, map_mul, wEval_inc]
    have rat : K.meter.rat (F.wEval q x) :=
      ((F.ok v.toValid _).see (F.sees_safe (fun _ => q))).rat 0 x
    have hb' := F.strict v.toValid p b
    rw [← v.perp_eq (F.strict v.toValid p a), eqe, add_mul]
    refine (v.transverse.mul hb'.rat rat).trans (add_le_add ?_ (hx q))
    rw [v.perp_eq hb']
    exact hb p
  · let := v.toValid.play
    rw [hz p hp, K.s.height_zero]
    exact mul_nonneg hst (K.weight_pos _).le

theorem Window.cheap (w : F.Window d g) (v : m.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {u : (Reg.O (basicOpen g))ˣ},
      Clears g ε u → F.Slim m (basicOpen g) ε (Trop.prin k u) →
      F.Cheap d (Trop.map (Reg.evalO d.mer w.lands).hom (Trop.prin k u)) (C * ε) := by
  obtain ⟨z,hz,hz'⟩ := w.cutoff
  obtain ⟨cz,hcz,bz⟩ := F.bound v.toValid z
  obtain ⟨cg,hcg,bg⟩ := F.bound v.toValid g
  let s := cz + 2 * cg
  have hs : 0 ≤ s := by unfold s; positivity
  refine ⟨2*(s+2), by positivity, ?_⟩
  intro ε hε u hc hu
  obtain ⟨l,hl,hl',hlx⟩ := hu.small_power v hε
  let t := l * ε
  have ht : 0 < t := one_pos.trans_le hl'
  let b := z * g ^ ⌈t⌉₊
  have hb : IsUnit (d.mer b) := by
    change IsUnit (d.mer.hom (z * g ^ ⌈t⌉₊))
    rw [map_mul,map_pow]
    exact hz.mul (w.unit.pow _)
  have bb : F.Bound b (s * t) := by
    refine (bz.mul v.toValid (bg.pow v.toValid ⌈t⌉₊)).mono ?_
    have e : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
      change 1 ≤ t at hl'
      linarith [Nat.ceil_lt_add_one ht.le]
    unfold s
    rw [add_mul, show 2*cg*t = 2*t*cg by ring]
    exact add_le_add (le_mul_of_one_le_right hcz hl') (mul_le_mul_of_nonneg_right e hcg)
  obtain ⟨a,ha⟩ := hc l hl
  have eqn : Reg.inc (basicOpen g) (z * a) = Reg.inc _ b * (u : Reg.O (basicOpen g)) ^ l := by
    unfold b
    rw [map_mul,map_mul,ha,mul_assoc]
  have bp : 0 < s*t + 2*t := by positivity
  have ba := numerator v eqn (fun p hp => by rw [map_mul,hz' p hp, zero_mul]) bp.le bb hlx
  let f := Reg.evalO d.mer w.lands
  have q : d.mer (z*a) = d.mer b * f (u : Reg.O (basicOpen g)) ^ l := by
    have hq := congrArg (fun x => f x) eqn
    dsimp only [f] at hq
    rwa [← ConcreteCategory.comp_apply, Reg.inc_evalO, map_mul (ConcreteCategory.hom (Reg.evalO d.mer w.lands)),map_pow, ← ConcreteCategory.comp_apply,
      Reg.inc_evalO] at hq
  have g := cheap_prin ⟨bp,ba⟩ ⟨bp,bb.mono (by linarith)⟩ hb hl (unitsMap f u) q
  rw [show 2 * ((s*t+2*t) / l) = 2*(s+2)*ε by unfold t; field_simp] at g
  rw [Trop.map_prin]
  exact g

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
