module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Pose
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Size
import Mathlib.Analysis.Real.Cardinality

/-!
# Suitability of poses
-/

@[expose] public section

noncomputable section

/-!
## Pitch estimates give model readings
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Filter

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}

namespace Scope

variable {E : Nat.Primes → Type} (D : Scope E d)

def Bounded (f : ℝ → d.R) (p : Nat.Primes) :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : ℝ) (e : E p), (D.window e).pole (c * Real.exp x) (f x)

structure Pitched (f : ℝ → d.R) (p : Nat.Primes) : Prop where
  strict (x : ℝ) (e : E p) : (D.window e).pole 0 (f x)
  pitch (r : ℝ) : 0 < r → ∃ c : ℝ, 0 < c ∧
    ∀ (x y : ℝ) (e : E p), (x : Pitch p) = y →
    ∀ t, 0 ≤ t → t ≤ c * Real.exp x → t ≤ c * Real.exp y →
      (D.window e).q 0 t (f x - f y) ≤ r

variable {D} {f : ℝ → d.R} {l : Probe E}

theorem Bounded.safe (h : D.Bounded f l.p) {x} (hx : l.Slow x) :
    (D.lens l).Safe (f ∘ x) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨b,hb,g⟩ := hx
  refine ⟨c*b, mul_nonneg hc hb, g.mono fun n gn => ?_⟩
  rw [mul_assoc]
  exact (D.law _).pole_mono (h _ _) (mul_le_mul_of_nonneg_left gn hc)

theorem Pitched.bound (h : D.Pitched f l.p) (x : Times) : (D.lens l).Bound 0 (f ∘ x) :=
  ⟨le_rfl, .of_forall fun _ => by rw [zero_mul]; exact h.strict _ _⟩

theorem Pitched.null (h : D.Pitched f l.p) {x y} (hx : l.Fast x) (hy : l.Fast y)
    (e : l.pitch x = l.pitch y) :
    (D.lens l).Null ((f ∘ x) - (f ∘ y)) := by
  have neg := (Lens.Bound.scalar (D.lens l) (-1)).mul (h.bound y)
  rw [zero_add,map_neg,map_one,neg_one_mul] at neg
  have b : (D.lens l).Bound 0 ((f ∘ x) - (f ∘ y)) := by rw [sub_eq_add_neg]; exact (h.bound x).add neg
  rw [b.null_iff]
  intro r hr t ht
  obtain ⟨c,hc,g⟩ := h.pitch r hr
  refine ((hx.2 (c / t) (by positivity)).and (hy.2 (c / t) (by positivity))).mono ?_
  intro n z
  rw [zero_mul]
  apply g _ _ _ (congrFun e n) _ (mul_nonneg ht.le (l.nonneg n))
  · exact (mul_le_mul_of_nonneg_left z.1 ht.le).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'])
  · exact (mul_le_mul_of_nonneg_left z.2 ht.le).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'])

theorem admission {s} (hs : ∀ t, f t ∈ d.onWord s) {S : Retained}
    (bounded : ∀ p, D.Bounded f p) (pitched : ∀ p ∈ S, D.Pitched f p)
    (a : Kept E S) : ∃ x, ∀ r, D.Reads f a.val r x := by
  obtain ⟨⟨(_|l|l),c⟩,k⟩ := a
  · exact ⟨_,fun _ => rfl⟩
  · exact ⟨_,fun _ => ⟨⟨(bounded _).safe c.2,s,fun _ => hs _⟩, rfl⟩⟩
  · have h := pitched _ k
    let b (x) : (D.lens l).seq := ⟨f ∘ x,⟨_,h.bound _⟩,s,fun _ => hs _⟩
    obtain ⟨y,ry,ey⟩ := c.rep
    refine ⟨(D.lens l).send (b y),fun ⟨x,rx,ex⟩ => ⟨(b x).property,?_⟩⟩
    change (D.lens l).send (b x) = _
    rw [← sub_eq_zero, ← map_sub, Lens.send_zero]
    exact h.null rx ry (ex.trans ey.symm)

end Scope
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

/-!
## Commutation by approximation in rank
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Filter

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}

namespace Scope

variable {E : Nat.Primes → Type} (D : Scope E d)

/-- Commutation closed for rational or arbitrary rank convergence
in the generic model; here ask it for all elements. -/
def Closed := ∀ x y, (∀ r, 0 < r → ∃ z, Commute z y ∧ D.rank (x - z) ≤ r) →
  Commute x y

variable {D}

/-- Commutes at a model if approximated uniformly in generic rank
by commuting operators. No common pole bound needed for this step. -/
theorem Reads.commute_of_approx (closed : D.Closed)
    {f : ℝ → d.R} {a : Pose E} {i : a.Rep} {x y : (D.model a).R}
    (h : D.Reads f a i x)
    (approx : ∀ r, 0 < r → ∃ g z, D.Reads g a i z ∧ Commute z y ∧
      ∀ t, D.rank (f t - g t) ≤ r) :
    Commute x y := by
  obtain ⟨(_|l|l),c⟩ := a
  · refine closed _ _ (fun r hr => ?_)
    obtain ⟨g,z,e,hz,hg⟩ := approx r hr
    change x = _ at h; change z = _ at e
    exact ⟨z,hz,by rw [h,e]; exact hg _⟩
  all_goals
    obtain ⟨_,rfl⟩ := h
    apply (D.lens l).commute_of_approx
    intro r hr
    obtain ⟨g,_,⟨hg,rfl⟩,c,b⟩ := approx r hr
    exact ⟨⟨_,hg⟩, c, .of_forall fun _ => b _⟩

end Scope
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

/-!
## Restricting palettes to models over a subtype
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Cardinal Shadow

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {m : M → Model k P}
variable (Q : M → Prop)

def restrict (t : Token m) : Token (fun a : Subtype Q => m a.val) where
  wire := t.wire
  seed i a := t.seed i a.val
  valid := t.valid
  move := t.move
  commute := t.commute

def inflate (t : Token (fun a : Subtype Q => m a.val)) : Token m where
  wire := t.wire
  seed i a s x := ∃ h, t.seed i ⟨a,h⟩ s x
  valid := by
    rintro _ _ _ _ ⟨h,g⟩; exact t.valid g
  move := by
    rintro _ _ _ _ p ⟨h,g⟩; exact ⟨h,t.move p g⟩
  commute := by
    rintro _ _ _ _ _ _ ⟨_,g⟩ ⟨_,g'⟩; exact t.commute g g'

theorem restrict_inflate (t) : restrict Q (inflate (m := m) Q t) = t := by
  ext i a s x
  · rfl
  · exact ⟨fun ⟨_,g⟩ => g, fun g => ⟨a.property,g⟩⟩

def restrictPalette (c : Palette m) : Palette (fun a : Subtype Q => m a.val) where
  color i := restrict Q (c.color i)
  wire := c.wire
  full t := by
    refine le_antisymm ((mk_subtype_le _).trans P.size) ((c.full (inflate Q t)).ge.trans ?_)
    apply mk_subtype_mono
    intro i g
    exact (congrArg (restrict Q) g).trans (restrict_inflate Q t)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

/-!
## Pose cardinality and existence of palettes
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Filter

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}

namespace Scope

variable {E : Nat.Primes → Type} (D : Scope E d)

open Cardinal Shadow.Size

variable {h : Cardinal.{0}} (hc : 𝔠 ≤ h)
include hc

private theorem hc' : ℵ₀ ≤ 2 ^ h :=
  aleph0_le_continuum.trans (hc.trans (cantor _).le)

private theorem real_size : #ℝ ≤ 2 ^ h := by
  rw [mk_real]; exact hc.trans (cantor _).le

private theorem seq_size {α : Type} (hα : #α ≤ 2 ^ h) : #(ℕ → α) ≤ 2 ^ h := by
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  refine (power_le_power_right hα).trans ?_
  rw [← power_mul]
  have a := aleph0_le_continuum.trans hc
  exact power_le_power_left (by simp) (mul_le_of_le a le_rfl a)

private theorem ultra_size : #(Ultrafilter ℕ) ≤ 2 ^ h := by
  have i : Function.Injective (fun u : Ultrafilter ℕ => u.toFilter.sets) :=
    fun _ _ e => Ultrafilter.coe_injective (Filter.ext (fun s =>
      iff_of_eq (congrArg (fun x : Set (Set ℕ) => s ∈ x) e)))
  apply (mk_le_of_injective i).trans
  rw [mk_set, mk_set, mk_nat]
  exact power_le_power_left (by simp) hc

private theorem probe_size (small : ∀ p, #(E p) ≤ 2 ^ h) : #(Probe E) ≤ 2 ^ h := by
  let f : Probe E → (Σ p, (ℕ → E p) × Ultrafilter ℕ × Times) :=
    fun l => ⟨l.p,l.point,l.u,l.s⟩
  have hf : Function.Injective f := by
    rintro ⟨⟩ ⟨⟩ e
    cases e; rfl
  apply (mk_le_of_injective hf).trans
  exact sigma_bound (hc' hc) (mk_le_aleph0.trans (hc' hc)) fun p =>
    prod_bound (hc' hc) (seq_size hc (small p))
      (prod_bound (hc' hc) (ultra_size hc) (seq_size hc (real_size hc)))

private theorem axis_size (small : ∀ p, #(E p) ≤ 2 ^ h) : #(Axis E) ≤ 2 ^ h := by
  let f : Unit ⊕ Probe E ⊕ Probe E → Axis E :=
    Sum.elim (fun _ => .gen) (Sum.elim .low .high)
  have hf : Function.Surjective f := by
    rintro (_ | l | l)
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr (.inl l),rfl⟩
    · exact ⟨.inr (.inr l),rfl⟩
  refine (mk_le_of_surjective hf).trans ?_
  rw [mk_sum, mk_sum]
  simp only [lift_id]
  have b := probe_size hc small
  exact add_le_of_le (hc' hc) (mk_le_aleph0.trans (hc' hc)) (add_le_of_le (hc' hc) b b)

theorem pose_size (small : ∀ p, #(E p) ≤ 2 ^ h) : #(Pose E) ≤ 2 ^ h := by
  have j : Function.Surjective (fun x : Σ a : Axis E, a.Setting => Pose.mk x.1 x.2) :=
    fun b => ⟨⟨_,b.setting⟩,rfl⟩
  refine (mk_le_of_surjective j).trans (sigma_bound (hc' hc) (axis_size hc small) ?_)
  have t := seq_size hc (real_size hc)
  rintro (_ | l | l)
  · exact real_size hc
  · exact (mk_subtype_le _).trans t
  · have i : Function.Injective (fun c : l.Class => c.rep.choose) := fun c b e =>
      Probe.Class.ext (c.rep.choose_spec.2.symm.trans ((congrArg l.pitch e).trans b.rep.choose_spec.2))
    exact (mk_le_of_injective i).trans t

theorem hasPalette (hw : #W ≤ 2 ^ h) (hd : ∀ s, #(d.onWord s) ≤ 2 ^ h)
    (small : ∀ p, #(E p) ≤ 2 ^ h) (big : 2 ^ ((2 : Cardinal.{0}) ^ h) ≤ P.κ) :
    Nonempty (Palette D.model) := by
  apply palette_nonempty
  refine (token_bound (hc' hc) hw ((cantor _).le.trans big)
    (pose_size hc small) ?_).trans big
  rintro ⟨(_ | l | l),_⟩ s
  · exact hd s
  · exact ((D.lens l).model_size s).trans (seq_size hc (hd s))
  · exact ((D.lens l).model_size s).trans (seq_size hc (hd s))

end Scope
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
