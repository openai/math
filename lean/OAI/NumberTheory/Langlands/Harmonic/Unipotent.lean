module

public import OAI.NumberTheory.Langlands.Harmonic.QuotientDuality

/-!
# The unipotent example and the nonsplit extension from time
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena HeckeLFunctions RAct

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {Γ : Type} [Group Γ] {n : ℕ} (s : Routine K Γ n)

open PTensor

variable (n)
private def wt0 : H.R n →L[ℂ] ℂ :=
  (H.integrate n).comp ((H.R n).mul (H.bouquet n))

variable {n}
private lemma wt0_one : H.wt0 n 1 = 1 := by
  simp [wt0,H.integrate_bouquet]

private lemma wt0_reconstruct {x} (hx : (H.R n).gr.Homog 0 x) :
    H.wt0 n x • (1 : H.R n) = x := by
  obtain ⟨_,_,_,p⟩ := H.polarized n
  have hg : (H.R n).gr.Homog 0 (H.wt0 n x • (1 : H.R n) - x) :=
    (H.R n).gr.piece 0 |>.sub_mem ((H.R n).homog_one.smul _) hx
  by_contra h
  obtain ⟨y,hy,_,k⟩ := (p _ fun _ => zero_lt_one).1.nondeg hg (sub_ne_zero.mpr h)
  rw [sub_zero] at hy
  rw [← H.reconstruct_top hy] at k
  simp [wt0,mul_sub,H.integrate_bouquet] at k
  exact k (by ring)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma end_reconstruct {d} {f : H.R n →L[ℂ] ℂ} {v}
    (recall : ∀ {x}, (H.R n).gr.Homog d x → f x • v = x)
    {x} (hx : (H.grE E n).Homog d x) :
    rightSlice f x ⊗πₜ[ℂ] v = x := by
  refine hx.twist_induction (isClosed_eq (by fun_prop) continuous_id') ?_ (by intros; simp_all)
  intro u y hy
  rw [rightSlice_tmul,map_smul,smul_apply,← map_smul,recall hy]

end

/-- Additive parameter of the Jordan block (right action).
Applies both to a cyclic group and to the additive time character. -/
structure Tick (Γ : Type) [Group Γ] where
  val : Γ → ℂ
  step (g h) : val (g*h) = val g + val h
  ne : ∃ g, val g ≠ 0

namespace Tick

def cyclic : Tick (Multiplicative ℤ) :=
  ⟨fun m => m.toAdd,by simp, ⟨.ofAdd 1,by simp⟩⟩

omit [TopologicalSpace K] in
def time : Tick (TimeGroup K) :=
  ⟨fun z => z.1.toAdd,by simp,⟨(.ofAdd 1,1), by simp⟩⟩

variable (t : Tick Γ)

lemma zero : t.val 1 = 0 := by simpa using t.step 1 1

def jordan : RAct Γ (ℂ × ℂ) where
  run g := ((ContinuousLinearMap.fst ℂ ℂ ℂ) + t.val g • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ)
  start x := by simp [t.zero]
  step _ _ _ := by simp [t.step]; ring

lemma jordan_run (g x) : t.jordan g x = (x.1 + t.val g * x.2,x.2) := rfl

lemma jordan_fixed (x) : (∀ g, t.jordan g x = x) ↔ x.2 = 0 := by
  obtain ⟨u,v⟩ := x
  obtain ⟨g,hg⟩ := t.ne
  simp [jordan_run]
  exact ⟨fun h => (h g).resolve_left hg, fun h _ => Or.inr h⟩

lemma jordan_image (g) (hg : t.val g ≠ 0) (x : ℂ × ℂ) (hx : x.2 = (0:ℂ)) :
    ∃ y, t.jordan g y - y = x := by
  obtain ⟨u,v⟩ := x
  change v = 0 at hx
  subst v
  exact ⟨(0,u / t.val g), by ext <;> simp [jordan_run]; field_simp⟩

/-- Extension of the trivial coefficient (second coordinate) by a
trivial coefficient (first coordinate) in triangular form: the projection (second coordinate)
admits no invariant lift of 1. -/
theorem no_lift :
    (∀ g z, t.jordan g (z,0) = (z,0)) ∧
    (∀ g x, (t.jordan g x).2 = x.2) ∧
    ¬ ∃ x, (∀ g, t.jordan g x = x) ∧ x.2 = 1 := by
  refine ⟨by simp [jordan_run],fun _ _ => rfl,?_⟩
  rintro ⟨x,hx,k⟩
  exact zero_ne_one (((t.jordan_fixed x).mp hx).symm.trans k)

local notation "snd" => ContinuousLinearMap.snd ℂ ℂ ℂ

lemma jordan_dual (l) : (∀ g, t.jordan.dual g l = l) ↔ ∃ z : ℂ, l = z • snd := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := t.ne
    refine ⟨l (0,1), ContinuousLinearMap.ext fun x => ?_⟩
    obtain ⟨y,hy⟩ := t.jordan_image g hg (x - x.2 • ((0,1) : ℂ × ℂ)) (by simp)
    have k := congrArg l hy
    have e := DFunLike.congr_fun (h g⁻¹) y
    rw [dual_run,inv_inv] at e
    rw [map_sub,e,sub_self,map_sub,map_smul] at k
    simpa [mul_comm] using sub_eq_zero.mp k.symm
  · rintro ⟨z,rfl⟩ g
    exact ContinuousLinearMap.ext fun x => rfl

private lemma first_iff (x) :
    x ∈ H.invarPiece s.sub t.jordan 0 ↔
    ∃ z, x = (z, (0:ℂ)) ⊗πₜ[ℂ] (1 : H.R n) := by
  constructor
  · rintro ⟨hx,k⟩
    let u := rightSlice (H.wt0 n) x
    have he : x = u ⊗πₜ[ℂ] (1 : H.R n) := (H.end_reconstruct H.wt0_reconstruct hx).symm
    have hu : u.2 = 0 := by
      refine (t.jordan_fixed u).mp (fun g => ?_)
      specialize k g
      rw [he] at k
      simpa [pullRE,H.wt0_one] using congrArg (rightSlice (H.wt0 n)) k
    exact ⟨u.1, he.trans (by rw [← hu])⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(H.R _).homog_one.twist _, fun _ => by simp [pullRE,jordan_run]⟩

private lemma top_iff (x) :
    x ∈ H.invarPiece s.sub (s.complementary t.jordan) (2*n) ↔
    ∃ z : ℂ, x = (z • snd) ⊗πₜ[ℂ] H.bouquet n := by
  have e g l :
      H.pullRE (s.sub g) (s.complementary t.jordan g) (l ⊗πₜ[ℂ] H.bouquet n) =
        (t.jordan.dual g l) ⊗πₜ[ℂ] H.bouquet n := by
    simp [pullRE,H.pullR_bouquet,Routine.complementary,twist_run,smul_smul]
  constructor
  · rintro ⟨hx,k⟩
    let l := rightSlice (H.integrate n) x
    have he : x = l ⊗πₜ[ℂ] H.bouquet n := (H.end_reconstruct H.reconstruct_top hx).symm
    obtain ⟨z,hz⟩ := (t.jordan_dual l).mp (fun g => by
      specialize k g
      rw [he,e] at k
      simpa [H.integrate_bouquet] using congrArg (rightSlice (H.integrate n)) k)
    exact ⟨z, by rw [he,hz]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨H.bouquet_homog.twist _, fun g =>
      by rw [e,(t.jordan_dual _).mpr ⟨_,rfl⟩ g]⟩

/-- ex:unipotent. Both invariant spaces are lines; the pairing is zero.
In particular for an infinite cyclic group acting by nonzero time translation. -/
theorem lines :
    (∀ x, x ∈ H.invarPiece s.sub t.jordan 0 ↔ ∃ z, x = (z,(0:ℂ)) ⊗πₜ[ℂ] (1 : H.R n)) ∧
    (∀ x, x ∈ H.invarPiece s.sub (s.complementary t.jordan) (2*n) ↔
      ∃ z : ℂ, x = (z • snd) ⊗πₜ[ℂ] H.bouquet n) ∧
    ((1,0) : ℂ × ℂ) ⊗πₜ[ℂ] (1 : H.R n) ≠ 0 ∧
    snd ⊗πₜ[ℂ] H.bouquet n ≠ 0 ∧
    ∀ x ∈ H.invarPiece s.sub t.jordan 0,
      ∀ y ∈ H.invarPiece s.sub (s.complementary t.jordan) (2*n), H.pairing n x y = 0 := by
  refine ⟨first_iff H s t,top_iff H s t,fun h => ?_,fun h => ?_,fun x hx y hy => ?_⟩
  · have e := congrArg (rightSlice (H.wt0 n)) h
    simp [H.wt0_one] at e
  · have e := DFunLike.congr_fun (congrArg (rightSlice (H.integrate n)) h) (0,1)
    simp [H.integrate_bouquet] at e
  · obtain ⟨_,rfl⟩ := (first_iff ..).mp hx
    obtain ⟨_,rfl⟩ := (top_iff ..).mp hy
    rw [pairing_tmul]
    simp

end Tick
end OAI.NumberTheory.Langlands.Harmonic
