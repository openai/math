module
public import OAI.NumberTheory.ShaFiniteness.Jets.Arena
public import OAI.NumberTheory.RankCircuits.Place.Basic
public import Mathlib.Algebra.Polynomial.Lifts

/-!

If a tuple of elements of a subfield is interpolated integrally
at integral nodes of the subfield, then it can also be interpolated
integrally over that subfield, with nonzero derivative at each
node.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open Polynomial Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {B : Type*} [CommRing B]

def polys (R : Subring B) : Subring B[X] := liftsRing R.subtype

namespace polys
variable {R : Subring B} {f g : B[X]}

lemma mem : f ∈ polys R ↔ ∀ n, f.coeff n ∈ R := by
  simp [polys, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts]

lemma cf (h : f ∈ polys R) : ∀ n, f.coeff n ∈ R := mem.mp h

lemma c {a} (ha : a ∈ R) : C a ∈ polys R := by
  rw [mem]
  intro n; rw [coeff_C]; split <;> simp_all

lemma x : X ∈ polys R := X_mem_lifts _

lemma lift : f ∈ polys R ↔ ∃ f' : R[X], f'.map R.subtype = f := mem_lifts _

lemma comp (hf : f ∈ polys R) (hg : g ∈ polys R) : f.comp g ∈ polys R := by
  obtain ⟨a,rfl⟩ := lift.mp hf
  obtain ⟨b,rfl⟩ := lift.mp hg
  exact lift.mpr ⟨a.comp b, by rw [map_comp]⟩

lemma eval (hf : f ∈ polys R) {a} (ha : a ∈ R) : f.eval a ∈ R := by
  simpa using cf (comp hf (c ha)) 0

lemma mod (hf : f ∈ polys R) (hg : g ∈ polys R) (hm : g.Monic) : f %ₘ g ∈ polys R := by
  obtain ⟨a,rfl⟩ := lift.mp hf
  obtain ⟨b,rfl⟩ := lift.mp hg
  exact lift.mpr ⟨a %ₘ b, map_modByMonic _ (monic_of_injective Subtype.val_injective hm)⟩

lemma tail (hf : f ∈ polys R) {a} (ha : a ∈ R) :
    ∃ g ∈ polys R, ∀ b, f.eval b - f.eval a = (b-a) * g.eval b := by
  refine ⟨f /ₘ (X-C a), ?_, ?_⟩
  · obtain ⟨f,rfl⟩ := lift.mp hf
    refine lift.mpr ⟨f /ₘ (X-C ⟨a,ha⟩), ?_⟩
    rw [map_divByMonic _ (monic_X_sub_C _)]
    simp
  intro b
  have h := congrArg (Polynomial.eval b) (modByMonic_add_div f (X-C a))
  simp [modByMonic_X_sub_C_eq_C_eval] at h
  rw [← h]; abel

end polys

variable {p : Nat.Primes} {e : ℂ ≃+* Cp p} {K : Amb} {s : Finset ℂ} {f : ℂ[X]}

def ball (e : ℂ ≃+* Cp p) : Subring ℂ := (cpInt p).toSubring.comap e

def slice (K : Amb) (e : ℂ ≃+* Cp p) : Subring ℂ := K.toSubring ⊓ ball e

local notation "v" => World.v (World.fin e)

lemma eval_close (hf : f ∈ polys (ball e)) {a b} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (f.eval b - f.eval a) ≤ v (b-a) := by
  obtain ⟨g,hg,h⟩ := polys.tail hf ha
  rw [h]
  rw [map_mul]; exact mul_le_of_le_one_right ((v).nonneg _) (polys.eval hg hb)

open Classical in
lemma interpolate (hs : ∀ a ∈ s, a ∈ slice K e) (hf : f ∈ polys (ball e))
    (he : ∀ a ∈ s, f.eval a ∈ K) :
    ∃ g ∈ polys (slice K e), ∀ a ∈ s, g.eval a = f.eval a := by
  induction s using Finset.induction generalizing f with
  | empty => exact ⟨0,zero_mem _,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hs he
    obtain ⟨t,ht,h⟩ := polys.tail hf hs.1.2
    obtain ⟨g,hg,hg'⟩ := ih hs.2 ht (by
      intro b hb
      have hn : b ≠ a := by rintro rfl; exact ha hb
      rw [← mul_div_cancel_left₀ (t.eval b) (sub_ne_zero.mpr hn), ← h]
      exact K.div_mem (K.sub_mem (he.2 b hb) he.1) (K.sub_mem (hs.2 b hb).1 hs.1.1))
    refine ⟨C (f.eval a) + (X-C a) * g,
      add_mem (polys.c ⟨he.1,polys.eval hf hs.1.2⟩)
        (mul_mem (sub_mem polys.x (polys.c hs.1)) hg),
      ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp [hg' b hb, ← h]

lemma perturb_derivative {R : Subring ℂ} (hs : ∀ a ∈ s, a ∈ R) (hf : f ∈ polys R) :
    ∃ g ∈ polys R, ∀ a ∈ s, g.eval a = f.eval a ∧ (derivative g).eval a ≠ 0 := by
  classical
  let t := ∏ a ∈ s, (X-C a)
  have ht : t ∈ polys R :=
    prod_mem fun a ha => sub_mem polys.x (polys.c (hs a ha))
  have : ∀ᶠ n : ℕ in cofinite, ∀ a ∈ s,
      (f + C (n:ℂ)*t).eval a = f.eval a ∧ (derivative (f + C (n:ℂ)*t)).eval a ≠ 0 := by
    rw [eventually_all_finset]
    intro a ha
    let r := ∏ b ∈ s.erase a, (X-C b)
    have eq : t = (X-C a)*r := (Finset.mul_prod_erase s _ ha).symm
    have hr : r.eval a ≠ 0 := by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun b hb => by
        simpa [sub_eq_zero] using (Finset.mem_erase.mp hb).1.symm
    have hi : Function.Injective (fun n : ℕ => (derivative f).eval a + n * r.eval a) :=
      fun _ _ h => Nat.cast_injective (mul_right_cancel₀ hr (add_left_cancel h))
    filter_upwards [hi.tendsto_cofinite.eventually (eventually_cofinite_ne 0)] with n hn
    simpa [eq, derivative_mul]
  obtain ⟨n,h⟩ := this.exists
  exact ⟨_, add_mem hf (mul_mem (polys.c (natCast_mem ..)) ht), h⟩

end OAI.NumberTheory.ShaFiniteness.Jets
