module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Lift

/-!
# Making an exact cycle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

variable {D : Definite S}

def old (h : q ∉ S) (s : ℤ) : Module.End ℂ D.aut :=
  (s : ℂ) • LinearMap.id - fricke D.aut h

lemma old_apply (h : q ∉ S) (s : ℤ) (v : D.aut) :
    old h s v = (s : ℂ) • v - fricke D.aut h v := rfl

lemma old_local (h : q ∉ S) (s : ℤ) (k : r ∉ S) (ne : q ≠ r) :
    LocalMap D.aut k (old h s) := by
  intro x v
  rw [old_apply, old_apply, map_sub, map_smul,
      (local_away h D.aut (split_sg_of_ne k ne x)).map_fricke]

lemma old_respects (h : q ∉ S) (s : ℤ) (H) : Respects (D := D) q H (old h s) := by
  intro g hg v
  rw [old_apply, old_apply, map_sub, map_smul, (local_away h D.aut hg.2).map_fricke]

structure Start (p : Primes) (h : q ∉ S) (s : ℤ) (v : D.aut) : Prop where
  sign : s^2 = 1
  prim : Primitive p v
  sp : v ∈ sphere D.aut h
  t : ∃ c, heck D.aut h v = c • v ∧ Red p c ((s : ZMod p) * (q.val + 1))
  z : ∃ c, cent D.aut h v = c • v ∧ Red p c 1

def GapUnit (p : Primes) (k : r ∉ S) (v : D.aut) : Prop :=
  ∃ c, Integral p c ∧ c • gap D.aut k v = v

variable {h : q ∉ S} {k : r ∉ S} {s : ℤ} {v : D.aut}

lemma GapUnit.mk {c : ℂ} (eig : gap D.aut k v = c • v)
    {d : ZMod p} (rd : Red p c d) (ne : d ≠ 0) : GapUnit p k v := by
  have nc : c ≠ 0 := fun e => (zero_ne_one' ℝ) (by simpa [e] using rd.pnorm_eq_one ne)
  exact ⟨_, (rd.inv ne).integral, by rw [eig, smul_smul, inv_mul_cancel₀ nc, one_smul]⟩

lemma GapUnit.oldUnit (g : GapUnit p k v) (ne : q ≠ r) :
    GapUnit p k (old h s v) := by
  obtain ⟨c, i, e⟩ := g
  exact ⟨c, i, by rw [← (old_local h s k ne).map_gap, ← map_smul, e]⟩

namespace Start

variable [Hecke] (a : Start p h s v)
include a

lemma old_iw : old h s v ∈ iw D.aut h :=
  Submodule.sub_mem _ (Submodule.smul_mem _ (s : ℂ) (sphere_le _ _ a.sp))
    (fricke_mem (sphere_le _ _ a.sp))

omit [Hecke] in
lemma whole : Whole p (old h s v) :=
  (a.prim.1.smul (Integral.intCast p s)).sub (a.prim.1.act _)

lemma fricke_near :
    Near p (fricke D.aut h (old h s v)) ((-(s : ℂ)) • old h s v) := by
  obtain ⟨z, e, hz⟩ := a.z
  have sq : (s : ℂ)*(s : ℂ) = 1 := by rw [← pow_two, ← Int.cast_pow, a.sign, Int.cast_one]
  rw [old_apply, map_sub, map_smul, fricke_twice (sphere_le _ _ a.sp), e,
      neg_smul, smul_sub, neg_sub, smul_smul, sq]
  exact (Near.refl _).sub (Near.scalar (hz.close (Red.one p)) a.prim.1)

lemma boundary (b) :
    ∃ c, Close p c 0 ∧ bd D.aut h b (old h s v) = c • v := by
  obtain ⟨t, e, ht⟩ := a.t
  have n := (Red.natCast p q).add (Red.one p)
  cases b
  · have r := ((Red.intCast p s).mul n).sub ht
    rw [sub_self] at r
    refine ⟨_, r.close (Red.zero p), ?_⟩
    rw [bd_false, old_apply, map_sub, map_smul, bt_fixed a.sp, bt_fricke a.sp, e]
    rw [smul_smul, ← sub_smul]
  · obtain ⟨z, d, hz⟩ := a.z
    have sq : (s : ZMod p)*(s : ZMod p) = 1 := by rw [← pow_two, ← Int.cast_pow, a.sign, Int.cast_one]
    have r := ((hz.mul n).sub ((Red.intCast p s).mul ht))
    rw [← mul_assoc, sq, sub_self] at r
    refine ⟨_, r.close (Red.zero p), ?_⟩
    rw [bd_true, old_apply, map_sub, map_smul, fricke_twice (sphere_le _ _ a.sp), d,
        map_sub, map_smul, map_smul, bt_fixed a.sp, bt_fricke a.sp, e, neg_sub,
        smul_smul, smul_smul, ← sub_smul]

end Start

variable [Definite.Theory] [JLSS] [ProductTheory] [Packets] [JLResult] [Theory]

lemma Start.old_nonzero (a : Start p h s v) (odd : Odd S.card)
    (sp : v ∈ sphere D.aut k) (unit : GapUnit p k v) : ¬ Near p (old h s v) 0 := by
  intro n
  obtain ⟨z, nz, m⟩ := round p v
  have fixed g (e : D.aut.ρ g v = v) : D.aut.ρ g z = z := by
    have hz := m g 1 (by rw [e, map_one, Module.End.one_apply]; exact .refl _)
    rwa [map_one, Module.End.one_apply] at hz
  have w : Near p (fricke D.aut h v) ((s : ℂ) • v) := by
    have u := n.add (.refl (fricke D.aut h v))
    rw [old_apply, sub_add_cancel, zero_add] at u
    exact u.symm
  have killed : gap D.aut k z = 0 := by
    apply gap_kills_dup (h := h) odd
    · exact mem_sphere.mpr fun x hx => fixed _ (mem_sphere.mp a.sp x hx)
    · refine mem_sphere.mpr fun x hx => ?_
      unfold fricke
      rw [← Module.End.mul_apply, ← map_mul]
      apply m
      rw [map_mul, Module.End.mul_apply]
      exact (w.act _).trans (by rw [map_smul, mem_sphere.mp a.sp x hx]; exact w.symm)
    · exact mem_sphere.mpr fun x hx => fixed _ (mem_sphere.mp sp x hx)
  obtain ⟨c, i, e⟩ := unit
  have ng := ((bounded_gap k).near nz.symm).smul i
  rw [e, killed, smul_zero] at ng
  exact a.prim.2 ng

namespace Stage

variable {J H : Subgroup (DAd S)} (st : Stage D h k J H)
include st

private lemma tiny (a : Start p h s v) (fix : v ∈ D.aut.Fixed J)
    (unit : GapUnit p k v) (i : Bool) :
    ∃ F, Respects q H F ∧ Near p (F v) 0 ∧ F v ∈ iw D.aut h ∧
      ∀ b, bd D.aut h b (F v) = if b = i then bd D.aut h b (old h s v) else 0 := by
  obtain ⟨d, n, e⟩ := a.boundary i
  obtain ⟨c, ic, t⟩ := unit
  obtain ⟨G, r, lift⟩ := st.lift (p := p) (c := fun b => if b = i then c else 0)
    (fun b => by split; exact ic; exact Integral.zero _)
  obtain ⟨u, w⟩ := lift v fix a.prim.1
  have m := (st.raise.edgy.mp u.1).1
  refine ⟨d • G, fun g hg x => ?_, ?_, ?_, fun b => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, r g hg]
  · simpa only [LinearMap.smul_apply, zero_smul] using Near.scalar n w
  · exact Submodule.smul_mem _ d m
  · rw [LinearMap.smul_apply, map_smul, u.2]
    beta_reduce
    by_cases h : b = i
    · rw [ite_eq_left h, ite_eq_left h, t, h, e]
    · rw [ite_eq_right h, ite_eq_right h, zero_smul, smul_zero]

theorem correct (a : Start p h s v) (fix : v ∈ D.aut.Fixed J)
    (unit : GapUnit p k v) :
    ∃ F, Respects q H F ∧ Near p (F v) (old h s v) ∧ Cycle D.aut h (F v) := by
  obtain ⟨L, l, n, m, e⟩ := st.tiny a fix unit false
  obtain ⟨R, r, n', m', e'⟩ := st.tiny a fix unit true
  refine ⟨old h s - (L + R), fun g hg x => ?_, ?_,
    Submodule.sub_mem _ a.old_iw (Submodule.add_mem _ m m'), fun b => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add]
    rw [old_respects h s H g hg, l g hg, r g hg]
  · simpa only [LinearMap.sub_apply, LinearMap.add_apply, add_zero, sub_zero]
      using (Near.refl (old h s v)).sub (n.add n')
  · rw [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, e, e']
    cases b <;> simp

end Stage

end Raising
end OAI.NumberTheory.Transcendence.Modularity
