module
public import OAI.NumberTheory.RankCircuits.EC.Tower
public import OAI.NumberTheory.RankCircuits.EC.SeedHeight
public import OAI.NumberTheory.RankCircuits.EC.MetricExists

/-!
# Environment from independent rational points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
namespace Model

def cutoff (E : Model) (rad : ℤ) :=
  11 + rad.natAbs + (4*E.a^3 + 27*E.b^2).natAbs

variable {E : Model} {rad : ℤ} {p : Nat.Primes}

lemma clean_cutoff (hne : rad ≠ 0) (hp : E.cutoff rad ≤ p.val) :
    E.Good p ∧ 11 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ rad := by
  unfold cutoff at hp
  refine ⟨⟨by omega, fun d => ?_⟩, by omega, fun d => ?_⟩
  · have := Int.natAbs_le_of_dvd_ne_zero d E.disc; omega
  · have := Int.natAbs_le_of_dvd_ne_zero d hne; omega

def through (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype Nat.Prime

lemma mem_through {n} : p ∈ through n ↔ p.val ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

end Model

open Model
variable {r : ℕ} {rad : ℤ}

namespace Geo
variable {E : Geo} {S : Shoots r} {ell : Nat.Primes}

lemma tors_sep (E : Geo) (p : Nat.Primes) (e : ℂ ≃+* Cp p) (P)
    (ne : P ≠ 0) (ht : IsOfFinAddOrder P) {C : ℕ}
    (hc : E.Cgeo ≤ C) (hp : p.val ≤ C) :
    1 / (C : ℝ) ≤ E.delta (.fin e) P := by
  have large := p.prop.two_le
  rcases (E.rho_le_one (.fin e) P).eq_or_lt with eq|lt
  · mist only [E.slack_max (.fin e),eq,large,hc,hp]
  · mist only [E.rho_tors e ne ht,E.delta_small _ lt,large,hp]

lemma build_env (hr : 0 < r) (hne : rad ≠ 0)
    (hell : E.cutoff rad ≤ ell.val)
    (h : E.Primed S (through ell.val)) :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = r ∧ F.rad = rad := by
  let bad := through ell.val
  have ell_bad : ell ∈ bad := mem_through.mpr le_rfl
  obtain ⟨eg,el,er⟩ := clean_cutoff hne hell
  have clean p (hp : p ∉ bad) :=
    clean_cutoff hne (hell.trans (not_le.mp (mt mem_through.mpr hp)).le)
  have H : E.Planted S bad := ⟨h,fun p hp => (clean p hp).1⟩
  obtain ⟨v,D,hv,hd⟩ := H.vector
  obtain ⟨d,dD⟩ := exists_nat_gt D
  let C := 100 + r + E.Cgeo + bad.card + rad.natAbs + ell.val + d
  have bound (p) (hp : p ∈ bad) : p.val ≤ C :=
    (mem_through.mp hp).trans (by dsimp [C]; omega)
  obtain ⟨root,root_sq⟩ := IsAlgClosed.exists_pow_nat_eq (rad:ℂ) (by decide : 0 < 2)
  let B : Base := {
    toGeo := E
    r := r
    r_pos := hr
    seed := S.point.range
    seed_torsion := by
      rintro _ ⟨x,rfl⟩ ht
      have hzero : addOrderOf (S.point x) • x = 0 := by
        apply H.inj
        rw [map_nsmul,map_zero,addOrderOf_nsmul_eq_zero]
      have hx := nsmul_right_injective ht.addOrderOf_pos.ne'
        (hzero.trans (smul_zero _).symm)
      rw [hx,map_zero]
    seed_fixed := by rintro g _ ⟨x,rfl⟩; exact H.rat x g
    vec := v
    arch_seed := by rintro g _ ⟨x,rfl⟩; exact hv g x
    fin_seed := by rintro p e _ ⟨x,rfl⟩; exact H.log_fin p e x
    ell := ell
    ell_large := el
    ell_good := eg
    ell_seed := by
      rintro e _ ⟨x,rfl⟩; rw [H.delta_fin]; exact H.small ell ell_bad e x
    rad := rad
    rad_ne := hne
    ell_rad := er
    root := root
    root_sq := root_sq
    bad := bad
    ell_bad := ell_bad
    clean_good := H.good
    clean_large := fun p hp => (clean p hp).2.1
    clean_rad := fun p hp => (clean p hp).2.2
    C := C
    C_large := by dsimp [C]; omega
    C_dom := by dsimp [C]; omega
    bad_le := bound
    dense := by
      intro t
      obtain ⟨x,hx⟩ := hd t
      have le : d ≤ C := Nat.le_add_left ..
      exact ⟨_,⟨x,rfl⟩,(hx.trans dD.le).trans (by exact_mod_cast le)⟩
    sep := fun p hp e P ne ht =>
      E.tors_sep p e P ne ht (by dsimp [C]; omega) (bound p hp) }
  let T : B.Tune (Fin r ⊕ Bool) :=
    ⟨S.gen,S.generates,h.bar_ok,h.all_fixed⟩
  exact T.exists_env

end Geo

lemma Model.env {E : Model} (hr : 0 < r) (hne : rad ≠ 0)
    {a : Steps r →+ Pt} (ha : Function.Injective a)
    (rat : ∀ x, E.Rational (a x)) :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = r ∧ F.rad = rad := by
  obtain ⟨ell,hell⟩ : ∃ p : Nat.Primes, E.cutoff rad ≤ p.val := by
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (E.cutoff rad)
    exact ⟨⟨p,prime⟩,hp⟩
  obtain ⟨S,hS⟩ := prepare ha rat (through ell.val)
  obtain ⟨M,a,b,h⟩ := hS.prime
  obtain ⟨G,rfl⟩ := M.exists_geo
  have hcut : G.cutoff rad ≤ ell.val := by rw [cutoff,a,b]; exact hell
  rw [← a,← b]
  exact Geo.build_env hr hne hcut h

end OAI.NumberTheory.RankCircuits.EC
