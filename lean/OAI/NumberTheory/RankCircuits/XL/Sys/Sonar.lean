module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Current
public import OAI.NumberTheory.RankCircuits.XL.Sys.Clapper
public import OAI.NumberTheory.RankCircuits.XL.Sys.Mist
public import OAI.NumberTheory.RankCircuits.XL.Auto.WidthAPI
public import OAI.NumberTheory.RankCircuits.XL.Auto.CofreeAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes} {L : Level}

lemma Calm.tame (c : Calm p L) : TameLevel p L :=
  ⟨c.good, c.central, c.neat⟩

lemma chi_continuous (p : Primes) : Continuous (chi p) :=
  Units.continuous_val.comp (continuous_cycl p)

namespace Bay
variable (b : Bay p)

section
variable [Width]

lemma floats (x : b.H) : Floats p x := SymH.torsion x

lemma light (S : Submodule ℤ_[p] b.H) (g : L.Good) (h : S ≤ b.pier L) :
    Light p S where
  torsion x := by
    obtain ⟨n,e⟩ := b.floats x
    exact ⟨n,Subtype.ext e⟩
  fin := ((SymH.finite _ _ g 1).preimage Subtype.val_injective.injOn).subset <| by
    intro x hx
    change p.val • x = 0 at hx
    refine ⟨h x.property, ?_⟩
    rw [pow_one]
    exact congrArg Subtype.val hx

lemma smooth (x : b.H) (g : GQ) :
    ∀ᶠ f in 𝓝 g, b.tr f x = b.tr g x := by
  filter_upwards [salt_smooth x g, (continuous_inv.tendsto g).eventually (salt_smooth x g⁻¹),
    ((chi_continuous p).tendsto g).eventually
      ((b.floats (g⁻¹ • x)).smooth (chi p g))] with f h k e
  rw [tr_apply, tr_apply, h, k, e]

variable {b} {S : Submodule ℤ_[p] b.H}

lemma Post.light (h : b.Post S) : Light p S :=
  have ⟨_,g,l⟩ := h.level
  b.light _ g l

lemma Post.sense (h : b.Post S) : Sense S :=
  ⟨fun x _ => (b.floats x).smooth, h.light.hom_finite h.light⟩

end

include b
lemma large : 2 < p.val := b.anchor.three_le

lemma odd : Odd p.val := p.property.odd_of_ne_two b.large.ne'

/-- Pulse-to-Hecke commutation (adelic equivariance suffices). -/
lemma tr_hec (g : GQ) (q : Primes) (x : b.H) :
    b.tr g (Hec q x) = Hec q (b.tr g x) := map_Hec _ _ (b.tr_ga _) _

lemma tr_conj_smul (f g : GQ) (x : b.H) :
    b.tr (f*g*f⁻¹) (f • x) = f • b.tr g x := by
  have : chi p (f*g*f⁻¹) = chi p g := by
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  simp only [tr_apply, this, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, smul_add]
  rw [smul_comm f (chi p g)]

variable [Chebot] [Cofree]

lemma cofree : CofreeLaws p b.seed.trFr :=
  Cofree.laws b.odd b.diagnostic

lemma spills (c : Calm p L) : Spills (b.pier L) :=
  fun _ hx => by simpa only [pow_one] using! b.cofree.divisible c.tame 1 hx

lemma divide {q} (h : q ≠ p) {x : b.H} (hx : Sph q x)
    {n : ℕ} (hn : n ≠ 0) : ∃ y : b.H, Sph q y ∧ n • y = x := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have c' : Calm p (L.set q ⊤) := c.set h isOpen_univ le_top

  obtain ⟨y,fy,e⟩ := (b.spills c').by_nat hn (f.set hx)
  exact ⟨y,Fixed.sph fy (by simp),e⟩

variable [Sea]

lemma es {q} (h : q ≠ p) {x : b.H} (hx : Sph q x) :
    b.tr (Fr q) x = Hec q x := by
  obtain ⟨n,c⟩ := b.ice h
  obtain ⟨y,hy,rfl⟩ := b.divide h hx c.pos.ne'
  rw [map_nsmul, Hec_smul, tr_apply, chi_Fr h, Nat.cast_smul_eq_nsmul]
  have e := c.es y hy
  rw [SymH.centered _ _ (Zq_mem_center q), smul_sub] at e
  exact (sub_eq_zero.mp e).symm

lemma es_conj {q} (h : q ≠ p) (s : GQ) {x : b.H} (hx : Sph q x) :
    b.tr (conjFr q s) x = Hec q x := by
  rw [← smul_inv_smul s x, conjFr, tr_conj_smul, b.es h (hx.smul _), Hec_smul (r := s)]

variable [Width]

/-- Finite tests replace a pulse by an arbitrarily late Hecke operator,
even carrying an extra neighborhood test and matching a Frobenius pulse. -/
lemma replace (g : GQ) (xs : Finset b.H) {P : GQ → Prop} (hP : ∀ᶠ f in 𝓝 g, P f)
    {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q s, P (conjFr q s) ∧ Q q ∧
      (∀ x ∈ xs, b.tr g x = Hec q x) ∧
      (∀ x ∈ xs, b.tr g x = b.tr (Fr q) x) := by
  have h : ∀ᶠ f in 𝓝 g, ∀ x ∈ xs, b.tr f x = b.tr g x :=
    (eventually_all_finset _).mpr fun x _ => b.smooth x g
  have k : ∀ᶠ q in cofinite, ∀ x ∈ xs, Sph q x :=
    (eventually_all_finset _).mpr fun x _ => eventually_sph x
  obtain ⟨q,s,⟨hp,e⟩,⟨hq,ne⟩,sph⟩ := choose_conjFr g (hP.and h)
    ((hQ.and (eventually_cofinite_ne p)).and k)
  have he x hx := (e x hx).symm.trans (b.es_conj ne s (sph x hx))
  exact ⟨q,s,hp,hq,he,fun x hx => (he x hx).trans (b.es ne (sph x hx)).symm⟩

lemma replace_hec (g : GQ) (xs : Finset b.H)
    {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q, Q q ∧ ∀ x ∈ xs, b.tr g x = Hec q x :=
  have ⟨q,_,_,hq,e,_⟩ := b.replace g xs (eventually_true _) hQ
  ⟨q,hq,e⟩

lemma replace_Fr (g : GQ) (xs : Finset b.H)
    {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q, Q q ∧ ∀ x ∈ xs, b.tr g x = b.tr (Fr q) x :=
  have ⟨q,_,_,hq,_,e⟩ := b.replace g xs (eventually_true _) hQ
  ⟨q,hq,e⟩

lemma ringing : Ringing b.current (chi p) := by
  classical
  intro g f
  refine LinearMap.ext fun x => ?_
  obtain ⟨q,-,e⟩ := b.replace_hec g {x, f • x} (eventually_true _)
  change b.tr g (f • x) = f • b.tr g x
  rw [e _ (by simp), e x (by simp), Hec_smul]

lemma replace_seed (g : GQ) (xs : Finset b.H) {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    {z : X} (hz : Floats p z) {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q, Q q ∧ (∀ x ∈ xs, b.tr g x = Hec q x) ∧
      b.seed.tr g • z = b.seed.trFr q • z := by
  obtain ⟨q,s,t,hq,e,-⟩ := b.replace g xs
    ((b.seed.continuous_tr.tendsto g).eventually (hz.smooth _)) hQ
  rw [conjFr, b.seed.tr_conj] at t
  exact ⟨q,hq,e,t.symm⟩

lemma mist (g : GQ) : Mist (b.tr g) (b.seed.tr g) := by
  classical
  apply Mist.via
  intro x
  obtain ⟨q,hq,e,t⟩ := b.replace_seed g {x} (b.floats x) x.localized
  exact ⟨HecL q ℤ_[p], b.seed.trFr q, LinearMap.ext (b.tr_hec g q), e _ (by simp), t, hq⟩

lemma awake : Awake b.current := by
  refine awake_of_commutator conjInf b.anchor.h (w := clang b.anchor) rfl
    (clang_killed _ (chi p)) ?_
  intro x e
  refine (b.mist _).ker (b := 2) (by simpa using b.clang_unit.neg) ?_
  exact e.trans (two_smul ..).symm
