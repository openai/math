module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Script
public import OAI.NumberTheory.RankCircuits.XL.Patch.Tiny
public import OAI.NumberTheory.RankCircuits.XL.Iw.Gear

/-!
Uniform bounds by diamond descent.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
variable {M : Submodule ℤ_[p] H}

variable {x : H} {v : GQ → ℤ_[p]} {b : End ℤ_[p] H}

variable (tr v) in
def eig : Submodule ℤ_[p] H where
  carrier := {x | Eigen tr v x}
  zero_mem' g := by simp
  add_mem' hx hy g := by rw [map_add, hx g, hy g, smul_add]
  smul_mem' c _ hx g := by rw [map_smul, hx g, smul_comm]

theorem mem_eig : x ∈ eig tr v ↔ Eigen tr v x := Iff.rfl

theorem Eigen.map {f : End ℤ_[p] H} (h : Eigen tr v x)
    (hc : ∀ g, Commute f (tr g)) : Eigen tr v (f x) := by
  intro g; rw [← End.mul_apply, ← (hc _).eq, End.mul_apply, h g, map_smul]

variable (a tr) in
def gray : Submodule ℤ_[p] H :=
  eig tr (resTr a) ⊓ LinearMap.ker (p.val : End ℤ_[p] H)

theorem mem_gray : x ∈ gray a tr ↔ Eigen tr (resTr a) x ∧ p.val • x = 0 := by
  simp [gray, mem_eig, End.natCast_apply]

theorem map_gray (hx : x ∈ gray a tr) {f : End ℤ_[p] H}
    (hc : ∀ g, Commute f (tr g)) : f x ∈ gray a tr := by
  obtain ⟨e, h⟩ := mem_gray.mp hx
  rw [mem_gray, ← map_nsmul, h, map_zero]
  exact ⟨e.map hc, rfl⟩

theorem smul_eq_res (hx : p.val • x = 0) {z w : ℤ_[p]}
    (e : PadicInt.toZMod z = PadicInt.toZMod w) : z • x = w • x := by
  have : (p.val : ℤ_[p]) ∣ z - w := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← padic_zero_iff, map_sub, e, sub_self]
  obtain ⟨c, hc⟩ := this
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hx, smul_zero]

theorem Eigen.gray (h : Eigen tr v x) (hx : p.val • x = 0)
    (hv : ∀ g, PadicInt.toZMod (v g) = a.bar.tr g) : x ∈ gray a tr :=
  mem_gray.mpr ⟨fun g => (h g).trans (smul_eq_res hx ((hv g).trans (resTr_val a g).symm)), hx⟩

variable (a wheel tr M b) in
/-- Uniform parameters for all Seasons. -/
structure Primer (c F G : ℕ) : Prop where
  wheel_tr (k g) : Commute (wheel k) (tr g)
  holds_wheel : Holds (⇑wheel) M
  roll : Roller (kPieces wheel) (M ⊓ gray a tr) b c
  head : Tiny (M ⊓ chill (kPieces wheel) 1 : Submodule ℤ_[p] H) F
  core : Tiny (M ⊓ (gray a tr ⊓ b.ker) : Submodule ℤ_[p] H) G

variable {S R U : Finset Primes} {V : Finset Primes → Submodule ℤ_[p] H}

theorem Spring.primer [Gear] (s : Spring a S R wheel tr V) (h : U ⊆ R) :
    ∃ b c F G, Primer a wheel tr (V U) b c F G := by
  have m := s.base h
  have hD : Holds (⇑wheel) (V U ⊓ gray a tr) :=
    fun k _ hx => ⟨m.holds_wheel k hx.1, map_gray hx.2 (s.wheel_tr _)⟩
  obtain ⟨b, c, hb⟩ := Gear.roll a.three_le s.spin (holds_pieces hD)
    (fun _ hx => (mem_gray.mp hx.2).2) (by
      obtain ⟨C, hC⟩ := m.gk
      refine ⟨C, fun n t ht => hC n t (fun x hx => ?_)⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := ht x hx
      obtain ⟨e, hp⟩ := mem_gray.mp h2
      exact ⟨h1, hp, e, h3⟩)
  refine ⟨b, c, _, _, s.wheel_tr, m.holds_wheel, hb, Tiny.of_fin ?_, Tiny.of_fin ?_⟩
  · change (((V U ⊓ chill _ _ : Submodule ℤ_[p] H) : Set H)).Finite
    exact m.finite.subset (fun _ hx => ⟨hx.1, (s.spin.one a.three_le).mp hx.2⟩)
  · change (((V U ⊓ _ : Submodule ℤ_[p] H) : Set H)).Finite
    exact hb.finite.subset (fun _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)

variable {c F G : ℕ} {Q : Finset Primes} {J : Q → End ℤ_[p] H}
variable {W : Submodule ℤ_[p] H}
namespace Control
variable (ctl : Control wheel tr J M W)
include ctl

theorem tiny {N N' : Submodule ℤ_[p] H} {m}
    (sub : N' ≤ W) (fix : ∀ x ∈ N', ∀ i, J i x = x)
    (tn : Tiny N m)
    (map : ∀ f, (∀ g, Commute f (wheel g)) → (∀ g, Commute f (tr g)) →
      ∀ x ∈ N', f x ∈ M → f x ∈ N) :
    Tiny N' (m ^ (2 ^ Q.card : ℕ)) := by
  obtain ⟨s, num, cmm, iso⟩ := ctl.descend
  have maps (x : N') (f : s) : f.val x.val ∈ N :=
    map _ (cmm _ f.property).1 (cmm _ f.property).2 _ x.property
      ((iso _ (sub x.property) (fix _ x.property)).1 _ f.property)
  have ts : Tiny (s → N) (m ^ (2 ^ Q.card : ℕ)) :=
    tn.fn.mono (Nat.pow_le_pow_right tn.pos (by simpa using num))
  refine ts.pull (fun x f => ⟨_, maps x f⟩) ?_
  intro x y e
  have h := (x-y).property
  apply Subtype.ext
  exact sub_eq_zero.mp ((iso _ (sub h) (fix _ h)).2 (fun f hf => by
    have := congrArg Subtype.val (congrFun e ⟨f, hf⟩)
    rw [Submodule.coe_sub, map_sub, sub_eq_zero]
    exact this))

def headBill (F h : ℕ) : ℕ := F ^ (2 ^ h : ℕ)
def coreBill (G h : ℕ) : ℕ := (G ^ (2 ^ h : ℕ)) ^ (2 ^ h : ℕ)

theorem head (pr : Primer a wheel tr M b c F G) :
    Tiny (W ⊓ chill (gust wheel J) 1 : Submodule ℤ_[p] H) (headBill F Q.card) := by
  refine ctl.tiny inf_le_left (fun _ hx => (gust_one.mp hx.2).2) pr.head ?_
  intro f fw _ x hx fm
  exact ⟨fm, (mem_chill.mp hx.2).shed.map (commute_pieces fw)⟩

theorem feather {N : Submodule ℤ_[p] H}
    (dia : Diamonds wheel J) (sub : N ≤ W) (hJ : Holds J N)
    (trace : ∀ x ∈ N, ∀ i : Q, ∀ g ∈ inertia i.val, tr (loc i.val g) x = x + x) :
    Feather J N := by
  refine ⟨hJ, dia.pair, fun i x hx => ?_⟩
  obtain ⟨g, hg, hh⟩ := ctl.inertia_tr i
  have hi := hh x (sub hx)
  rw [trace x hx i g hg, map_add] at hi
  rw [map_sub, sub_eq_sub_iff_add_eq_add]
  exact hi

omit ctl in
theorem carry (pr : Primer a wheel tr M b c F G) {f : End ℤ_[p] H}
    (fw : ∀ k, Commute f (wheel k)) (hx : b x = 0) : b (f x) = 0 := by
  rw [← End.mul_apply, ← (pr.roll.rolls.commutes (commute_pieces fw)).eq,
    End.mul_apply, hx, map_zero]

theorem core (pr : Primer a wheel tr M b c F G)
    (dia : Diamonds wheel J) (dia_tr : ∀ i g, Commute (J i) (tr g))
    (hJ : Holds J W)
    (hur : ∀ q ∈ Q, a.bar.Ur q) :
    Tiny (W ⊓ (gray a tr ⊓ b.ker) : Submodule ℤ_[p] H) (coreBill G Q.card) := by
  have hF : Feather J (W ⊓ (gray a tr ⊓ b.ker)) := by
    refine ctl.feather dia inf_le_left (fun i _ hx => ⟨hJ i hx.1,
      map_gray hx.2.1 (dia_tr i), carry pr (dia.wheel i) hx.2.2⟩) ?_
    intro x hx q g hg
    obtain ⟨e, hp⟩ := mem_gray.mp hx.2.1
    rw [e, ← two_smul ℤ_[p]]
    refine smul_eq_res hp ?_
    rw [resTr_val, map_ofNat]
    change (a.bar.here q.val).tr g = 2
    rw [Resid.tr, hur _ q.property g hg]
    simp
  have tinyF := hF.tiny (m := G ^ (2 ^ Q.card : ℕ))
  rw [Fintype.card_coe] at tinyF
  apply tinyF
  refine ctl.tiny (fun _ hx => hx.1.1) (fun _ hx => (mem_fixedPart.mp hx).2)
    pr.core ?_
  exact fun _ fw ft _ hx fm => ⟨fm, map_gray hx.1.2.1 ft, carry pr fw hx.1.2.2⟩

theorem terminal (pr : Primer a wheel tr M b c F G)
    (dia : Diamonds wheel J) (dia_tr : ∀ i g, Commute (J i) (tr g))
    (hJ : Holds J W)
    {Y : Packet a} (solid : Y.Solid) (ur : ∀ q ∈ Q, Y.Ur q)
    (m : ℕ) (hx : x ∈ W) (hb : b x = 0) (e : Eigen tr (ownTr Y) x)
    (hne : p.val ^ (m * 2 ^ Q.card) • x ≠ 0) :
    ∃ y ∈ M, b y = 0 ∧ Eigen tr (ownTr Y) y ∧ p.val ^ m • y ≠ 0 := by
  by_contra! h
  have hF : Feather J (W ⊓ (eig tr (ownTr Y) ⊓ b.ker)) := by
    refine ctl.feather dia inf_le_left (fun i _ hx => ⟨hJ i hx.1,
      (mem_eig.mp hx.2.1).map (dia_tr i), carry pr (dia.wheel i) hx.2.2⟩) ?_
    intro z hz q g hg
    have two : ownTr Y (loc q.val g) = 2 := by
      apply ink_injective p
      rw [ownTr, (solid.tr _).eq, map_ofNat]
      change (Y.here q.val).tr g = 2
      rw [Lifting.tr, ur _ q.property g hg]
      simp
    rw [mem_eig.mp hz.2.1, two, two_smul]
  apply hne
  rw [← Fintype.card_coe]
  refine hF.killed m ?_ x ⟨hx, e, hb⟩
  intro z hz
  obtain ⟨⟨hz, he, hb⟩, hf⟩ := mem_fixedPart.mp hz
  obtain ⟨s, _, cmm, iso⟩ := ctl.descend
  refine (iso _ (W.nsmul_mem hz _) (fun _ => by rw [map_nsmul, hf])).2 ?_
  intro f hfs
  obtain ⟨fw, ft⟩ := cmm _ hfs
  rw [map_nsmul]
  exact h _ ((iso _ hz hf).1 _ hfs) (carry pr fw hb) ((mem_eig.mp he).map ft)

end Control

theorem Primer.sun (pr : Primer a wheel tr M b c F G) (spin : Spin wheel)
    {Y : Packet a} (solid : Y.Solid)
    (many : ∀ m : ℕ, ∃ y ∈ M, b y = 0 ∧ Eigen tr (ownTr Y) y ∧ p.val ^ m • y ≠ 0) :
    Sun wheel tr M Y := by
  refine ⟨c, fun m => ?_⟩
  let N := M ⊓ eig tr (ownTr Y)
  have holds : Holds (⇑wheel) N :=
    fun k _ hx => ⟨pr.holds_wheel k hx.1, (mem_eig.mp hx.2).map (pr.wheel_tr k)⟩
  obtain ⟨y, hy, hb, he, hm⟩ := many m
  obtain ⟨n, hn⟩ := spin.torsion y
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow p.property).mp (addOrderOf_dvd_of_nsmul_eq_zero hn)
  have mk : m < k := by
    by_contra! h
    rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hk] at hm
    exact hm (pow_dvd_pow _ h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le mk.le
  rw [pow_add] at hk
  let z := p.val ^ d • y
  have hz : z ∈ N := N.nsmul_mem ⟨hy, he⟩ _
  have ho : addOrderOf z = p.val ^ m := by
    have pos : 0 < p.val ^ d := pow_pos p.property.pos d
    have dv : p.val ^ d ∣ addOrderOf y := hk.symm ▸ dvd_mul_left _ _
    rw [addOrderOf_nsmul_of_dvd pos.ne' dv, hk, Nat.mul_div_cancel _ pos]
  refine ⟨z, hz.1, ho, pr.roll.slope N (holds_pieces holds) ?_ m z hz
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)) ?_, hz.2⟩
  · exact fun x hx hp => ⟨hx.1, (mem_eig.mp hx.2).gray hp (ownTr_val solid)⟩
  · simp [z, hb]

end
end OAI.NumberTheory.RankCircuits.XL.Patch
