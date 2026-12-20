module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Drop
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tributary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

open Fiber

namespace Bay

variable {p q : Primes} (b : Bay p) {x : b.H}
  {L : Level} {Q : Finset Primes} {loss : ℕ → ℕ}

lemma bounce (q) (x : b.H) : Wq q 1 • Wq q 1 • x = x := by
  rw [← mul_smul]
  exact x.centered _ (Wq_sq_center _ _)

lemma lifted_new {s : ℤˣ} (hx : Sph q x)
    (h : Hec q x = ((s : ℤ) * ((q.val : ℤ) + 1)) • x) :
    New q 1 ((s : ℤ) • x - Wq q 1 • x) where
  stable := ((hx.stable _).smul _).sub (hx.stable _).W
  left := by
    rw [Lower_sub, Lower_smul, hx.lower_one, hx.lower_one_W, h, mul_smul]
    rw [← Nat.cast_succ, natCast_zsmul, sub_self]
  right := by
    rw [smul_sub, bounce, smul_comm (Wq q 1) (s : ℤ), Lower_sub, Lower_smul,
      hx.lower_one_W, hx.lower_one, h, smul_smul, ← mul_assoc]
    have : (s : ℤ) * (s : ℤ) = 1 := by
      rcases Int.units_eq_one_or s with rfl|rfl <;> simp
    rw [this, one_mul]
    rw [← Nat.cast_succ, natCast_zsmul, sub_self]

lemma order_raise [Ihara] [Chebot] {s : ℤˣ} (hx : Sph q x) {a : ℕ}
    (h : a • ((s : ℤ) • x - Wq q 1 • x) = 0) :
    a • x = 0 := by
  rw [smul_sub, smul_comm a (Wq q 1), sub_eq_add_neg, ← smul_neg] at h

  exact neg_eq_zero.mp (SymH.ihara b.diagnostic q ((hx.smul _).smul _) (hx.smul _).neg h).2

lemma raise [Ihara] [Chebot] [Cofree] [Sea] (hl : ∀ m, m ≤ loss m)
    (qp : q ≠ p) (nq : q ∉ Q) (top : L q = ⊤) :
    Pass b.wheel b.tr (b.j Q) q loss (b.pier L) (b.slip (shoal q L) (some q)) := by
  intro m d v x fx c e nz test
  obtain ⟨s,t⟩ := test.sign
  have hx := Fixed.sph fx top
  have f' := Fixed.set fx (hx.stable (flag q 1))
  refine ⟨_, ⟨(f'.smul _).sub (f'.W (by simp)), b.lifted_new hx ((b.es qp hx).symm.trans t)⟩, ?_, ?_, ?_⟩
  · apply Cool.sub
    · rcases Int.units_eq_one_or s with rfl|rfl
      · simpa using c
      · simpa using c.neg
    · exact cool_shift qp nq c _
  · intro g
    rw [map_sub, map_zsmul, tr_ga, e, smul_sub, smul_comm (v g) (s : ℤ),
      smul_comm (Wq q 1) (v g)]
  · intro h
    apply nz
    rw [← Nat.sub_add_cancel (hl m), pow_add, mul_smul, b.order_raise hx h, smul_zero]

structure Laden (q : Primes) (L : Level) (Q : Finset Primes)
    (d : ℕ) (v : GQ → ℤ_[p]) (x : b.H) : Prop where
  level : Fixed (shoal q L) x
  cool : Cool (spins p b.H Q) d x
  eigen : Patch.Eigen b.tr v x
  hit (i) : i ∈ inertia q → ∀ g, b.tr (loc q i * g) x = b.tr g x

variable [Chebot] [Cofree] [Sea] [Width]

lemma runoff_tr {f : b.H → b.H} (r : Runoff q f) (g)
    (hx : Shallow q x) : f (b.tr g x) = b.tr g (f x) := by
  classical
  obtain ⟨l,ne,e⟩ := b.replace_hec g {x,f x} (eventually_cofinite_ne q)
  rw [e _ (by simp), e _ (by simp), r.hec ne.symm hx]

namespace Laden
variable {b} {d : ℕ} {v : GQ → ℤ_[p]}

lemma shallow (h : b.Laden q L Q d v x) : Shallow q x :=
  ⟨b.alt (fun i hi => b.ringing.fixed b.awake (h.hit i hi)), b.shoal_stable h.level⟩

lemma orbit (h : b.Laden q L Q d v x) (g : GQ) : b.Laden q L Q d v (g • x) := by
  have m k : b.tr k (g • x) = g • b.tr k x := b.ringing.move _ _ _
  refine ⟨h.level.smul g, ?_, fun k => ?_, fun i hi k => ?_⟩
  · change Cool _ _ (b.current g x)
    apply h.cool.map (commute_spins _)
    exact fun _ _ _ => LinearMap.ext (fun _ => smul_comm _ _ _)
  · rw [m,h.eigen,smul_comm]
  · rw [m,h.hit i hi,m]

lemma runoff (qp : q ≠ p) (nq : q ∉ Q)
    (h : b.Laden q L Q d v x) {f : b.H → b.H} (r : Runoff q f) :
    Fixed L (f x) ∧ Cool (spins p b.H Q) d (f x) ∧ Patch.Eigen b.tr v (f x) := by
  have s := h.shallow
  refine ⟨?_,?_,fun g => ?_⟩
  · intro l
    rcases eq_or_ne l q with rfl|ne
    · exact (r.sph s).stable _
    intro k hk
    rw [← r.away (evG_hereK_ne ne.symm _) s, (fixed_set_iff.mp h.level).2 l ne k hk]
  · refine cool_relation qp nq h.cool (fun x y => Shallow q x ∧ f x = y)
      ⟨s,rfl⟩ ?_ ?_ ?_
    · rintro _ ⟨-,rfl⟩; exact r.zero
    · rintro _ _ ⟨t,rfl⟩; exact ⟨t.nsmul _, r.nsmul _ t⟩

    · rintro _ _ ⟨t,rfl⟩ l ne k
      have e := evG_hereK_ne ne.symm k
      exact ⟨(t.away e).sub t, by rw [r.sub (t.away e) t, r.away e t]⟩
  · rw [← b.runoff_tr r _ s, h.eigen]
    exact Runoff.smul b.floats r _ s

end Laden

omit [Chebot] [Cofree] [Sea] [Width] in
lemma stranded {n} (c : Case q b.H n) (s : Shallow q x)
    (ker : ∀ f, Runoff q f → f x = 0) :
    (Fr q)^2 • (n • x) = (q.val ^ 2 : ℤ_[p]) • (n • x) := by
  have new := b.drop_kernel s.fixed (fun i => ker _ (b.drop_runoff i))
  obtain ⟨f,r,k⟩ := c.mazur
  have e := k x s.alt new (ker f r)
  rw [new.up_one, smul_sub, sub_eq_zero] at e
  have m : Fr q • n • x = q.val • -(Wq q 1 • n • x) := by
    rw [smul_comm (Fr q) n, show Fr q = loc q (frob q) from rfl,
      e, smul_comm n q.val, smul_neg n, smul_comm n (Wq q 1)]
  rw [sq, mul_smul, m, smul_comm (Fr q) q.val, smul_neg (Fr q), smul_comm (Fr q) (Wq q 1),
    m, smul_comm (Wq q 1) q.val, smul_neg (Wq q 1), bounce,
    sq, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  simp

/-- Having stranded a full orbit forces bounded order. -/
lemma obstruction {q : Primes} (qp : q ≠ p) {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, ∀ y : b.H,
      (∀ g : GQ, (Fr q)^2 • n • g • y = (q.val^2 : ℤ_[p]) • n • g • y) →
      p.val ^ d • y = 0 := by
  let a := ((q.val^2 : ℤ_[p])^2 - q.val^2) * n
  have h : q.val^2 < (q.val^2)^2 := lt_self_pow₀ (one_lt_pow₀ q.property.one_lt (by decide)) (by decide)
  have ha : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne')) (by exact_mod_cast hn.ne')
  refine ⟨a.valuation, fun y e => ?_⟩
  have t : a • y = 0 := by
    have s := b.ringing.scalar b.awake (f := (Fr q)^2) (x := n • y) (a := q.val^2)
      (fun g => by rw [current_apply, current_apply, smul_comm g n, e])
    rw [map_pow, chi_Fr qp] at s
    rw [show a = _ from rfl, mul_smul, Nat.cast_smul_eq_nsmul]
    exact s
  rw [PadicInt.unitCoeff_spec ha, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at t
  exact (PadicInt.unitCoeff ha).isUnit.smul_eq_zero.mp t

structure Transits (b : Bay p) (q : Primes) (loss : ℕ → ℕ) : Prop where
  raise (L : Level) (Q : Finset Primes) : q ∉ Q → L q = ⊤ →
    Pass b.wheel b.tr (b.j Q) q loss (b.pier L) (b.slip (shoal q L) (some q))
  lower (L : Level) (Q : Finset Primes) : q ∉ Q →
    Pass b.wheel b.tr (b.j Q) q loss (b.pier (shoal q L)) (b.pier L)

lemma transits [Ihara] (qp : q ≠ p) : ∃ loss, Transits b q loss := by
  obtain ⟨n,c⟩ := b.ice qp
  obtain ⟨d,hd⟩ := b.obstruction qp c.pos
  refine ⟨(d+·), fun _ _ nq t => b.raise (fun _ => Nat.le_add_left ..) qp nq t, ?_⟩
  intro L Q nq m k v x fx cool e nz test
  by_contra no
  have h : b.Laden q L Q k v x := ⟨fx,cool,e,test.fixed⟩
  apply nz
  rw [pow_add, mul_smul]
  apply hd
  intro g
  have lg := h.orbit g
  rw [smul_comm g (p.val ^ m)]
  refine b.stranded c (lg.shallow.nsmul _) (fun f r => ?_)
  obtain ⟨l,a,t⟩ := lg.runoff qp nq r
  rw [r.nsmul _ lg.shallow]
  exact not_ne_iff.mp (fun ne => no ⟨_,l,a,t,ne⟩)

lemma passage [Ihara] :
    ∃ loss : Primes → ℕ → ℕ, ∀ q, q ≠ p → Transits b q (loss q) := by
  apply Classical.axiomOfChoice (r := fun q f => q ≠ p → Transits b q f)
  intro q
  by_cases h : q = p
  · exact ⟨id,fun ne => absurd h ne⟩
  obtain ⟨f,u⟩ := b.transits h
  exact ⟨f,fun _ => u⟩
