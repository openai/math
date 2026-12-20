module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Spool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

open Analytic Analytic.Radicals
variable {E : WeierstrassCurve ℚ} {P : Harbor E X} {N : ℕ}

variable [E.IsElliptic] [Geometry] {W : GRep p} (r : Realization E W)

lemma strand_exists (P : Harbor E X) (k : ℕ) :
    ∃ f : Lane p →ₗ[ℤ_[p]] V p, ∀ v x, Tag r P k v x → Rep (p.val^k) (f v) x := by
  obtain ⟨N,hN,hp⟩ := home_exists P
  choose t ht using tag_exists r P k
  have rep v x (h : Tag r P k v x) : ∃ y : V p, Rep (p.val^k) y x :=
    (h.horiz hp).exists_rep p (by omega)
  choose d hd using fun v => rep v _ (ht v)
  have hrep v x (h : Tag r P k v x) : Rep (p.val^k) (d v) x := by
    obtain ⟨y,hy⟩ := rep v x h
    exact (((hd v).eq_iff hy (NeZero.ne _)).mpr ((ht v).ratio h)) ▸ hy
  have ha (v w) : d (v+w) = d v + d w :=
    (hrep _ _ ((ht v).mul (ht w))).unique ((hd v).add (hd w)) (NeZero.ne _)
  let f : Lane p →+ V p := ⟨⟨d,by simpa using ha 0 0⟩,ha⟩
  refine ⟨{ f with map_smul' := fun a v => ?_ }, hrep⟩
  change f (a • v) = a • f v
  have kill (v) : (p.val^k : ℕ) • f v = 0 := (hd v).kill
  let n := (Auto.residue p k a).val
  have hr : Auto.residue p k a = Auto.residue p k (n : ℤ_[p]) := by simp [n]
  obtain ⟨b,hb⟩ := (Auto.residue_eq_iff ..).mp hr
  rw [Primary.smul_congr p (kill v) hr, Nat.cast_smul_eq_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← map_sub, ← sub_smul,
      hb,mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,kill]


def strand (P : Harbor E X) (k : ℕ) : Lane p →ₗ[ℤ_[p]] V p :=
  (strand_exists r P k).choose

variable {r} {v : Lane p} {x : X}

lemma strand_rep (h : Tag r P k v x) : Rep (p.val^k) (strand r P k v) x :=
  (strand_exists r P k).choose_spec v x h

variable (r)

lemma strand_kill (P : Harbor E X) (k) (v) : (p.val^k : ℕ) • strand r P k v = 0 := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  exact (strand_rep h).kill

lemma strand_at (hp : Home N P) (k) (v) : At N (strand r P k v) := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  exact (strand_rep h).gives_at (h.horiz hp)

lemma strand_compat (P : Harbor E X) (k) (v) :
    strand r P k v = p.val • strand r P (k+1) v := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  have hn := strand_rep h.advance
  rw [map_nsmul,pow_succ] at hn
  exact ((strand_rep h).raise p.val).unique hn (NeZero.ne _)

lemma strand_transport (g : GQ) (s : X ≃+* X) (hs : ∀ z, s (constX (arch z)) = constX (arch (g z)))
    (a : V p → V p) (ha : ∀ n y x, Rep n y x → Rep n (a y) (s x))
    (P : Harbor E X) (k) (v) :
    a (strand r P k v) = strand r (Pt.act s.toRingHom P) k (W.rho g *ᵥ v) := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  exact (ha _ _ _ (strand_rep h)).unique (strand_rep (h.transport g s hs)) (NeZero.ne _)

/-- Vanishing would force all x-coordinates of division points to be defined on
the finite level (assuming horizontal detection). -/
lemma strand_capture (hp : Home N P)
    (hd : ∀ x, Horiz (full N) (p.val^k) x → (∃ y, y^(p.val^k) = x) →
      ∃ y ∈ full N, y^(p.val^k) = x)
    (hz : ∀ v, strand r P k v = 0) (Q : Fleet p k (peak P)) :
    ∃ z ∈ full N, liftX z = Q.val.x := by
  apply full_capture
  intro s
  suffices e : Pt.act (s : Ω →+* Ω) Q.val = Q.val by
    simpa using congrArg Pt.x e
  refine Prize.detect (r := r) (headway_fixed s) (hp.fixed s) (fun v => ?_) Q
  obtain ⟨x,h⟩ := tag_exists r P k v
  obtain ⟨y,hy,he⟩ := hd x (h.horiz hp) (((strand_rep h).zero_iff (NeZero.ne _)).mp (hz v))
  obtain ⟨U,hU,hx⟩ := h
  refine ⟨U,hU,?_⟩
  have hw : (liftX y/U)^(p.val^k) = 1 := by
    rw [div_pow,← map_pow,he,hx,div_self (pow_ne_zero _ hU.ne)]
  obtain ⟨j,_,hj⟩ := ((primitive_zeta (NeZero.ne _)).map_of_injective
    headway.injective).eq_pow_of_pow_eq_one hw
  rw [← map_pow] at hj
  -- U = liftX y / root
  have hne : liftX y / U ≠ 0 := fun h0 => by
    rw [h0,zero_pow (NeZero.ne _)] at hw
    exact zero_ne_one hw
  let b := zeta (p.val^k) ^ j
  have hdvd : U = liftX y / headway b := by
    rw [eq_div_iff (show headway b ≠ 0 from hj.symm ▸ hne),mul_comm]
    exact (eq_div_iff hU.ne).mp hj
  rw [hdvd,map_div₀,headway_fixed,show (s : Ω →+* Ω) (liftX y) = _ from full_fixed s hy]
