module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Grid
public import OAI.NumberTheory.RankCircuits.XL.Iw.Sail

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology
open Iw Module

variable (p : Primes) (H : Type) [AddCommGroup H]
  [Module ℤ_[p] H] [DistribMulAction GA H] [SMulCommClass GA ℤ_[p] H]
  (Q : Finset Primes)

def roll : GA →* End ℤ_[p] H :=
  DistribMulAction.toModuleEnd ℤ_[p] H

def reel : Kq p →* End ℤ_[p] H := (roll p H).comp (hereK p)

def facet (q : Q) : End ℤ_[p] H := roll p H (jewel q)

abbrev spins := gust (reel p H) (facet p H Q)

variable {H}

lemma roll_smul (g : GA) (x : H) : roll p H g x = g • x := rfl
lemma reel_smul (k : Kq p) (x : H) : reel p H k x = hereK p k • x := rfl
lemma facet_smul (q : Q) (x : H) : facet p H Q q x = jewel q • x := rfl

lemma spins_inl (i : Fin 3) (x : H) :
    spins p H Q (.inl i) x = hereK p (gen p i) • x - x := rfl

lemma spins_inr (q : Q) (x : H) :
    spins p H Q (.inr q) x = jewel q • x - x := rfl

lemma ball_iff (n) (x : H) : FixedBall (reel p H) n x ↔ Stable p (ball p n) x := Iff.rfl

variable {p Q}

lemma reel_spin [AdSmooth H] (ct : ∀ x : H, Centered x)
    (tor : ∀ x : H, ∃ n : ℕ, p.val ^ n • x = 0) :
    Spin (reel p H) where
  torsion := tor
  smooth x := by
    obtain ⟨n,-,hx⟩ := some_ball p x 0
    exact ⟨n,hx⟩
  center u x := (ct x).stable_center p _ (GL2.scalar_mem_center u)

lemma commute_hereK_ne {q r : Primes} (ne : q ≠ r) (g : Kq q) (k : Kq r) :
    Commute (hereK q g) (hereK r k) :=
  commute_hereG_ne ne (kin _ _) (kin _ _)

lemma commute_jewel (q r : Primes) : Commute (jewel q) (jewel r) := by
  rcases eq_or_ne q r with rfl | ne
  · exact Commute.refl _
  exact commute_hereK_ne ne _ _

lemma reel_diamonds (hp : p ∉ Q) : Diamonds (reel p H) (facet p H Q) where
  pair _ _ := (commute_jewel _ _).map (roll p H)
  wheel i _ := (commute_hereK_ne (q := i) (r := p) (fun e => hp (e ▸ i.property)) _ _).map (roll p H)

/-- Commutation with the gust if one commutes with p- and Q-actions. -/
lemma commute_spins {T : End ℤ_[p] H}
    (h : ∀ q, q = p ∨ q ∈ Q → ∀ k, Commute T (roll p H (hereK q k))) (i) :
    Commute T (spins p H Q i) :=
  commute_gust (W := reel p H) (J := facet p H Q)
    (h p (.inl rfl)) (fun q => h _ (.inr q.2) _) i

lemma cool_relation {q : Primes} (qp : q ≠ p) (nq : q ∉ Q)
    {d : ℕ} {x y : H} (hx : Cool (spins p H Q) d x)
    (R : H → H → Prop) (r : R x y) (rz : ∀ z, R 0 z → z = 0)
    (rp : ∀ {x y}, R x y → R (p.val • x) (p.val • y))
    (rd : ∀ {x y}, R x y → ∀ l ≠ q, ∀ k,
      R (hereK l k • x - x) (hereK l k • y - y)) :
    Cool (spins p H Q) d y := by
  refine hx.transfer R r (rz _) rp ?_
  intro a b v i
  right
  refine ⟨i, ?_⟩
  cases i with
  | inl j => exact rd v p qp.symm _
  | inr l => exact rd v l (fun e => nq (e ▸ l.2)) _

lemma cool_shift {q : Primes} (qp : q ≠ p) (nq : q ∉ Q)
    {d : ℕ} {x : H} (hx : Cool (spins p H Q) d x) (g : Gq q) :
    Cool (spins p H Q) d (hereG q g • x) := by
  rw [← roll_smul p]
  refine hx.map (commute_spins fun l hl k => ?_)
  have ne : q ≠ l := by rintro rfl; exact hl.elim qp nq
  exact (commute_hereG_ne ne g (kin l k)).map (roll p H)

lemma map_reel {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y]
    [DistribMulAction GA Y] [SMulCommClass GA ℤ_[p] Y]
    (f : H →+ Y) (hf : ∀ (g : GA) x, f (g • x) = g • f x)
    {d : ℕ} {x : H} (hx : Cool (kPieces (reel p H)) d x) :
    Cool (kPieces (reel p Y)) d (f x) := by
  refine hx.transfer (fun x y => f x = y) rfl ?_ ?_ ?_
  · rintro _ rfl; exact map_zero _
  · rintro _ _ rfl; exact map_nsmul ..
  rintro x _ rfl i
  refine .inr ⟨i, ?_⟩
  change f (hereK p _ • x - x) = hereK p _ • f x - f x
  rw [map_sub, hf]

variable (p Q)

lemma roll_stones (n) (s : Stones p n Q) (l) :
    roll p H (ig (stones s l)) = jprod (facet p H Q) l (fun i => s i) := by
  simp [stones, jprod, map_list_prod, facet, jewel, Function.comp_def]

lemma reel_norm (n) (x : H) :
    orderedNorm (reel p H) (facet p H Q) (p.val ^ n) (row Q) x =
      ∑ e : Slots p n Q, ig (grid e) • x := by
  rw [orderedNorm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [grid, ← roll_smul p, map_mul, ig_single, map_mul, roll_stones]
  rfl

variable {p Q}

lemma GridOK.sail {n} (ok : GridOK p n Q) (ct : ∀ x : H, Centered x)
    (L : Level) (M : Submodule ℤ_[p] H)
    (mh : ∀ x ∈ M, Fixed (blank p (dress Q (p.val ^ n) L)) x)
    (lift : ∀ x ∈ M, Fixed (hiGrid p Q L) x → p.val • x = 0 →
      ∃ v ∈ M, Fixed (loGrid p n Q L) v ∧ p.val ^ (n+1) • v = 0 ∧
        p.val ^ n • (∑ e : Slots p n Q, ig (grid e) • v) = x) :
    Sail (reel p H) (facet p H Q) n M := by
  intro x mx k a j
  have hi : Fixed (hiGrid p Q L) x := by
    refine (fixed_plug (ct _)).mpr ⟨?_,a⟩
    rw [rim, ← dress_blank ok.np]
    exact undress (L := blank p L) ok.ord ok.dv (by rw [dress_blank ok.np]; exact mh x mx)
      (fun q hq => j ⟨q,hq⟩)
  obtain ⟨v, mv, lo, kv, e⟩ := lift x mx hi k
  obtain ⟨lv,bv⟩ := (fixed_plug (ct _)).mp lo
  rw [← dress_blank ok.np] at lv
  refine ⟨v,mv,kv,bv, fun i => ?_, row Q, row_nodup _, row_cover _, by rw [reel_norm, e]⟩
  rw [facet, ← map_pow]
  exact dressed_pow lv i.2 (ok.dv _ i.2)
