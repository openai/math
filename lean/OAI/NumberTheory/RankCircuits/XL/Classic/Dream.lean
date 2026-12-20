module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Reverie
public import OAI.NumberTheory.RankCircuits.XL.Classic.Resultant
public import OAI.NumberTheory.RankCircuits.XL.Cross.Fan

/-! From varying-depth signals to modularity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto Cross
open Analytic North

open Quasi Duet

variable {p : Primes} {t : Primes → ℤ_[p]} {A : Atlas}
variable {M B N r d : ℕ} {s : SymH p t}

theorem normalize_coin (y : Divs p) (hr : 0 < r) (hy : p.val^r • y = 0)
    (h : p.val^(r-1) • y ≠ 0) : ∃ a : ℤ_[p], a • y = Divs.coin p r := by
  obtain ⟨b,rfl⟩ := Divs.exists_coins _ _ _ hy
  rw [Divs.coins_eq] at *
  have u : IsUnit (b.val : ℤ_[p]) := by
    rw [padic_isUnit_natCast]
    rintro ⟨n,hn⟩
    apply h
    rw [← mul_smul, hn, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr,
      mul_comm, mul_smul, ← Divs.addOrderOf_coin, addOrderOf_nsmul_eq_zero, smul_zero]
  exact ⟨↑u.unit⁻¹, by rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← mul_smul,
    u.val_inv_mul, one_smul]⟩

theorem Short.smul (hs : Short p M d s) (a : ℤ_[p]) : Short p M d (a • s) :=
  ⟨fun q n => (hs.1 q n).smul a, hs.2.imp (·.smul a) (·.smul a)⟩

theorem readPage (P : Page p t M B N)
    (hs : Short p M d s)
    (he : ∀ q : Primes, B < q.val → A.good q ∧ Sph q s ∧ Hec q s = A.trace q • s)
    (h : P.b 1 s = Divs.coin p r) :
    Nonempty (Probe p (A.cut B) N r (10*d)) := by
  have eq (n : ℕ) : P.b n s = A.cut B n • Divs.coin p r := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [P.zero]
    by_cases hr : Rough B n
    · rw [Atlas.cut, ite_eq_left hr, ← h]
      refine A.hear (fun n => P.b n s) ?_ hn hr
      intro q hq m _ _
      rw [← map_zsmul, ← (he q hq).2.2, P.hecke q hq, Atlas.det, ite_eq_left (he q hq).1]
      simp
    · simp [P.sparse n hr, Atlas.cut, hr]
  choose f dg _ lift using P.approx hs
  refine ⟨⟨(fun x => P.weight x s), ?_, ?_, f, dg, (fun u hu x => lift _ x rfl u hu)⟩⟩
  · intro n
    rw [← P.expand s (fun q hq => (he q hq).2.1), Double, eq]
    split <;> simp
  · intro x hx
    push Not at hx
    rw [P.vanish x hx, LinearMap.zero_apply]

theorem reverie [Lantern] [Criterion] [Fan] : Reverie := by
  constructor
  intro A p t hp hs ht
  obtain ⟨D,M,K,C,hM,sig⟩ := hs
  obtain ⟨K',hK⟩ := large_iff.mp
    (A.often.and (ht.and ((large_not_dvd hM).and (large_val K))))
  let B := max p.val K'
  have ge : p.val ≤ B := le_max_left ..
  have gt : K' ≤ B := le_max_right ..
  obtain ⟨N,hN,F⟩ := Fan.detect hp M ge
  refine A.probed (B := B) (C := 10*C) p (by omega)
    (fun q hq => (hK q (gt.trans_lt hq)).1) (Nat.pos_of_ne_zero hN) ?_
  intro r hr
  obtain ⟨s,short,kill,ne,eig⟩ := sig r hr
  obtain ⟨P,hP⟩ := F D _ ne
  rw [map_nsmul] at hP
  obtain ⟨a,h⟩ := normalize_coin _ hr
    (by rw [← map_nsmul, kill, map_zero]) hP
  rw [mul_assoc]
  refine readPage P (short.smul a) ?_ (by rwa [map_smul])
  intro q hq
  obtain ⟨g,e,u,v⟩ := hK q (gt.trans_lt hq)
  refine ⟨g, ?_, ?_⟩
  · have l := (short.smul a).1 q (fun he => (ge.trans_lt hq).ne (congrArg Subtype.val he.symm))
    rwa [Level.full_of_not_dvd u] at l
  · rw [Hec_smul, eig q v, e, Int.cast_smul_eq_zsmul, smul_comm]

end OAI.NumberTheory.RankCircuits.XL.Classic
