/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Sector
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth Square

set_option synthInstance.maxSize 4096


variable {G g : Scale}

section
variable {I : Obj} [Testable I] [HFinite I] [Nonempty I] {v : G.R} {p q : I → G.R}

theorem exists_high (hp : Legal p) : ∃ i, ravg p ≤ p i := by
  obtain ⟨i,h⟩ := hp.exists_max
  exact ⟨i,(ravg_mono hp (by legal) h).trans_eq (ravg_const _)⟩

theorem exists_low (hp : Legal p) : ∃ i, p i ≤ ravg p := by
  obtain ⟨i,h⟩ := hp.exists_min
  exact ⟨i,(ravg_const _).symm.trans_le (ravg_mono (by legal) hp h)⟩

theorem mean_close {y : G.R} (hp : Legal p) (h : ∀ i, p i =ₐ[v] y) : ravg p =ₐ[v] y := by
  obtain ⟨i,a⟩ := exists_high hp
  obtain ⟨j,b⟩ := exists_low hp
  trop [h i,h j]

theorem means_close (hp : Legal p) (hq : Legal q) (h : ∀ i, p i =ₐ[v] q i) :
    ravg p =ₐ[v] ravg q := by
  have r := mean_close (p:=fun i => p i - q i) (y:=0) (v:=v) (by legal) (fun i => by trop [h i])
  rw [ravg_sub hp hq] at r
  trop

end


variable {n : ℕˢ}

@[internal] private def turn (i : HFin n) : HFin n := ★(finRotate _ i)

private theorem turn_val (i : HFin n) :
    ((hval (turn i):ℝˢ) = 0 ∧ (hval i:ℝˢ)+1 = n) ∨
      (hval (turn i):ℝˢ) = (hval i:ℝˢ)+1 := by
  standardize
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i = Fin.last n
    · left; simp [h]
    · right; exact_mod_cast coe_finRotate_of_ne_last h

variable [Nonempty (HFin n)]

private theorem merry [Testable (HFin n)] {A B : HFin n → G.R} (a : Legal A) (b : Legal B) {x v : G.R}
    (h : ∀ i, A (turn i) - A i =ₐ[v] B i - x) :
    x =ₐ[v] ravg B := by
  have bij : Function.Bijective (turn (n:=n)) := by
    unfold Function.Bijective Function.Injective Function.Surjective
    standardize; exact (finRotate _).bijective
  have e := means_close (p:=fun i => A (turn i) - A i) (q:=fun i => B i - x)
    (by legal) (by legal) h
  rw [ravg_sub (by legal) a,ravg_sub b (by legal),ravg_reindex turn (by legal) bij a,
    ravg_const (I:=HFin n) x] at e
  trop


variable {s : Slot}

/-- Additive density on the subbands. -/
def Pools (g : Scale) (s : Slot) (f : Slot → G.R) :=
  ∀ {a l r : Slot} {c}, a.Halves c l r → a ≤ s → a.t = s.t →
  a.Good g → l.Good g → r.Good g →
    G.res a.mu * f a =ₐ[G.res g.v] G.res l.mu * f l + G.res r.mu * f r

omit [Nonempty (HFin n)] in
private theorem wind {f : Slot → G.R}
    (hn : g.Mod n) (hg : g ≤ G) (hs : s.Good g) (p : Pools g s f)
    (i : HFin n) :
    let k := (hval i:ℝˢ)
    G.res (k+1) * f (s.spool n (k+1)) =ₐ[G.res g.v]
      G.res k * f (s.spool n k) + f (s.sector i) := by
  intro k
  have v : 0 ≤ k ∧ k+1 ≤ n := Slot.val_bounds i
  obtain h | h : k = 0 ∨ 1 ≤ k := by
    unfold k; standardize; exact_mod_cast (Nat.eq_zero_or_pos i.val)
  · rw [h,zero_add,s.spool_start i h,Scale.res_zero,Scale.res_one]; trop

  have b : k ≤ n := by trop
  have a : 1 ≤ k+1 := by trop
  have m := p (s.spool_halves i h) (s.spool_le a v.2) (s.spool_t _)
    (s.spool_good hs hn a v.2) (s.spool_good hs hn h b) (s.sector_good hs hn i)
  have M : G.Mod (s.mu/n) := by trop
  rw [s.spool_mu a v.2,s.spool_mu h b,s.sector_mu,
    Scale.res_mul M (by trop),Scale.res_mul M (by trop),
    mul_assoc,mul_assoc,← mul_add] at m
  have big : 1 ≼ₐ[G.res g.v] G.res (s.mu/n) := by rtrop
  have cancel (x y t : G.R) (ht : 1 ≼ₐ[G.res g.v] t) (e : t*x =ₐ[G.res g.v] t*y) :
      x =ₐ[G.res g.v] y := by
    unfold AlmostEq at *
    rw [← mul_sub] at e
    trop only [e,ht]
  exact cancel _ _ _ big m

theorem Pools.mean [Testable (HFin n)] {f : Slot → G.R} (p : Pools g s f)
    (hn : g.Mod n) (hg : g ≤ G) (hs : s.Good g) (hf : Legal f) :
    f s =ₐ[G.res g.v] ravg (fun i : HFin n => f (s.sector i)) := by
  let S (k : ℝˢ) := G.res k * (f (s.spool n k) - f s)
  have h (i : HFin n) : G.Mod (hval i) := by trop [Slot.val_bounds i]
  have legalS : Legal (fun i : HFin n => S (hval i)) := by
    have hv := Scale.legal_res_of_mod (by legal) h
    unfold S
    let V (i : HFin n) := G.res (hval i)
    have hV : Legal V := hv
    change Legal (fun i : HFin n => V i * _)
    legal
  apply merry legalS (by legal)
  intro i
  have w := wind hn hg hs p i
  have c : S (hval (turn i)) = S ((hval i:ℝˢ)+1) := by
    rcases turn_val i with ⟨a,b⟩|a
    · rw [a,b]
      simp [S,s.spool_full (show 1 ≤ (n:ℝˢ) by trop [Slot.val_bounds i])]
    · rw [a]

  rw [c]
  unfold S
  dsimp only at w
  rw [Scale.res_add (h i) (by trop),Scale.res_one] at w ⊢
  unfold AlmostEq at w ⊢
  convert w using 1
  ring
