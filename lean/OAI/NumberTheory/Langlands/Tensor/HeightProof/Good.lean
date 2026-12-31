module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Retention
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Balance
public import OAI.NumberTheory.Langlands.Tensor.Modular.Rank

/-! 
# From proxies to cheap joint approximations at boundary

Combine conservation/retention of resource in the two proxy
versions with the soft Boolean expansion of demand from resource.

For each gate contribution, balance it (pay polylog), then
split each scalar into finite and infinite parts. Use the
corresponding proxy for each part. Price guaranteed by retention;
error good at appropriate side (by balance for infinite). Reduce
scalars in this new expression to get polynomial bits.
 -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Modular

/-- Lattice rounding constants. -/
structure Round (K : Type) [Field K] (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  split : ∀ x : K, ∃ y, Denom y 0 ∧ Arch (x-y) R
  reduce : ∀ d : ℝ, 0 ≤ d → ∀ x : K, ∃ y, Bits y (R+d) ∧ Error (x-y) (-d)

theorem exists_round (K : Type) [Field K] [NumberField K] : ∃ R, Round K R := by
  obtain ⟨c,hc,s⟩ := exists_split K
  obtain ⟨r,hr,t⟩ := exists_reduce K
  refine ⟨c+r,by positivity,fun x => ?_,fun d hd x => ?_⟩
  · obtain ⟨y,h,k⟩ := s x
    exact ⟨y,h,k.mono (by linarith)⟩
  · obtain ⟨y,h,k⟩ := t d hd x
    exact ⟨y,h.mono (by linarith),k⟩

variable {X β K : Type} [Finite X] [Nonempty X] [Finite β] [Field K]

/-- Achieve joint approximation: dyadic error, bits, spectral budget. -/
@[expose]
def Good (w : ℝ) (B : Format X β) (t : β → K) (c h : ℝ)
    (b : spectrum X K w → ℝ) : Prop :=
  ∃ u, (∀ i, Error (t i - u i) c) ∧ (∀ i, Bits (u i) h) ∧
    ∀ p : spectrum X K w, p.1.eval B u ≤ b p

variable [NumberField K] {w c h R r e d : ℝ} {b : spectrum X K w → ℝ}
  {B : Format X β} {t t' : β → K}

theorem Good.mono (k : Good w B t c h b) {c' h' b'}
    (hc : c ≤ c') (hh : h ≤ h') (hb : ∀ p, b p ≤ b' p) :
    Good w B t c' h' b' := by
  obtain ⟨u,err,bits,price⟩ := k
  exact ⟨u,fun i => (err i).mono hc,fun i => (bits i).mono hh,
    fun p => (price p).trans (WithBot.coe_le_coe.mpr (hb p))⟩

theorem Good.change (k : Good w B t c h b) (he : ∀ i, Error (t' i - t i) c) :
    Good w B t' (c+1) h b := by
  obtain ⟨u,err,k⟩ := k
  exact ⟨u,fun i => by simpa using (he i).add (err i), k⟩

theorem Good.sum {ι : Type} [Fintype ι] {f : ι → β → K} (hd : 0 ≤ d) (fit : Fits ι d)
    (k : ∀ i, Good w B (f i) c h b) :
    Good w B (∑ i, f i) (d+c) (d+h) (fun p => b p + w*d) := by
  choose u err bits price using k
  have hc := (Finset.card_univ (α := ι)).symm ▸ fits_iff.mp fit
  refine ⟨∑ i, u i,fun x => ?_,fun x => ?_,fun p =>
    eval_spectrum_sum p.2 hd fit (fun i => price i p)⟩
  · rw [Finset.sum_apply,Finset.sum_apply,← Finset.sum_sub_distrib]
    exact Error.sum_const (fun i _ => err i x) hc
  · rw [Finset.sum_apply]
    exact Bits.sum_const (fun i _ => bits i x) hc

theorem Good.add (k : Good w B t c h b) (k' : Good w B t' c h b) :
    Good w B (t+t') (1+c) (1+h) (fun p => b p + w) := by
  let f (i : Bool) := if i then t else t'
  have : ∀ i, Good w B (f i) c h b := by
    rintro (_|_)
    · exact k'
    · exact k
  simpa [f] using Good.sum zero_le_one .bool this

variable {Z α : Type} [Finite Z] [Finite α]
  {S : Stage K} {j : X → Z} {A : Format Z α} {u v : α → K}
  {g : Gates A (B.map j) K}

private theorem reduce (round : Round K R) (hr : 0 ≤ r) (fit : Fits α r)
    (hh : 0 ≤ h) (he : 0 ≤ e) (full : (B.map j).IsFull)
    {s : Side} (P : Proxy S w j s A u v h c b) (hg : g.Bounded 0)
    (x : K) :
    Good w B (x • g.apply v) (-e) (R + 2*(r+h) + e) b := by
  obtain ⟨a,ha,bits⟩ := P.bits
  have hb (i) : Bits (a * g.apply v i) (r+h) := by
    simpa [Gates.apply_smul] using hg.apply_bits fit (t := a • v) bits i
  obtain ⟨y,hy,err⟩ := round.reduce (r+h+e) (by positivity) (x/a)
  refine ⟨(y*a) • g.apply v,fun i => ?_,fun i => ?_,fun p =>
    (eval_smul_le p.2.1 _).trans (P.price p B full g)⟩
  · simp only [Pi.smul_apply,smul_eq_mul]
    have heq : x*g.apply v i - y*a*g.apply v i = (x/a - y) * (a * g.apply v i) := by
      field_simp
    rw [heq]
    exact (err.mul (hb i)).mono (by linarith)
  · rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact (hy.mul (hb i)).mono (by linarith)

variable {l : ℝ} {V : Side → α → K}

private theorem split (round : Round K R) (hr : 0 ≤ r) (fit : Fits α r)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hl : 0 ≤ l) (hc : c ≤ -e - l - R - 1)
    (full : (B.map j).IsFull) (P : ∀ s, Proxy S w j s A u (V s) h c b)
    (hg : g.Bounded 0)
    (bal : ∀ i, Arch (g.apply (u - V .inf) i) (c+l)) (x : K) :
    Good w B (x • g.apply u) (1+(-e+1)) (1+(R + 2*(r+h) + e))
      (fun p => b p + w) := by
  have := round.nonneg
  obtain ⟨y,hy,ha⟩ := round.split x
  rw [show x • g.apply u = y • g.apply u + (x-y) • g.apply u by rw [← add_smul]; simp]
  refine Good.add
    ((reduce round hr fit hh he full (P .fin) hg y).change fun i => ?_)
    ((reduce round hr fit hh he full (P .inf) hg (x-y)).change fun i => ?_)
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,← Pi.sub_apply,← Gates.apply_sub]
    have hd := denom_gate hg (by linarith) (P .fin).cost i
    exact (hy.mul hd).error.mono (by linarith)
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,← Pi.sub_apply,← Gates.apply_sub]
    exact (ha.mul (bal i)).error.mono (by linarith)

/-- Pay for a boundary demand t using two proxies for u.

* `l` output size bits (+ number of embeddings)
* `r` input size bits
* `h` proxy bits
* `c` proxy error cost (negative)
* `e` demand expansion precision
* `d` expansion bits (also covers balancing cost)
-/
theorem pay (round : Round K R) (hr : 0 ≤ r) (fit : Fits α r)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hl : 0 ≤ l) (hc : c ≤ -e - l - R - 1)
    (fl : Fits (β × (K →+* ℂ)) l)
    (hd : 0 ≤ d) (bal : (r+1) ^ Nat.card Z ≤ (2:ℝ)^d)
    (full : (B.map j).IsFull) (P : ∀ s, ∃ v, Proxy S w j s A u v h c b)
    (rank : SoftRank (B.map j) t A u (-e) d) :
    Good w B t (-e+3+2*d) (R + 2*(r+h) + e + 1 + 2*d)
      (fun p => b p + w*(1+2*d)) := by
  have := round.nonneg
  choose W P using P
  obtain ⟨_,⟨ι,_,G,z,fd,hg,rfl⟩,err⟩ := rank
  have term (i) :
      Good w B (z i • (G i).apply u) (d+(1+(-e+1))) (d+(1+(R+2*(r+h)+e)))
        (fun p => b p + w + w*d) := by
    obtain ⟨κ,_,H,y,fd',hH,hb,eq⟩ :=
      balance (hg i).bounded (by linarith) (P .inf).cost hl fl hr fit bal
    rw [eq,Finset.smul_sum]
    refine Good.sum hd fd' (fun a => ?_)
    rw [← mul_smul]
    exact split round hr fit hh he hl hc full P (hH a) (hb a) _
  exact ((Good.sum hd fd term).change (fun i => (err i).mono (by linarith))).mono
    (by linarith) (by linarith) (fun p => le_of_eq (by ring))

end OAI.NumberTheory.Langlands.Tensor.HeightProof
