module
public import OAI.NumberTheory.RankCircuits.Crystal.Drizzle
public import OAI.NumberTheory.RankCircuits.Harp.Distance
public import OAI.NumberTheory.RankCircuits.Harp.Octave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Port
open NSA

open Growth ScaleSeq Square Igneous Harp

variable {E : EC.Env} {p : HPrime}

variable {q r t : ℝˢ}

/-- Dense neck region; the q's are neck widths. -/
@[trop_unfold] def Neck (E : EC.Env) (q : ℝˢ) :=
  0 < q ∧ q * master E ≼ₐ[S] 1 ∧ 1 ≼ₐ[S] q * master E

lemma neck_rate (E a) (h : |t| ≤ clockCap) {s} (b : Stencil.Sized s) :
    Neck E (Stencil.rate s E a t) := by trop [clock_bound h]

lemma Neck.fine (h : Neck E q) : Fine E gS q := by trop
lemma Neck.cost (h : Neck E q) : (master E)⁻¹ ^ 2 ≤ q := by trop

/-- Magnitude stretch. -/
@[trop_unfold] def Hub (x : ℝˢ) := 0 < x ∧ x ≼ₐ[S] 1 ∧ 1 ≼ₐ[S] x

lemma Neck.div (h : Neck E q) (b : Hub r) : Neck E (q / r^2) := by trop

/-- First and second ore squared magnitudes. -/
@[trop_unfold] def Wind (r t : ℝˢ) (a b : ℕˢ) :=
  (a : ℝˢ) / r^2 =ₐ[gS.v] 1 ∧ (b : ℝˢ) / t^2 ≺ₐ[gS.v] 1

variable {a b : ℕˢ}

lemma Wind.brims (w : Wind r t a b) (hr : Hub r) (ht : Hub t) :
    a ≤ brim ∧ b ≤ brim := by trop

private lemma cutoff (E : EC.Env) {x : ℝˢ} (h : gS.Tiny x) :
    ∃ n, (octave E n : ℝˢ) ≼ₐ[S] 1 ∧ 1 ≺ₐ[gS.v] (octave E n : ℝˢ) ∧
      gS.Tiny (x * (octave E n : ℝˢ)^2) := by
  let y := (hsqrt (hsqrt (max (|x|) S⁻¹)))⁻¹
  have lo : 1 ≤ y := by unfold y; trop
  have p : 1 < primeBase E := by trop
  obtain ⟨n,l,u⟩ : ∃ n : ℕˢ, primeBase E ^ n ≤ y ∧ y < primeBase E ^ n * primeBase E := by
    standardize with lo p
    obtain ⟨n,l,u⟩ := exists_nat_pow_near lo p
    exact ⟨n,l,by rwa [← pow_succ]⟩
  rw [← octave_cast] at l u
  refine ⟨n,?_⟩
  trop +zetaDelta

private lemma split_octave {x : ℝˢ} (h : gS.Tiny x) (neck : Neck E q)
    (i : ℕˢ) (rate : octaveRate E q i ≤ 1) :
    ∃ l k : ℕˢ, l*k = octave E i * octave E i ∧
      gS.Tiny ((l:ℝˢ)^2*q) ∧ gS.Tiny ((k:ℝˢ)^2*q*x) ∧ ((k:ℝˢ)^2*q) ≼ₐ[S] 1 := by
  by_cases hq : gS.Tiny (octaveRate E q i)
  · exact ⟨_,_,rfl,by trop⟩
  obtain ⟨n,m,b,s⟩ := cutoff E h
  have ni : n ≤ i := by
    have e : primeBase E ^ n ≤ primeBase E ^ i := by
      rw [← octave_cast,← octave_cast]; trop
    have p : 1 < primeBase E := by trop
    standardize with p e
    exact (pow_le_pow_iff_right₀ p).mp e
  have e : octave E (i-n) * octave E n = octave E i := by
    standardize with ni; rw [← pow_add,Nat.sub_add_cancel ni]
  refine ⟨_,octave E n * octave E i, (mul_assoc ..).symm.trans (congrArg (· * _) e), ?_⟩
  push_cast
  have : (octave E (i-n):ℝˢ) * octave E n = octave E i := by exact_mod_cast e
  trop

def slopeEdge (l c a : ℕˢ) := ((l : ℝˢ)^2 + (c : ℝˢ)^2)*2*a + allowance

private lemma edge_bound (neck : Neck E q) {l c : ℕˢ}
    (lq : (l : ℝˢ)^2*q ≼ₐ[S] 1) (rate : q*(c : ℝˢ)^2 ≤ 1) (ha : a ≤ brim) :
    (l : ℝˢ)^2 ≤ roof E ∧ 0 ≤ slopeEdge l c a ∧ slopeEdge l c a ≤ roof E := by
  unfold slopeEdge
  trop

private lemma edge_major (neck : Neck E q) {l c : ℕˢ} (hr : Hub r)
    (al : (a : ℝˢ) / r^2 =ₐ[gS.v] 1)
    (lq : gS.Tiny ((l : ℝˢ)^2*q)) (rate : q*(c : ℝˢ)^2 ≤ 1) :
    slopeEdge l c a * (q / r^2) =ₐ[gS.v] 2*(q*(c : ℝˢ)^2) := by
  unfold slopeEdge
  xtrop +cash

private lemma edge_minor (neck : Neck E q) {k c : ℕˢ} (ht : Hub t)
    (be : gS.Tiny ((b : ℝˢ) / t^2))
    (kq : gS.Tiny ((k : ℝˢ)^2*q*((b:ℝˢ)/t^2))) (rate : q*(c : ℝˢ)^2 ≤ 1) :
    gS.Tiny (slopeEdge k c b * (q / t^2)) := by
  unfold slopeEdge
  trop

open Deck

/-- Uniform tariff quote given the wind condition on two magnitudes.
The charge ratio `f` multiplies the first source axis' toot. -/
def PriceQuote (q r t : ℝˢ) (g : GridM E ⟶ᵢ (field E).K) (j : ℕˢ) (f : ℝˢ) :=
  ∀ a b, Wind r t a b → ∃ d e,
    0 ≤ d ∧ d ≤ roof E ∧ 0 ≤ e ∧ e ≤ roof E ∧
    d * (q / r^2) =ₐ[gS.v] f ∧ gS.Tiny (e * (q / t^2)) ∧
    ∀ i : Iris E, i.p.num ≤ brim → ∀ α β w, bulk α = a → bulk β = b →
      Crafted i j d e (opack fun xy => g (plaid i α β w xy))

variable (neck : Neck E q) (hr : Hub r) (ht : Hub t)
include neck hr ht

lemma quote_tilt {j : ℕˢ} (hj : j ≤ brim) :
    PriceQuote q r t (dew E ^ j) j 0 := by
  intro a b w
  obtain ⟨ha,hb⟩ := w.brims hr ht
  have h : 0 ≤ allowance ∧ allowance ≤ roof E := by trop
  refine ⟨_,_,h.1,h.2,h.1,h.2,by trop,by trop,?_⟩
  rintro i pq α β z rfl rfl
  simp_rw [row_pow]
  exact tilt i α β z pq ha hb hj

lemma quote_probe {h : ℕˢ} (rate : octaveRate E q h ≤ 1) (s) :
    PriceQuote q r t (opack fun x => pickRead (basicPick E s) (octave E h • x))
      0 (2*octaveRate E q h) := by
  intro a b w
  obtain ⟨l,k,bal,lq,kq,bk⟩ := split_octave w.2 neck h rate
  obtain ⟨ha,hb⟩ := w.brims hr ht
  obtain ⟨rl,nd,rd⟩ := edge_bound neck (l:=l) (by trop only [lq]) rate ha
  obtain ⟨rk,ne,re⟩ := edge_bound neck bk rate hb
  refine ⟨_,_,nd,rd,ne,re, edge_major neck hr w.1 lq rate, edge_minor neck ht w.2 kq rate,?_⟩
  rintro i pq α β z rfl rfl
  have aux (x : GridM E) :
      (opack fun x : GridM E => pickRead (basicPick E s) (octave E h • x)) x =
      pickRead (basicPick E s) (octave E h • x) := by standardize; rfl
  simp_rw [aux]
  exact probe i α β z pq ha hb s bal rl rk (by trop only [neck,rate]) le_rfl le_rfl

end OAI.NumberTheory.RankCircuits.Crystal.Port
