module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMap
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Filter GLq
open Nat (Primes)

/-- Restrict an idèle character to a local character. -/
def Ifd.localChar (χ : SmChar Ifd) (q : Primes) : X q :=
  SmChar.pull (Ifd.single q) (R.continuous_single _ _) χ

lemma Ifd.localChar_apply (χ : SmChar Ifd) (q : Primes) (x) :
    Ifd.localChar χ q x = χ (Ifd.single q x) := rfl

class Packets : Prop where
  -- Irreducibility and local factors.
  gl_ai {m : ℕ} (f : NF m) : f.gl.IsAI
  hasFactor {m : ℕ} (f : NF m) (q : Primes) :
    f.gl.HasFactor (GLAd.single q) (f.loc q)
  generic {m : ℕ} (f : NF m) (q : Primes) : Generic (f.loc q)
  kOne_iff {m : ℕ} (f : NF m) (q : Primes) (a : ℕ) :
    (f.loc q).Fixed (K1 q a) ≠ ⊥ ↔ f.level.factorization q ≤ a
  good_iff {m : ℕ} (f : NF m) (q : Primes) :
    f.Good q ↔ (f.loc q).Fixed (K q) ≠ ⊥
  T_loc {m : ℕ} (f : NF m) {q : Primes} {v} (hv : v ∈ (f.loc q).Fixed (K q)) :
    T (f.loc q) v = f.T q • v
  S_loc {m : ℕ} (f : NF m) {q : Primes} (hg : f.Good q) (v) :
    S (f.loc q) v = f.S q • v
  T_gl {m : ℕ} (f : NF m) {q : Primes} {v}
      (hv : v ∈ (f.gl.pull (GLAd.single q)).Fixed (K q)) :
    T (f.gl.pull (GLAd.single q)) v = f.T q • v
  S_gl {m : ℕ} (f : NF m) {q : Primes} (hg : f.Good q) (v) :
    S (f.gl.pull (GLAd.single q)) v = f.S q • v
  good_of_gl {m : ℕ} (f : NF m) {q : Primes}
      (h : (f.gl.pull (GLAd.single q)).Fixed (K q) ≠ ⊥) :
    f.Good q
  satake {m : ℕ} (f : NF m) {q : Primes} (hg : f.Good q) {α β} (hp : HasParam (f.loc q) α β) :
    f.T q = Satake α β ∧ f.S q = centVal α β

  -- Also for positive Tate twists.
  entry_gl_ai (e : Entry) : e.gl.IsAI
  entry_hasFactor (e : Entry) (q : Primes) :
    e.gl.HasFactor (GLAd.single q) (e.loc q)
  entry_generic (e : Entry) (q : Primes) : Generic (e.loc q)
  entry_kOne_iff (e : Entry) (q : Primes) (a : ℕ) :
    (e.loc q).Fixed (K1 q a) ≠ ⊥ ↔ e.f.level.factorization q ≤ a
  entry_good_iff (e : Entry) (q : Primes) :
    e.Good q ↔ (e.loc q).Fixed (K q) ≠ ⊥
  entry_T_loc (e : Entry) {q : Primes} {v} (hv : v ∈ (e.loc q).Fixed (K q)) :
    T (e.loc q) v = e.T q • v
  entry_S_loc (e : Entry) {q : Primes} (hg : e.Good q) (v) :
    S (e.loc q) v = e.S q • v
  entry_T_gl (e : Entry) {q : Primes} {v}
      (hv : v ∈ (e.gl.pull (GLAd.single q)).Fixed (K q)) :
    T (e.gl.pull (GLAd.single q)) v = e.T q • v
  entry_S_gl (e : Entry) {q : Primes} (hg : e.Good q) (v) :
    S (e.gl.pull (GLAd.single q)) v = e.S q • v
  entry_good_of_gl (e : Entry) {q : Primes}
      (h : (e.gl.pull (GLAd.single q)).Fixed (K q) ≠ ⊥) :
    e.Good q
  entry_satake (e : Entry) {q : Primes} (hg : e.Good q) {α β} (hp : HasParam (e.loc q) α β) :
    e.T q = Satake α β ∧ e.S q = centVal α β

  -- Spectrum.
  decomp (m : ℕ) [DecidableEq (NF m)] :
    Function.Bijective (Rep.dsumLift (fun f : NF m => f.gl) (fun f => f.incl))
  gl_inj {m : ℕ} (f g : NF m) : f.gl.IsEquiv g.gl → f = g
  twisted_decomp (m i : ℕ) [DecidableEq (NF m)] :
    Function.Bijective
      (Rep.dsumLift (π := A.twisted (m+2) i) (fun f : NF m => (Entry.mk m i f).gl)
        (fun f => (Entry.mk m i f).incl))
  twisted_adm (k i : ℕ) : (A.twisted k i).IsAdm
  weightTwo_aux (q : Primes) {v : A.rep 2}
      (hv : v ∈ ((A.rep 2).pull (GLAd.single q)).Fixed (K q))
      (he : T ((A.rep 2).pull (GLAd.single q)) v = ((q : ℂ) + 1) • v) :
    v = 0

  -- Uniform level bound.
  bound (S : Finset Primes) (b : Primes → ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ e : Entry,
      (∀ q ∈ S, (e.loc q).Fixed (Kp q (b q)) ≠ ⊥) →
      (∀ q ∉ S, e.Good q) →
      e.f.level ∣ N

  -- Central character and Euler.
  central_gl {m : ℕ} (f : NF m) (x) (v) :
    f.gl.ρ (GLAd.z x) v = f.central x • v
  central_rat {m : ℕ} (f : NF m) (x : ℚˣ) :
    f.central (Ifd.rat x) = (x.val : ℂ) ^ m
  central_loc {m : ℕ} (f : NF m) (q : Primes) :
    IsCentral (f.loc q) (Ifd.localChar f.central q)
  central_triv (f : NF 0) (ht : f.eps = 1) :
    f.central = 1
  central_triv_loc (f : NF 0) (ht : f.eps = 1) (q : Primes) :
    IsCentral (f.loc q) 1
  euler_bad (f : NF 0) (ht : f.eps = 1) (q : Primes) (hb : ¬ f.Good q) :
    (∀ χ, IsSt (f.loc q) χ → iner q χ = 1 → f.a q = χ (πq q)) ∧
      ((¬ ∃ χ, IsSt (f.loc q) χ ∧ iner q χ = 1) → f.a q = 0)

  -- Twisting.
  exists_twist {m : ℕ} (f : NF m) (χ : Ifd →* ℂ) (hc : IsLocallyConstant χ)
      (hr : ∀ x : ℚˣ, 0 < x.val → χ (Ifd.rat x) = 1) :
    ∃ g : NF m, g.gl.IsEquiv (f.gl.twist (χ.comp GLAd.det)) ∧
      (∀ q, (g.loc q).IsEquiv (twist (f.loc q) (Ifd.localChar ⟨χ,hc⟩ q))) ∧
      ∀ᶠ q in cofinite,
        g.T q = χ (Ifd.single q (πq q)) * f.T q ∧
        g.S q = χ (Ifd.single q (πq q)) ^ 2 * f.S q

  -- Away variants.
  away_ai {m : ℕ} (f : NF m) (S : Finset Primes) : (f.away S).IsAI
  away_factor {m : ℕ} (f : NF m) (S : Finset Primes) :
    f.gl.HasFactor (R.away K S).subtype (f.away S)
  away_loc {m : ℕ} (f : NF m) (S : Finset Primes) (q : Primes) (hq : q ∉ S) :
    (f.away S).HasFactor ((R.prAway K S).comp (GLAd.single q)) (f.loc q)
  away_inj {m : ℕ} (f g : NF m) (S : Finset Primes) :
    (f.away S).IsEquiv (g.away S) → f = g
  away_noncommute {m : ℕ} (f : NF m) (S : Finset Primes) :
    ∃ x y, ¬Commute ((f.away S).ρ x) ((f.away S).ρ y)

end OAI.NumberTheory.Transcendence.Modularity

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform

open Modularity

alias gl_ai := Packets.gl_ai
alias hasFactor := Packets.hasFactor
alias generic := Packets.generic
alias kOne_iff := Packets.kOne_iff
alias good_iff := Packets.good_iff
alias T_loc := Packets.T_loc
alias S_loc := Packets.S_loc
alias T_gl := Packets.T_gl
alias S_gl := Packets.S_gl
alias good_of_gl := Packets.good_of_gl
alias satake := Packets.satake
alias gl_inj := Packets.gl_inj
alias central_gl := Packets.central_gl
alias central_rat := Packets.central_rat
alias central_loc := Packets.central_loc
alias central_triv := Packets.central_triv
alias central_triv_loc := Packets.central_triv_loc
alias euler_bad := Packets.euler_bad
alias exists_twist := Packets.exists_twist
alias away_ai := Packets.away_ai
alias away_factor := Packets.away_factor
alias away_loc := Packets.away_loc
alias away_inj := Packets.away_inj
alias away_noncommute := Packets.away_noncommute

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform

namespace OAI.NumberTheory.Transcendence.Modularity

namespace Entry

alias gl_ai := Packets.entry_gl_ai
alias hasFactor := Packets.entry_hasFactor
alias generic := Packets.entry_generic
alias kOne_iff := Packets.entry_kOne_iff
alias good_iff := Packets.entry_good_iff
alias T_loc := Packets.entry_T_loc
alias S_loc := Packets.entry_S_loc
alias T_gl := Packets.entry_T_gl
alias S_gl := Packets.entry_S_gl
alias good_of_gl := Packets.entry_good_of_gl
alias satake := Packets.entry_satake

end Entry

namespace A

variable [Packets]

abbrev parts (m : ℕ) (f : NF m) := f.gl
abbrev twistedParts (m i : ℕ) (f : NF m) := (Entry.mk m i f).gl

def decomp (m : ℕ) [DecidableEq (NF m)] :
    (Rep.dsum (parts m)).Equiv' (rep (m+2)) :=
  Representation.IntertwiningMap.ofBijective _ (Packets.decomp m)

lemma decomp_In {m : ℕ} [DecidableEq (NF m)] (f) (x) :
    decomp m (Rep.dsumIn (parts m) f x) = f.incl x :=
  Rep.dsumLift_In (parts m) (fun f => f.incl) f x

lemma decomp_exists (m : ℕ) : (Rep.dsum (parts m)).IsEquiv (rep (m+2)) := by
  classical exact ⟨decomp m⟩

def twistedDecomp (m i : ℕ) [DecidableEq (NF m)] :
    (Rep.dsum (twistedParts m i)).Equiv' (twisted (m+2) i) :=
  Representation.IntertwiningMap.ofBijective _ (Packets.twisted_decomp m i)

lemma twistedDecomp_In {m : ℕ} [DecidableEq (NF m)] (i) (f) (x) :
    twistedDecomp m i (Rep.dsumIn (twistedParts m i) f x) =
      (Entry.mk m i f).incl x :=
  Rep.dsumLift_In (π := twisted (m+2) i)
    (twistedParts m i) (fun f => (Entry.mk m i f).incl) f x

lemma twistedDecomp_exists (m i : ℕ) :
    (Rep.dsum (twistedParts m i)).IsEquiv (twisted (m+2) i) := by
  classical exact ⟨twistedDecomp m i⟩

theorem span_induction {m : ℕ} {P : rep (m+2) → Prop}
    (x : rep (m+2)) (zero : P 0)
    (single : ∀ (f : NF m) (v), P (f.incl v))
    (add : ∀ x y, P x → P y → P (x+y)) :
    P x := by
  classical
  obtain ⟨y,rfl⟩ := (decomp m).surjective x
  induction y using Rep.dsum_induction with
  | zero => rw [map_zero]; exact zero
  | single f v => rw [decomp_In]; exact single ..
  | add _ _ h h' => rw [map_add]; exact add _ _ h h'

theorem span_top (m : ℕ) :
    (⨆ f : NF m, LinearMap.range f.incl.toLinearMap) = ⊤ := by
  apply top_unique
  intro x _
  refine span_induction x (Submodule.zero_mem _) ?_ (fun _ _ => Submodule.add_mem _)
  intro f v
  exact Submodule.mem_iSup_of_mem f ⟨v,rfl⟩

end A
end OAI.NumberTheory.Transcendence.Modularity
