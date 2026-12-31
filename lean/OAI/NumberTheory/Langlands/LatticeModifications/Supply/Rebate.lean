module

import OAI.NumberTheory.Langlands.MeterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter

/-!
# Insertion estimates also controlling codimension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open scoped Ac
open Filter

section

variable {N : Ac.{0}} [Tensor N]

def Cost.error (c : Cost N) {X Y : N} (f : Mor X Y) : ℝ :=
  c.loss f + c.deficit f

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

/-- Pointwise rebates. Insertion of an unrestricted near-vacuum increment,
or averaging a trim on a small fee, yields not only the kernel loss bound
but small deficit as well. Uniform on words. -/
structure Rebate (K : Kit) (F : Face) (s : Scale)
    (b : Book N Token) (c : Cost N)
    (R ε d δ η : ℝ) (r : ℕ) : Prop where
  single {A B m} :
    TestWord F K R A m → Box F K R B → (∀ j, B.widthR j ≤ d) →
    Disjoint A B → K.Before B m.word →
    ∀ {E P} (p : Mor P (b.v B ⊗ₒ E)), c.rank E = 1 → OK c none p →
      ∀ v : Spigot P, v.Rotor c.rank →
        c.error (one (b.mul A B (A ∪ B)) (through p v.val)) ≤ ε * s.unit m
  trim {A B m m'} :
    TestWord F K R A m → TestWord F K R B m' → (∀ j, B.widthR j ≤ d) →
    Disjoint A B → K.Before B m.word → Margin F δ B →
    ∀ {E P} (p : Mor P (b.v B ⊗ₒ E)), c.rank E = 1 → OK c (some (η * s.unit m')) p →
      ∀ v : Spigot P, v.Rotor c.rank →
        c.error (one (b.mul A B (A ∪ B)) (through p v.val)) ≤ ε * s.unit m
  bank {A C m} :
    Box F K R A → TestWord F K R C m → (∀ j, C.widthR j ≤ d) →
    C.Plain → Disjoint A C → F.Nonempty →
    ∀ j : Bank, j.Fits K C m → K.Before A j.union → r ≤ j.n →
      ∀ tol, (tol = none ∨ (tol = some (η * s.unit m) ∧ Margin F δ C)) →
        ∀ {E} {P : Fin j.n → N}
          (p : ∀ i, Mor (P i) (b.v (C \ j.word i) ⊗ₒ E)), c.rank E = 1 →
          (∀ i, OK c tol (p i)) →
          ∀ v : Spigot (bipro fun t : j.Copies s m => P t.1), v.Rotor c.rank →
            c.error (row (fun t : j.Copies s m =>
              b.mul (A ∪ j.word t.1) (C \ j.word t.1) (A ∪ C))
              (fun t => through (p t.1) (leg v t))) ≤ ε * s.unit m

end

section

variable {N : Ac.{0}} [Tensor N]
variable {K : Kit} {F : Face} {s : Scale}
variable {b : Book N Token} {c : Cost N}
variable {R u d δ η M : ℝ} {vol : (Col → ℝ) → ℝ}

omit [Tensor N] in
private theorem cost_le {X Y : N} {x t : ℝ} {f : Mor X Y}
    (h : c.loss f ≤ u*t) (src : x*t - c.rank X ≤ (u+M*u)*t)
    (tgt : c.rank Y ≤ (x+2*u)*t) :
    c.error f ≤ (5+M)*u*t := by
  unfold Cost.loss at h
  unfold Cost.error Cost.loss Cost.deficit
  linarith

structure Cost.Tallies (c : Cost N) : Prop where
  rank_tensor (X Y : N) : c.rank (X ⊗ₒ Y) = c.rank X * c.rank Y
  rank_bipro {ι : Type} [Fintype ι] (A : ι → N) : c.rank (bipro A) = ∑ i, c.rank (A i)

theorem Cost.Meter.tallies (m : c.Meter) : c.Tallies := ⟨m.rank_tensor,m.rank_bipro⟩

private theorem Checks.rebate {r : ℕ}
    (h : Checks K F s b c vol (R+R) u δ η r)
    (hc : c.Tallies)
    (r0 : 0 ≤ R) (u0 : 0 ≤ u) (m0 : 0 ≤ M)
    (bound : ∀ y, 0 ≤ y → (∀ i, y i ≤ R) → |vol y| ≤ M)
    (mod : ∀ y z, 0 ≤ y → (∀ i, y i ≤ R) →
      0 ≤ z → (∀ i, z i ≤ d) → |vol (y+z) - vol y| ≤ u) :
    Rebate K F s b c R ((5+M)*u) d δ η (r+1) := by
  have rr : R ≤ R+R := le_add_of_nonneg_right r0
  have src {A m} (a : TestWord F K R A m) :
      vol A.widthR * s.unit m - c.rank (b.v A) ≤ u * s.unit m := by
    rw [← div_le_iff₀ (s.unit_pos _),sub_div,mul_div_cancel_right₀ _ (s.unit_pos _).ne']
    linarith only [(abs_le.mp (h.rank (a.mono rr))).1]
  have tgt {A C m} (a : Box F K R A) (g : Box F K R C) (small : ∀ i, C.widthR i ≤ d)
      (dis : Disjoint A C) (k : TestWord F K (R+R) (A ∪ C) m) :
      c.rank (b.v (A ∪ C)) ≤ (vol A.widthR + 2*u) * s.unit m := by
    rw [← div_le_iff₀ (s.unit_pos _)]
    have l := (abs_le.mp (h.rank k)).2
    rw [Tokens.widthR_union dis] at l
    linarith only [l,(abs_le.mp (mod _ _ a.widthR_nonneg a.bound g.widthR_nonneg small)).2]
  open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert in
  have one {A C m} (a : TestWord F K R A m) (g : Box F K R C)
      (small : ∀ i, C.widthR i ≤ d) (dis : Disjoint A C) (bef : K.Before C m.word)
      {t} (ins : Single c (b.mul A C (A ∪ C)) t (u * s.unit m))
      {E P} (p : Mor P (b.v C ⊗ₒ E)) (e : c.rank E = 1) (ok : OK c t p)
      (v : Spigot P) (rot : v.Rotor c.rank) :
      c.error (one (b.mul A C (A ∪ C)) (through p v.val)) ≤ (5+M)*u*s.unit m := by
    refine cost_le (x:=vol A.widthR)
      (ins p e ok v rot) ?_ ?_
    · rw [hc.rank_tensor,rot.rank,mul_one]
      exact (src a).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg m0 u0)) (s.unit_pos _).le)
    · rw [hc.rank_tensor,hc.rank_tensor,e,rot.rank,mul_one,mul_one]
      exact tgt a.toBox g small dis (a.union g dis bef)
  constructor
  · intro A C m a g small dis bef E P p e ok v rot
    exact one a g small dis bef (h.insert (a.mono rr) (g.mono rr) dis bef) p e ok v rot
  · intro A C m n a g small dis bef mr
    exact one a g.toBox small dis bef (h.trim (a.mono rr) (g.mono rr) dis bef mr)
  · intro A C m a g small plain dis non j fit bef n tol tok E P p e ok v rot
    have rrn : r ≤ j.n := by omega
    have pos : 0 < j.n := by omega
    refine cost_le (x:=vol A.widthR)
      (h.bank (a.mono rr) (g.mono rr) plain dis non j fit bef rrn tol tok p e ok v rot) ?_ ?_
    · rw [hc.rank_bipro]
      refine le_trans (Bank.sum_ge pos (abs_le.mp (bound _ a.widthR_nonneg a.bound)).2
        m0 u0 ?_) ?_
      · intro i
        have l := src (fit.marked a g bef i.1)
        rw [Tokens.widthR_union (bef.mono (Finset.Subset.refl _) (j.subset i.1)).disjoint,
          show (j.word i.1).widthR = 0 from Marker.widthR _, add_zero] at l
        rwa [hc.rank_tensor,rot.rank,mul_one]
      · exact mul_le_mul_of_nonneg_right
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (h.ratio (g.mono rr) non j fit) m0)) (s.unit_pos _).le
    · rw [hc.rank_tensor,hc.rank_tensor,e,rot.rank,mul_one,mul_one]
      exact tgt a g.toBox small dis (fit.total a g dis bef pos)

end

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {K : I → Kit} {F : Face} {s : I → Scale}
variable {b : ∀ i, Book (N i) Token} {c : ∀ i, Cost (N i)} {vol : (Col → ℝ) → ℝ}

/-- For any desired accuracy, choose a threshold d: increments with
coordinates at most d cost little deficit (as well as little loss).
Margin for bank trim may be set arbitrarily small after d. -/
theorem Positive.rebate' (p : Positive U K F s b c vol)
    (hc : ∀ᶠ i in U.f, (c i).Tallies)
    {R ε : ℝ} (r : 0 ≤ R) (e : 0 < ε) :
    ∃ d, 0 < d ∧ ∀ δ, 0 < δ → ∃ η, 0 < η ∧ ∃ t, ∀ᶠ i in U.f,
      Rebate (K i) F (s i) (b i) (c i) R ε d δ η t := by
  obtain ⟨M,pos,bound⟩ := width_bound p.continuous R
  let u := ε/(5+M)
  have up : 0 < u := by unfold u; positivity
  obtain ⟨d,dpos,h⟩ := width_modulus (τ := Unit) isCompact_univ
    (p.continuous.comp continuous_snd) R up
  refine ⟨d,dpos,fun δ dlt => ?_⟩
  obtain ⟨η,hη,t,ck⟩ := p.checks (R+R) u δ up dlt
  refine ⟨η,hη,t+1,?_⟩
  rw [← show (5+M)*u = ε from mul_div_cancel₀ _ (by positivity)]
  exact (ck.and hc).mono fun _ a => a.1.rebate a.2 r up.le pos.le bound (h () trivial)

theorem Positive.rebate (p : Positive U K F s b c vol)
    (hc : ∀ᶠ i in U.f, (c i).Meter)
    {R ε : ℝ} (r : 0 ≤ R) (e : 0 < ε) :
    ∃ d, 0 < d ∧ ∀ δ, 0 < δ → ∃ η, 0 < η ∧ ∃ t, ∀ᶠ i in U.f,
      Rebate (K i) F (s i) (b i) (c i) R ε d δ η t :=
  p.rebate' (hc.mono fun _ m => m.tallies) r e

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
