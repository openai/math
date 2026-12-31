module

import OAI.NumberTheory.Langlands.FRep.RootsMap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.EulerFactor.Ghost

/-!
# Formal local factor via twisted point counts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


open Special Function Filter

variable {k : Type} [Field k] [Finite k]
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

namespace Datum
variable (P : Datum k ℂ)

variable (Ω) in
/-- Fixed points with twist. -/
abbrev Twisted (n : ℕ) (g : P.G) :=
  {y : Point Ω P.total // frob^[n] y = y ≫ P.right g}

variable (Ω) in
def count (n : ℕ) : ℂ :=
  (Nat.card P.G : ℂ)⁻¹ * ∑ g, (Nat.card (P.Twisted Ω n g) : ℂ) * P.U.char g

variable {P} {n : ℕ} {g : P.G} {c : Cycle (frob (Ω:=Ω) (X:=P.X))}

lemma shift {y : Point Ω P.total} (e : frob^[n] y = y ≫ P.right g) (h : P.G) :
    frob^[n] (y ≫ P.right h) = (y ≫ P.right h) ≫ P.right (h⁻¹*g*h) := by
  rw [iterate_comp, e, Category.assoc, Category.assoc, ← P.right_mul, ← P.right_mul,
    ← mul_assoc, mul_inv_cancel_left]


lemma AtCycle.lift (a : P.AtCycle c g) (hd : c.degree ∣ n) {x} (hx : x ∈ c.val) :
    ∃ y, y ≫ P.π = x ∧
      frob^[n] y = y ≫ P.right (g ^ (n/c.degree)) := by
  obtain ⟨y,hy,e⟩ := a
  rw [Cycle.range_eq hy] at hx
  obtain ⟨i,rfl⟩ := hx
  refine ⟨frob^[i] y, (iterate_comp ..).symm, ?_⟩
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, ← iterate_comp]
  congr 1
  obtain ⟨r,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ c.pos]
  induction r with
  | zero => rw [mul_zero, pow_zero, P.right_one, Category.comp_id]; rfl
  | succ r ih => rw [Nat.mul_succ, iterate_add_apply, e, iterate_comp, ih, Category.assoc,
      pow_succ, P.right_mul]

variable (P)
variable (Ω) in
abbrev Active (n : ℕ) := {c : Cycle (frob (Ω:=Ω) (X:=P.X)) // c.degree ∣ n}

lemma active (hn : 0 < n) (g : P.G) (y : P.Twisted Ω n g) :
    ∃ c : P.Active Ω n, y.val ≫ P.π ∈ c.val.val := by
  let x := y.val ≫ P.π
  have hx : IsPeriodicPt frob n x := by
    change frob^[n] (_ ≫ _) = _
    rw [iterate_comp, y.property, Category.assoc, P.over]
  let c : Cycle _ := ⟨_, x, minimalPeriod_pos_of_mem_periodicPts ⟨n,hn,hx⟩, rfl⟩
  have m : x ∈ c.val := ⟨0,rfl⟩
  exact ⟨⟨c,by rw [Cycle.degree_eq m]; exact hx.minimalPeriod_dvd⟩,m⟩

variable [IsAlgClosed Ω]

lemma index_equiv (hn : 0 < n) {γ : Cycle (frob (Ω:=Ω) (X:=P.X)) → P.G}
    (a : ∀ c, P.AtCycle c (γ c)) :
    ∃ e : (Σ c : P.Active Ω n, c.val.val × P.G) ≃ (Σ g, P.Twisted Ω n g),
      ∀ c x h, (e ⟨c, x, h⟩).1 = h⁻¹ * (γ c.val)^(n/c.val.degree) * h := by
  choose y pr twist using fun (c : P.Active Ω n) (x : c.val.val) =>
    (a c.val).lift c.property x.property
  let f : (Σ c : P.Active Ω n, c.val.val × P.G) → (Σ g, P.Twisted Ω n g) :=
    fun s => ⟨_,_,shift (twist s.1 s.2.1) s.2.2⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, fun _ _ _ => rfl⟩
  · rintro ⟨c,x,h⟩ ⟨c',x',h'⟩ e
    have ey : y c x ≫ P.right h = y c' x' ≫ P.right h' :=
      congrArg (fun s : Σ g, P.Twisted Ω n g => s.2.val) e
    have ex := congrArg (· ≫ P.π) ey
    rw [Category.assoc, Category.assoc, P.over, P.over, pr, pr] at ex
    have : c = c' := Subtype.ext (Subtype.ext
      (by rw [Cycle.range_eq x.property, Cycle.range_eq x'.property, ex]))
    subst c'
    have : x = x' := Subtype.ext ex
    subst x'
    have : h = h' := (P.transport _ _ (by rw [Category.assoc,P.over])).unique ey rfl
    rw [this]

  · rintro ⟨g,w,e⟩
    obtain ⟨c,hc⟩ := P.active hn g ⟨w,e⟩
    let x : c.val.val := ⟨_,hc⟩
    obtain ⟨h,eh,_⟩ := P.transport (y c x) w (pr c x)
    refine ⟨⟨c,x,h⟩, ?_⟩
    have ei := shift (twist c x) h
    rw [eh] at ei
    have : g = _ := (P.transport w (frob^[n] w) (by rw [e, Category.assoc, P.over])).unique
      e.symm ei.symm
    subst g
    exact congrArg _ (Subtype.ext eh)

lemma active_finite (hn : 0 < n) (hf : ∀ g, Finite (P.Twisted Ω n g)) :
    Finite (P.Active Ω n) := by
  choose γ a using P.exists_atCycle (Ω:=Ω)
  obtain ⟨e,_⟩ := P.index_equiv hn a
  have := Finite.of_equiv _ e.symm
  exact Finite.of_surjective (fun s : Σ c : P.Active Ω n, c.val.val × P.G => s.fst) (fun c => by
    obtain ⟨x,h⟩ := c.val.nonempty
    exact ⟨⟨c,⟨x,h⟩,1⟩,rfl⟩)

lemma count_eq (hn : 0 < n) (hf : ∀ g, Finite (P.Twisted Ω n g))
    {γ : Cycle (frob (Ω:=Ω) (X:=P.X)) → P.G} (a : ∀ c, P.AtCycle (Ω:=Ω) c (γ c))
    [Fintype (P.Active Ω n)] :
    P.count Ω n = ∑ c : P.Active Ω n, (c.val.degree : ℂ) *
      P.U.char ((γ c.val)^(n/c.val.degree)) := by
  classical
  let (g : P.G) : Fintype (P.Twisted Ω n g) := Fintype.ofFinite _
  let (c : P.Active Ω n) : Fintype c.val.val := Fintype.ofFinite _
  obtain ⟨e,he⟩ := P.index_equiv hn a
  rw [count]
  have : ∑ g, (Nat.card (P.Twisted Ω n g) : ℂ) * P.U.char g =
      ∑ w : Σ g, P.Twisted Ω n g, P.U.char w.1 := by
    rw [Fintype.sum_sigma]; simp [Nat.card_eq_fintype_card]
  rw [this, ← e.sum_comp, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Fintype.sum_prod_type]
  have conj (x y : P.G) : P.U.char (x⁻¹*y*x) = P.U.char y := by
    simpa only [inv_inv] using P.U.char_conj x⁻¹ y
  simp only [he, conj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Cycle.card]
  rw [mul_left_comm, inv_mul_cancel_left₀ (by exact_mod_cast Nat.card_pos.ne')]

end Datum

open EulerFactor PowerSeries

namespace CoeffSystem
variable (L : CoeffSystem k ℂ)

variable (Ω) in
def count (n : ℕ) := ∑ i, (L.obj i).count Ω n

def moment (c : L.ClosedIndex Ω) (g : (L.obj c.1).G) (n : ℕ) : ℂ :=
  if c.2.degree ∣ n then c.2.degree * (L.obj c.1).U.char (g^(n/c.2.degree)) else 0

lemma moment_ghost (c : L.ClosedIndex Ω) (g : (L.obj c.1).G) :
    Ghost ((((L.obj c.1).U.euler g).comp (Polynomial.X ^ c.2.degree)) : PowerSeries ℂ)⁻¹
      (L.moment c g) := by
  convert (Ghost.factor _ _ c.2.pos).inv using 1
  funext n
  unfold moment
  split <;> simp

variable [IsAlgClosed Ω]

lemma moment_sum {n} (hn : 0 < n) (hf : ∀ i g, Finite ((L.obj i).Twisted Ω n g))
    {γ : ∀ c : L.ClosedIndex Ω, (L.obj c.1).G}
    (a : ∀ c : L.ClosedIndex Ω, (L.obj c.1).AtCycle c.2 (γ c)) :
    ∀ᶠ S : Finset (L.ClosedIndex Ω) in atTop,
      ∑ c ∈ S, L.moment c (γ c) n = L.count Ω n := by
  classical
  let (i : L.ι) : Fintype ((L.obj i).Active Ω n) :=
    @Fintype.ofFinite _ ((L.obj i).active_finite hn (hf i))
  let e : (Σ i, (L.obj i).Active Ω n) ↪ L.ClosedIndex Ω :=
    ⟨fun c => ⟨c.1,c.2.val⟩, by
      rintro ⟨i,c⟩ ⟨j,c'⟩ h
      obtain rfl : i=j := congrArg Sigma.fst h
      exact congrArg _ (Subtype.ext (Sigma.mk.inj_iff.mp h).2.eq)⟩

  filter_upwards [eventually_ge_atTop (Finset.univ.map e)] with S hs
  rw [← Finset.sum_subset hs, Finset.sum_map, Fintype.sum_sigma, count]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(L.obj i).count_eq hn (hf i) (γ := fun c => γ ⟨i,c⟩) (fun c => a ⟨i,c⟩)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    change L.moment ⟨i,c.val⟩ _ _ = _
    unfold moment
    rw [ite_eq_left c.property]
    rfl
  · rintro ⟨i,c⟩ _ h
    have : ¬ c.degree ∣ n := fun hn =>
      h (Finset.mem_map.mpr ⟨⟨i, c, hn⟩, Finset.mem_univ _, rfl⟩)
    exact ite_eq_right this

lemma isZeta_of_ghost
    (hf : ∀ n : ℕ, 0 < n → ∀ i g, Finite ((L.obj i).Twisted Ω n g))
    {Z : PowerSeries ℂ} {t : ℕ → ℂ} (hz : Ghost Z t)
    (ht : ∀ n, 0 < n → L.count Ω n = t n) :
    L.IsZeta Ω Z := by
  intro P h n
  choose γ a eq using h
  have ghost (c) : Ghost (P c : PowerSeries ℂ)⁻¹ (L.moment c (γ c)) := by
    rw [eq]; exact L.moment_ghost c _
  filter_upwards [eventually_all.mpr (fun m : Fin n =>
    L.moment_sum (Nat.succ_pos m.val) (hf _ (Nat.succ_pos _)) a)] with S hs
  refine (Ghost.prod ghost S).coeff_eq hz n ?_
  rintro (_|m) hpos le
  · exact (lt_irrefl _ hpos).elim
  · exact (hs ⟨m,le⟩).trans (ht _ hpos)


lemma isZeta_of_trace {K G : Type} [Field K] [Group G]
    (hf : ∀ n : ℕ, 0 < n → ∀ i g, Finite ((L.obj i).Twisted Ω n g))
    (d : ℕ) (V : ℕ → FRep K G) (ι : K →+* ℂ) (φ : G)
    (trace : ∀ n : ℕ, 0 < n → L.count Ω n =
      ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * ι ((V i).char (φ^n))) :
    L.IsZeta Ω (localZeta d (fun i => ((V i).euler φ).map ι)) := by
  refine L.isZeta_of_ghost hf ?_ trace
  unfold localZeta
  apply Ghost.prod (a := fun i n => (-1 : ℂ)^i * ι ((V i).char (φ^n)))
  intro i
  dsimp only
  rw [← FRep.euler_map]
  by_cases hi : Even i
  · rw [ite_eq_left hi]
    simpa only [hi.neg_one_pow, one_mul, FRep.char_map, neg_neg] using
      (Ghost.euler ((V i).map ι) φ).inv
  · rw [ite_eq_right hi]
    simpa only [(Nat.not_even_iff_odd.mp hi).neg_one_pow, neg_one_mul, FRep.char_map] using
      Ghost.euler ((V i).map ι) φ

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
