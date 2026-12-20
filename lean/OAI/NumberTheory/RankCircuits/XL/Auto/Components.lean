module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Strong
public import OAI.NumberTheory.RankCircuits.XL.Auto.Sect

/-!
# Components of adelic sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


section

variable {X : Type*} [MulAction QG X] {L : Level} {s t : Sect X}

lemma Fixed.sect {u : GA} (h : Fixed L s) (m : u ∈ L.ga) (g : GA) :
    s (g * u) = s g :=
  DFunLike.congr_fun (h.eq m) g

lemma Fixed.stabilizer (h : Fixed L s) (g : GA) (γ : QG)
    (m : g⁻¹ * irat γ * g ∈ L.ga) : γ • s g = s g := by
  simpa [mul_assoc, Sect.equiv] using h.sect m g

lemma Fixed.at_k {N : ℕ} (h : Fixed (Level.full N) s)
    (k : KA) (γ : QG) (m : γ ∈ GammaQ N) :
    γ • s (ig k) = s (ig k) :=
  h.stabilizer _ _ ((mem_GammaQ_iff_conj ..).mp m)

lemma Fixed.of_res {N : ℕ} [NeZero N] (h : Fixed (Level.full N) s)
    {k j : KA} (e : KA.res N k = KA.res N j) :
    s (ig k) = s (ig j) := by
  have m : ig (j⁻¹ * k) ∈ (Level.full N).ga := by
    rw [Level.ig_mem_ga, Level.mem_full, map_mul, map_inv, e, inv_mul_cancel]
  simpa using h.sect m (ig j)

lemma Sect.ext_ka (h : ∀ k, s (ig k) = t (ig k)) : s = t :=
  Sect.ext fun g => by
    obtain ⟨x,k,rfl⟩ := factor_irat_ig g
    rw [Sect.equiv,Sect.equiv,h]

lemma Sect.finite_range_ig (s : Sect X) : (Set.range (fun k => s (ig k))).Finite := by
  obtain ⟨N,e,h⟩ := exists_fixed_full s
  have : NeZero N := ⟨e⟩
  choose k hk using KA.res_surjective N
  refine (Set.finite_range (fun x => s (ig (k x)))).subset ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨_, h.of_res (hk (KA.res N j))⟩

variable {ι : Type*}

def Cover (L : Level) (r : ι → GA) : Prop :=
  ∀ g, ∃ i x, ∃ u ∈ L.ga, irat x * r i * u = g

lemma Cover.ext {r : ι → GA} (c : Cover L r)
    (hs : Fixed L s) (ht : Fixed L t) (e : ∀ i, s (r i) = t (r i)) :
    s = t := by
  apply Sect.ext
  intro g
  obtain ⟨i,x,u,m,rfl⟩ := c g
  rw [hs.sect m, ht.sect m, Sect.equiv, Sect.equiv, e]

lemma Cover.exists_sect {r : ι → GA} (c : Cover L r)
    (good : L.Good) (f : ι → X)
    (compat : ∀ i j x, (r i)⁻¹ * irat x * r j ∈ L.ga → x • f j = f i) :
    ∃ s : Sect X, Fixed L s ∧ ∀ i, s (r i) = f i := by
  choose I a v m e using c
  let F g := a g • f (I g)
  have law (g) (i) (x) (u) (hu : u ∈ L.ga) (eqn : irat x * r i * u = g) :
      F g = x • f i := by
    unfold F
    rw [← inv_smul_eq_iff, ← mul_smul]
    apply compat
    have h : (r i)⁻¹ * irat (x⁻¹ * a g) * r (I g) = u * (v g)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, map_mul, map_inv]
      simpa only [mul_assoc, inv_mul_eq_iff_eq_mul] using (e g).trans eqn.symm
    rw [h]
    exact L.ga.mul_mem hu (L.ga.inv_mem (m g))
  have eqv (γ : QG) (g) : F (irat γ * g) = γ • F g := by
    simpa only [F,mul_smul] using law (irat γ * g) (I g) (γ * a g) _ (m g)
      (by rw [map_mul, mul_assoc _ _ (r _), mul_assoc, e])
  have fix (u) (hu : u ∈ L.ga) (g) : F (g * u) = F g :=
    law _ (I g) (a g) _ (L.ga.mul_mem (m g) hu) (by rw [← mul_assoc,e])
  let S : Sect X := ⟨F,eqv,
    mem_of_superset (good.isOpen_ga.mem_nhds (Subgroup.one_mem _)) (fun _ m => fix _ m)⟩
  exact ⟨S,(S.fixed_iff L).mpr fix,fun i =>
    show F (r i) = _ by simpa using law (r i) i 1 1 (Subgroup.one_mem _) (by simp)⟩

end

section

variable (N : ℕ) [NeZero N]

def UnitHat.lift (u : (ZMod N)ˣ) : UnitHat := (UnitHat.res_surjective N u).choose

@[simp] lemma UnitHat.res_lift (u : (ZMod N)ˣ) :
    UnitHat.res N (UnitHat.lift N u) = u := (UnitHat.res_surjective N u).choose_spec

/-- Diagonal component reps. -/
def compRep (u : (ZMod N)ˣ) : KA := KA.diagA (UnitHat.lift N u)

/-- Component number at principal N. -/
def compNo : GA →* (ZMod N)ˣ := (UnitHat.res N).comp dpos

lemma continuous_compNo : Continuous (compNo N) := (UnitHat.continuous_res N).comp continuous_dpos

@[simp] lemma compNo_irat (x : QG) : compNo N (irat x) = 1 := by simp [compNo]

lemma compNo_ig (k : KA) : compNo N (ig k) = (KA.res N k).det := by simp [compNo]

lemma compNo_full {g : GA} (h : g ∈ (Level.full N).ga) : compNo N g = 1 := by
  obtain ⟨k,m,rfl⟩ := h
  rw [compNo_ig, (Level.mem_full ..).mp m, map_one]

@[simp] lemma res_compRep (u : (ZMod N)ˣ) :
    KA.res N (compRep N u) = GL2.diagA u := by simp [compRep]

@[simp] lemma compNo_compRep (u : (ZMod N)ˣ) :
    compNo N (ig (compRep N u)) = u := by rw [compNo_ig, res_compRep, GL2.det_diagA]

lemma factor_of_compNo (g : GA) (r : KA) (e : compNo N (ig r) = compNo N g) :
    ∃ x, ∃ u ∈ (Level.full N).ga, irat x * ig r * u = g := by
  rw [compNo_ig] at e
  obtain ⟨x,k,hk,h⟩ := factor_irat_res g _ e
  have m : r⁻¹ * k ∈ (Level.full N).ka := by
    rw [Level.mem_full,map_mul,map_inv,hk,inv_mul_cancel]
  exact ⟨x,ig (r⁻¹ * k),⟨_,m,rfl⟩,by rwa [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]⟩

lemma cover_comp : Cover (Level.full N) (fun u => ig (compRep N u)) :=
  fun g => ⟨_,factor_of_compNo N g _ (compNo_compRep ..)⟩

lemma exists_sect_comp {X : Type*} [MulAction QG X] (f : (ZMod N)ˣ → X)
    (h : ∀ i x, x ∈ GammaQ N → x • f i = f i) :
    ∃ s : Sect X, Fixed (Level.full N) s ∧ ∀ i, s (ig (compRep N i)) = f i := by
  apply (cover_comp N).exists_sect (Level.good_full N)
  intro i j x m
  have : j = i := by simpa [inv_mul_eq_iff_eq_mul] using compNo_full N m
  subst j
  exact h i x ((mem_GammaQ_iff_conj ..).mpr m)

end

end OAI.NumberTheory.RankCircuits.XL.Auto
