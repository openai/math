module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Columns
public import OAI.NumberTheory.RankCircuits.XL.Cross.Fork
public import OAI.NumberTheory.RankCircuits.XL.Auto.WidthAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Filter

namespace Columns

variable {p : Primes} {t : Primes → ℤ_[p]} (C : Columns p t)
    {U V : Level}

theorem at_coin (hu : TameLevel p U) (m : ℕ) (Y : Chord) :
    C.put hu Y (Divs.coin p m) ∈ layer U m :=
  mem_layer.mpr ⟨C.fixed _ _ _, by
    rw [← map_nsmul, ← Divs.coins_one, Divs.torsion_coins, map_zero]⟩

def mirror (hu : TameLevel p U) (m : ℕ) :
    Functional p t →ₗ[ℤ_[p]] Symb (Divs p) where
  toFun f := Symb.of
    (fun g x y => f (C.put hu ⟨g,x,y⟩ (Divs.coin p m)))
    (by intros; rw [← map_add, C.chain])
    (fun γ g x y => congrArg _ (C.move hu ⟨g,x,y⟩ _ γ))
    (by
      filter_upwards [hu.good.isOpen_ga.mem_nhds U.ga.one_mem] with a ha
      exact fun g x y => congrArg _ (C.shift hu ⟨g,x,y⟩ _ ha))
  map_add' _ _ := Symb.ext fun _ _ _ => rfl
  map_smul' _ _ := Symb.ext fun _ _ _ => rfl

variable (hu : TameLevel p U) (m : ℕ)

theorem mirror_apply (f : Functional p t) (g : GA) (x y : P) :
    C.mirror hu m f g x y = f (C.put hu ⟨g,x,y⟩ (Divs.coin p m)) := rfl

theorem mirror_eq (f k : Functional p t) :
    C.mirror hu m f = C.mirror hu m k ↔ ∀ x ∈ layer U m, f x = k x := by
  constructor
  · intro e x hx
    obtain ⟨ι,_,a,r⟩ := compact_reps hu.good
    rw [← C.expansion hu r (mem_layer.mp hx).1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b,hb⟩ := Divs.exists_coins p m (jumpN p (a i) x)
      (by rw [← map_nsmul, (mem_layer.mp hx).2, map_zero])
    simp only [← hb, Divs.coins_eq, map_nsmul, edge, ← C.mirror_apply, e]
  · intro e
    exact Symb.ext fun _ _ _ => e _ (C.at_coin hu m _)

theorem mirror_zero (f : Functional p t) :
    C.mirror hu m f = 0 ↔ ∀ x ∈ layer U m, f x = 0 := by
  simpa only [map_zero, LinearMap.zero_apply] using C.mirror_eq hu m f 0

theorem mirror_torsion (f : Functional p t) :
    (p.val ^ m : ℕ) • C.mirror hu m f = 0 := by
  rw [← map_nsmul, mirror_zero]
  intro x hx
  change (p.val ^ m : ℕ) • f x = 0
  rw [← map_nsmul, (mem_layer.mp hx).2, map_zero]

theorem mirror_fixed (f : Functional p t) : Fixed U (C.mirror hu m f) :=
  fixed_iff.mpr fun _ ha => Symb.ext fun g x y =>
    congrArg f (C.shift hu ⟨g,x,y⟩ _ ha)

theorem mirror_shift (f : Functional p t)
    {a : GA} (ha : a ∈ gray p) (norm : a ∈ Subgroup.normalizer (U.ga : Set GA)) :
    a • C.mirror hu m f = C.mirror hu m (f.comp (slide a⁻¹)) := by
  refine Symb.ext fun g x y => ?_
  have e := C.normal hu ⟨g,x,y⟩ (Divs.coin p m)
    ((gray p).inv_mem ha) (Subgroup.inv_mem _ norm)
  rw [inv_inv] at e
  exact congrArg f e.symm

theorem mirror_centered (f : Functional p t) : Centered (C.mirror hu m f) := by
  intro a ha
  rw [C.mirror_shift hu m f (center_gray p ha) (Subgroup.center_le_normalizer _ ha), mirror_eq]
  exact fun x _ => congrArg f (x.centered _ (Subgroup.inv_mem _ ha))

theorem mirror_trSum (hv : TameLevel p V) (le : V ≤ U)
    {ι : Type} [Fintype ι] {g : ι → GA} (r : Reps U.ga V.ga g)
    (f : Functional p t) :
    C.mirror hv m (f.comp (trSum g)) = C.mirror hu m f := by
  refine Symb.ext fun a x y => ?_
  rw [mirror_apply, LinearMap.comp_apply, trSum_apply,
    C.trace_left hu hv le r, mirror_apply]

section

variable {q : Primes} (r : Fork p q U V)

theorem mirror_trL (f : Functional p t) :
    C.mirror r.hv m (f.comp (trL q)) = C.mirror r.hu m f := by
  have e : trL (p := p) (t := t) q = trSum (fun i => hereK q (Hecke.neighbor q i)) :=
    LinearMap.ext fun x => by rw [trL_apply, Lower_one, trSum_apply]
  rw [e, C.mirror_trSum r.hu m r.hv r.le r.reps]

theorem mirror_trR (f : Functional p t) :
    C.mirror r.hv m (f.comp (trR q)) = Wq q 1 • C.mirror r.hu m f := by
  have h : Wq q 1 ∈ gray p := mem_gray_one p (by simp [Wq, r.ne.symm])
  rw [← C.mirror_trL m r f,
    C.mirror_shift _ _ _ h (W_normalizes r.bottom), mirror_eq]
  intro x _
  have e : Wq q 1 • x = (Wq q 1)⁻¹ • x := by
    rw [eq_inv_smul_iff, ← mul_smul, x.centered _ (Wq_sq_center ..)]
  exact congrArg (f.comp (trL q)) e

theorem lower_mirror (f : Functional p t) :
    Lower q 1 (C.mirror r.hv m f) = C.mirror r.hu m f := by
  refine Symb.ext fun g x y => ?_
  rw [Lower_one, mirror_apply, ← C.trace_right r.hu r.hv r.le r.reps,
    map_sum, ← Symb.value_apply (R := ℤ_[p]), map_sum]
  rfl

/-- Hecke reflection: horizontal on columns equals vertical. -/
theorem mirror_hec (f : Functional p t) :
    Hec q (C.mirror r.hu m f) = C.mirror r.hu m (f.comp (HecL q ℤ_[p])) := by
  rw [← ((C.mirror_fixed r.hu m f).sph r.top).lower_one_W,
    ← C.mirror_trR m r, C.lower_mirror m r, mirror_eq]
  intro x hx
  exact congrArg f (trR_sph ((mem_layer.mp hx).1.sph r.top))

theorem mirror_deviation (n : ℕ) (f : Functional p t) :
    (deviation p t q ^ n) (C.mirror r.hu m f) =
    C.mirror r.hu m (f.comp (deviation p t q ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ', Module.End.mul_apply, ih, deviation_apply,
      C.mirror_hec m r, ← map_smul, ← map_sub]
    rw [mirror_eq, pow_succ]
    intro x _
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      HecL_apply, Module.End.mul_apply, deviation_apply, map_sub, map_smul]

end

theorem mirror_localized [Width] (f : Functional p t) :
    Localized p t (C.mirror hu m f) := by
  let S := (layer U m : Submodule ℤ_[p] (SymH p t)).carrier
  have fin : S.Finite := SymH.finite p t hu.good m
  have hl : ∀ᶠ q in cofinite, ∀ x ∈ S, nilAt p t q x :=
    fin.eventually_all.mpr fun x _ => x.localized
  filter_upwards [hl, hu.good.eventually_top, eventually_cofinite_ne p] with q hq top ne
  have h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, (deviation p t q ^ n) x = 0 :=
    fin.eventually_all.mpr fun x hx => (hq x hx).eventually
  obtain ⟨n,hn⟩ := h.exists
  use n
  rw [C.mirror_deviation m (fork_at_top ne hu top), mirror_zero]
  intro x hx
  rw [LinearMap.comp_apply, hn x hx, map_zero]

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
