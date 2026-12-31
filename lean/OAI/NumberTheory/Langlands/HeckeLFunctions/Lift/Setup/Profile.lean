module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Approx
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.ReductionActual
import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Bound.Clearance

/-! # Bounding presentations -/

@[expose] public section

noncomputable section

/-! ## Two-gate bound -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] {D : Display k} {P : Type}
variable (U : Setup D P)
variable [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]
variable {X : D.Test}

/-- Denominator in meromorphic ring. -/
def merUnit {g : X.base.unop} (hg : U.ord.Denom X g) : (U.dec X).Merˣ :=
  ((U.dec X).mer_unit (x := g) (by rw [Good.denom]; exact hg)).unit

@[simp] lemma val_merUnit {g : X.base.unop} (hg : U.ord.Denom X g) :
    (U.merUnit hg : (U.dec X).Mer) = (U.dec X).mer g :=
  IsUnit.unit_spec _

/-- Pole term of a gate. -/
def pole {g : X.base.unop} (hg : U.ord.Denom X g) : Trop k (U.dec X).Mer :=
  0 ⊔ -Trop.prin k (U.merUnit hg)

lemma pole_nonneg {g : X.base.unop} (hg : U.ord.Denom X g) : 0 ≤ U.pole hg :=
  le_sup_left

variable {t : U.ord.S} {p e : P}

lemma toMer_inc (t) (b : X.base.unop) :
    U.toMer t X (U.ord.inc t X b) = (U.dec X).mer b := by
  rw [← ConcreteCategory.comp_apply,U.inc_toMer]

variable [IsSite D]

lemma clear_gate_mer {x : U.ord.O t X} (hx : U.ord.Bound t p X x)
    {h : X.base.unop} (hh : U.ord.Gate t e X h)
    {m : ℕ} (hm : 0 < m) (hp : -p ≤ m • e) :
    ∃ a, U.toMer t X x * ((U.dec X).mer h)^m = (U.dec X).mer a := by
  obtain ⟨a,ha⟩ := hx.clear_gate hh hm hp
  use a
  have hl := Orders.lands_basic (U.dec X).mer
    (show IsUnit ((U.dec X).mer h) by rw [← U.val_merUnit hh.denom]; exact Units.isUnit _)
  have heq := congrArg (fun z => Reg.evalO (U.dec X).mer hl z) ha
  dsimp only at heq
  rw [← ConcreteCategory.comp_apply,Reg.resO_evalO,← ConcreteCategory.comp_apply,
    Reg.inc_evalO] at heq
  rw [← U.toMer_inc t, ← map_pow, ← map_mul]
  exact heq

variable {ρ : P} [IsOrderedAddMonoid P]

lemma two_gate_prin {u : (U.ord.O t X)ˣ} (hu : U.ord.Bound t p X u)
    {h g : X.base.unop} (hh : U.ord.Gate t e X h)
    (hg : U.ord.Bound t ρ X (U.ord.inc t X g)) (hd : U.ord.Denom X g)
    {m n : ℕ} (hm : 0 < m) (hp : -p ≤ m • e + n • ρ) :
    ∃ A, Trop.map (U.toMer t X).hom (Trop.prin k u) ≤
      Trop.map (U.dec X).mer.hom A + m • U.pole hh.denom + n • U.pole hd := by
  obtain ⟨a,ha⟩ := U.clear_gate_mer (hu.mul (hg.pow n)) hh hm
    (by rw [neg_add,← sub_eq_add_neg]; exact sub_le_iff_le_add.mpr hp)
  rw [map_mul,map_pow,toMer_inc] at ha
  let v := unitsMap (U.toMer t X) u
  let w := v * (U.merUnit hd)^n * (U.merUnit hh.denom)^m
  refine ⟨Trop.pair k a, ?_⟩
  rw [Trop.map_prin,Trop.map_pair]
  have he : (U.dec X).mer.hom a = (w : (U.dec X).Mer) := by
    simp only [w, Units.val_mul, Units.val_pow_eq_pow_val, val_merUnit]
    exact ha.symm
  rw [he,Trop.pair_unit]
  change Trop.prin k v ≤ _
  calc
    _ = Trop.prin k w + m • (-Trop.prin k (U.merUnit hh.denom)) +
      n • (-Trop.prin k (U.merUnit hd)) := by
        simp only [w,Trop.prin_mul,Trop.prin_pow,smul_neg,add_neg_cancel_right]
    _ ≤ _ := by unfold pole; gcongr <;> exact le_sup_right

private lemma rat_nat {q : ℚ} (hq : 0 ≤ q) {N : ℕ} (h : q.den ∣ N) :
    ∃ n : ℕ, (n : ℚ) = N * q := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hq)
  exact ⟨m*n, by rw [Nat.cast_mul, Nat.cast_mul,mul_comm _ (m:ℚ),mul_assoc,
    Rat.den_mul_eq_num,hn,Int.cast_natCast]⟩

lemma two_gate_rat {N : ℕ} (hN : 0 < N) {u : (U.ord.O t X)ˣ}
    (hu : U.ord.Bound t ((N:ℝ) • p) X u)
    {y} (hy : N • y = Trop.prin k u)
    {h g : X.base.unop} (hh : U.ord.Gate t e X h)
    (hg : U.ord.Bound t ρ X (U.ord.inc t X g)) (hd : U.ord.Denom X g)
    {δ b : ℚ} (hδ : 0 < δ) (hb : 0 ≤ b)
    (hp : -p ≤ (δ:ℝ) • e + (b:ℝ) • ρ) :
    ∃ A, Trop.map (U.toMer t X).hom y ≤
      Trop.map (U.dec X).mer.hom A + δ • U.pole hh.denom + b • U.pole hd := by
  let l := δ.den * b.den
  let M := l*N
  have hM : 0 < M := mul_pos (mul_pos δ.den_pos b.den_pos) hN
  obtain ⟨m,hm⟩ := rat_nat hδ.le (N := M) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨n,hn⟩ := rat_nat hb (N := M) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  have hm0 : 0 < m := by
    have : 0 < (m : ℚ) := hm.symm ▸ mul_pos hMq hδ
    exact_mod_cast this
  have hp' : -(l • (N:ℝ) • p) ≤ m • e + n • ρ := by
    have q : M • (-p) ≤ M • ((δ:ℝ) • e + (b:ℝ) • ρ) := by gcongr
    rw [Nat.cast_smul_eq_nsmul, ← mul_smul, ← smul_neg]
    refine q.trans ?_
    rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ M, ← Nat.cast_smul_eq_nsmul ℝ M,
      smul_smul, smul_smul]
    have hm' : (M:ℝ) * δ = m := by exact_mod_cast hm.symm
    have hn' : (M:ℝ) * b = n := by exact_mod_cast hn.symm
    rw [hm', hn', Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨A,hA⟩ := U.two_gate_prin (u := u^l) (hu.pow l) hh hg hd hm0 hp'
  rw [Trop.prin_pow, ← hy, ← mul_smul, map_nsmul] at hA
  refine ⟨(M:ℚ)⁻¹ • A, (smul_le_smul_iff_of_pos_left hMq).mp ?_⟩
  rw [smul_add, smul_add, map_smul, smul_smul, smul_smul, smul_smul, ← hm, ← hn,
    mul_inv_cancel₀ hMq.ne', one_smul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  exact hA

lemma two_gate_test {N : ℕ} (hN : 0 < N) {u : (U.ord.O t X)ˣ} {r : P}
    (hu : U.ord.Test t X N p r u)
    {y} (hy : N • y = Trop.prin k u)
    {h g : X.base.unop} (hh : U.ord.Gate t e X h)
    (hg : U.ord.Bound t ρ X (U.ord.inc t X g)) (hd : U.ord.Denom X g)
    {δ b : ℚ} (hδ : 0 < δ) (hb : 0 ≤ b)
    (hr : r ≤ (δ:ℝ) • e) (hp : |p| ≤ (b:ℝ) • ρ) :
    ∃ A, |Trop.map (U.toMer t X).hom y| ≤
      Trop.map (U.dec X).mer.hom A + δ • U.pole hh.denom + b • U.pole hd := by
  obtain ⟨A,hA⟩ := U.two_gate_rat hN hu.pos hy hh hg hd hδ hb
    (by rw [neg_sub, sub_eq_add_neg]; exact add_le_add hr ((neg_le_abs p).trans hp))
  have hy' : N • -y = Trop.prin k u⁻¹ := by rw [smul_neg,hy,Trop.prin_inv]
  obtain ⟨B,hB⟩ := U.two_gate_rat hN hu.neg hy' hh hg hd hδ hb
    (by rw [neg_sub, sub_neg_eq_add]; exact add_le_add hr ((le_abs_self p).trans hp))
  rw [map_neg] at hB
  refine ⟨A ⊔ B, abs_le'.mpr ⟨hA.trans ?_, hB.trans ?_⟩⟩
  · gcongr
    exact Trop.map_mono _ le_sup_left
  · gcongr
    exact Trop.map_mono _ le_sup_right

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

/-! ## The profile estimate and uniqueness of reduction -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter
open scoped Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
variable {U : Setup D P} {X : D.Test} {s t : U.ord.S} {p ρ : P} {b : ℚ}
variable {g : X.base.unop}
variable [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]

lemma gate_res (hg : U.ord.Gate t ρ X g) (h : t ≤ s) :
    U.ord.Bound s ρ X (U.ord.inc s X g) := by
  have ht : U.ord.Bound t ρ X (U.ord.inc t X g) := by
    apply Orders.Bound.of_mem hg.fit
    rw [Orders.inc, Reg.val_inc]; exact hg.mem
  rw [← U.ord.inc_res h, ConcreteCategory.comp_apply]
  exact ht.res h

variable [Points k] [IsSite D] [IsOrderedAddMonoid P]

lemma Row.estimate {x y r} (h : U.Row X s p r x y) {w : X.base.unop} {e : P}
    (hw : U.ord.Gate s e X w) (hg : U.ord.Gate t ρ X g) (a : t ≤ s)
    {δ : ℚ} (hδ : 0 < δ) (hb : 0 ≤ b)
    (hr : r ≤ (δ:ℝ) • e) (hp : |p| ≤ (b:ℝ) • ρ) :
    ∃ A, |y| ≤ Trop.map (U.dec X).mer.hom A + δ • U.pole hw.denom + b • U.pole hg.denom := by
  obtain ⟨d,_,_,⟨_,hN,_,hu,hy⟩,rfl⟩ := row_iff.mp h
  obtain ⟨A,hA⟩ := U.two_gate_test hN hu hy hw (gate_res hg a) hg.denom hδ hb hr hp
  use |Trop.map (U.dec X).inc.hom d| + A
  rw [map_add,Trop.map_abs,← trop_comp,add_assoc,add_assoc]
  rw [add_assoc] at hA
  rw [sub_eq_add_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg]
  exact add_le_add le_rfl hA

variable [IsOrderedModule ℝ P]

lemma Packet.estimate {x y} (h : U.Packet X s p x y)
    (hg : U.ord.Gate t ρ X g) (hb : 0 ≤ b) (hp : |p| ≤ (b:ℝ) • ρ) :
    (U.dec X).Estimate (U.dec X).mer y (b • U.pole hg.denom) := by
  obtain ⟨_,hr,hf,ε,pos,small,h⟩ := (h.res (show s ≤ s ⊔ t from le_sup_left)).rows
  obtain ⟨_,hw⟩ := Good.gates X _ _ hf hr
  choose δ lo hi using fun i => exists_rat_btwn (lt_add_of_pos_right (ε i) (pos i))
  have ratpos (i) : 0 < δ i := by exact_mod_cast (pos i).trans (lo i)
  refine ⟨_, U.pole_nonneg hw.denom,δ,fun i => (ratpos i).le,?_,fun i =>
    (h i).estimate hw hg le_sup_right (ratpos i) hb (by gcongr; exact (lo i).le) hp⟩
  exact squeeze_zero (fun i => (pos i).le.trans (lo i).le) (fun i => (hi i).le)
    (by simpa only [add_zero] using small.add small)

variable [HaveOmega k]
variable {z : VAt U.ts X} {d : VAt U.ds X}

/-- Paper 3 col:charts. -/
theorem profile_estimate (h : U.ext.Presented z p d)
    (hg : U.ord.Gate t ρ X g) (hb : 0 ≤ b) (hp : |p| ≤ (b:ℝ) • ρ) :
    ∃ y, (U.dec X).DOk y ∧ (U.dec X).dsym y = d ∧
      (U.dec X).Estimate (U.dec X).mer y (b • U.pole hg.denom) :=
  let ⟨_,_,_,hy,hd⟩ := packet_exists h
  ⟨_,hy.ok,hd,hy.estimate hg hb hp⟩

lemma mem_allVal (h : U.ext.Presented z 0 d) : d ∈ U.family.allVal.on X := by
  obtain ⟨_,hg⟩ := (Good.gates (U := U)) X ⊥ 0 .zero le_rfl
  obtain ⟨_,hy,hd,he⟩ := profile_estimate h hg (b := 0) le_rfl (by simp)
  exact ⟨_,hy,by rwa [zero_smul] at he,hd⟩

lemma mem_plus (h : U.ext.Lifted z 0 d) : d ∈ U.family.plus.on X :=
  h.mono fun _ _ => mem_allVal

variable (U) in
theorem tight : U.ext.Tight U.star :=
  U.ext.tight_of_noGlobal _ _ U.family.saturated_star.local_mem
    U.family.saturated_star.vanish (fun _ _ _ => mem_plus)

lemma mem_circle (hpb : (U.dec X).pb = ⊤) (h : U.ext.Presented z 0 d) :
    d ∈ U.family.circle.on X := by
  let j : X.base.unop ⟶ (U.dec X).Pb := CommAlgCat.ofHom
    ((AlgHom.id k _).codRestrict _ (by rw [hpb]; intro; trivial))
  have he : j ≫ (U.dec X).inc = 𝟙 _ := rfl
  apply U.family.pbVal.le_close X
  exact Deco.bounded_le j (by rw [← Category.assoc, he, Category.id_comp]) (mem_allVal h)

lemma diff_circle (hpb : (U.dec X).pb = ⊤) (h : U.ext.Presented z p d)
    {z' d'} (h' : U.ext.Presented z' p d') : d-d' ∈ U.family.circle.on X :=
  mem_circle (z := z-z') hpb (by simpa only [sub_self] using h.sub h')

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
