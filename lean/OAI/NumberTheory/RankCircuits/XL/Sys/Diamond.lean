module

public import OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd
public import OAI.NumberTheory.RankCircuits.XL.North.Pole

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Auto Module

variable (q : Primes)

def diamond : Kq q := GL2.diagA (cycl q (loc q (tau q)))
def jewel : GA := hereK q (diamond q)

def gem : (ZMod q)ˣ := cycl₁ q (loc q (tau q))

lemma diamond_mem : diamond q ∈ flag q 1 := diagA_mem_flag ..

def ratioA : (flag q 1) →* ZMod q where
  toFun k := PadicInt.toZMod (k : Kq q).a
  map_one' := map_one _
  map_mul' k s := by
    have e : PadicInt.toZMod (s : Kq q).c = 0 := by
      rw [← castHom_residue_prime q 1 one_ne_zero, (mem_flag ..).mp s.2, map_zero]
    simp [e]

def ratioD : (flag q 1) →* ZMod q where
  toFun k := PadicInt.toZMod (k : Kq q).d
  map_one' := map_one _
  map_mul' k s := by
    have e : PadicInt.toZMod (k : Kq q).c = 0 := by
      rw [← castHom_residue_prime q 1 one_ne_zero, (mem_flag ..).mp k.2, map_zero]
    simp [e]

def ratio : (flag q 1) →* (ZMod q)ˣ :=
  (ratioA q).toHomUnits / (ratioD q).toHomUnits

lemma ratio_diag {k : Kq q} (hk : k ∈ flag q 1)
    (e : PadicInt.toZMod k.a = PadicInt.toZMod k.d) :
    ratio q ⟨k,hk⟩ = 1 :=
  div_eq_one.mpr (Units.ext e)

lemma ratio_diamond : ratio q ⟨diamond q, diamond_mem q⟩ = gem q := by
  have e : (ratioD q).toHomUnits ⟨diamond q, diamond_mem q⟩ = 1 :=
    Units.ext (map_one PadicInt.toZMod)
  rw [ratio, MonoidHom.div_apply, e, div_one]
  exact Units.ext (cycl₁_val q _).symm

variable (d : ℕ)

def facets : (flag q 1) →* (ZMod q)ˣ :=
  ratio q ^ (((q : ℕ)-1)/d)

/-- Refinement. -/
def cut : Subgroup (Kq q) :=
  (facets q d).ker.map (flag q 1).subtype

lemma mem_cut {k : Kq q} :
    k ∈ cut q d ↔ ∃ h : k ∈ flag q 1, facets q d ⟨k,h⟩ = 1 := by
  constructor
  · rintro ⟨⟨u,h⟩,e,rfl⟩
    exact ⟨h,e⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨k,h⟩,e,rfl⟩

lemma cut_le : cut q d ≤ flag q 1 := by
  intro k hk
  exact ((mem_cut q d).mp hk).choose

lemma cut_mem_iff {k : flag q 1} :
    (k : Kq q) ∈ cut q d ↔ facets q d k = 1 :=
  ⟨fun h => ((mem_cut ..).mp h).choose_spec, fun h => (mem_cut ..).mpr ⟨k.2,h⟩⟩

lemma cut_diag {k : Kq q} (hk : k ∈ flag q 1)
    (e : PadicInt.toZMod k.a = PadicInt.toZMod k.d) :
    k ∈ cut q d := by
  refine (mem_cut ..).mpr ⟨hk, ?_⟩
  rw [facets, MonoidHom.pow_apply, ratio_diag _ hk e, one_pow]

lemma cut_upper (z : ℤ_[q]) : GL2.upper z ∈ cut q d :=
  cut_diag _ _ (upper_mem_flag ..) rfl

lemma center_le_cut : Subgroup.center _ ≤ cut q d := by
  intro k hk
  obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hk
  exact cut_diag _ _ (scalar_mem_flag ..) rfl

lemma ball_le_cut : ball q 1 ≤ cut q d := by
  intro k hk
  refine cut_diag _ _ (ball_le_flag _ _ hk) ?_
  obtain ⟨ha,-,-,hd⟩ := (mem_ball_entries _ _ _).mp hk
  simp only [← castHom_residue_prime q 1 one_ne_zero, ha, hd]

lemma open_cut : IsOpen (cut q d : Set (Kq q)) :=
  Subgroup.isOpen_mono (ball_le_cut ..) (isOpen_ball ..)

lemma cut_self : cut q 1 = flag q 1 := by
  apply (cut_le ..).antisymm
  intro k hk
  refine (mem_cut ..).mpr ⟨hk, ?_⟩
  rw [facets, MonoidHom.pow_apply, Nat.div_one, ← Nat.totient_prime q.property, ← ZMod.card_units_eq_totient]
  exact pow_card_eq_one

lemma cut_conj {g k : Kq q} (hg : g ∈ flag q 1) (hk : k ∈ cut q d) :
    g⁻¹ * k * g ∈ cut q d := by
  let a : flag q 1 := ⟨g,hg⟩
  let b : flag q 1 := ⟨k,cut_le _ _ hk⟩
  have t : facets q d b = 1 := (cut_mem_iff ..).mp hk
  apply (cut_mem_iff (k := a⁻¹ * b * a) ..).mpr
  rw [map_mul, map_mul, t, mul_one, map_inv, inv_mul_cancel]

lemma cut_pow (hd : d ∣ (q : ℕ) - 1) {k : Kq q} (hk : k ∈ flag q 1) :
    k ^ d ∈ cut q d := by
  let b : flag q 1 := ⟨k,hk⟩
  apply (cut_mem_iff (k := b ^ d) ..).mpr
  rw [map_pow, facets, MonoidHom.pow_apply, ← pow_mul, Nat.div_mul_cancel hd,
    ← Nat.totient_prime q.property, ← ZMod.card_units_eq_totient]
  exact pow_card_eq_one

/-- Chosen powers are exactly a transversal. -/
theorem cut_reps (hd : d ∣ (q : ℕ) - 1)
    (ord : orderOf (gem q) = (q : ℕ) - 1)
    (k : Kq q) (hk : k ∈ flag q 1) :
    ∃! i : Fin d, (diamond q ^ (i : ℕ))⁻¹ * k ∈ cut q d := by
  let a : flag q 1 := ⟨diamond q,diamond_mem q⟩
  let b : flag q 1 := ⟨k,hk⟩
  have ha : ratio q a = gem q := ratio_diamond _
  let r := facets q d
  have q1 : (q : ℕ) - 1 ≠ 0 := (Nat.sub_pos_of_lt q.property.one_lt).ne'
  have dp : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero q1)
  have o : orderOf (r a) = d := by
    have dv := Nat.div_dvd_of_dvd hd
    dsimp only [r]
    rw [facets, MonoidHom.pow_apply, ha,
      orderOf_pow_of_dvd (ne_zero_of_dvd_ne_zero q1 dv) (by rwa [ord]),
      ord, Nat.div_div_self hd q1]
  have bij : Function.Bijective (fun n : Fin (orderOf (gem q)) => gem q ^ (n : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h),
        by rw [Fintype.card_fin, ord, ZMod.card_units_eq_totient, Nat.totient_prime q.property]⟩
  obtain ⟨⟨n,_⟩, hn⟩ := bij.2 (ratio q b)

  let i : Fin d := ⟨n % d,Nat.mod_lt _ dp⟩
  have hm := pow_mod_orderOf (r a) n
  rw [o] at hm
  have eq : r a ^ (i : ℕ) = r b := hm.trans <| by
    change gem q ^ n = _ at hn
    dsimp only [r]
    rw [facets, MonoidHom.pow_apply, MonoidHom.pow_apply, ha, ← hn, ← pow_mul,
      ← pow_mul, mul_comm]
  have iff (j : Fin d) : (diamond q ^ (j : ℕ))⁻¹ * k ∈ cut q d ↔ r a ^ (j : ℕ) = r b :=
    (cut_mem_iff (k := (a ^ (j : ℕ))⁻¹ * b) ..).trans <| by
      rw [map_mul, map_inv, map_pow, inv_mul_eq_one]
  refine ⟨i,(iff i).mpr eq, fun j e => Fin.ext ?_⟩
  have sm (j : Fin d) : (j : ℕ) < orderOf (r a) := by rw [o]; exact j.isLt
  exact pow_injOn_Iio_orderOf (sm j) (sm i) (((iff j).mp e).trans eq.symm)

variable {q d} {X : Type*} [MulAction GA X] {x : X}

lemma cut_move (hx : Stable q (cut q d) x) {g} (hg : g ∈ flag q 1) :
    Stable q (cut q d) (hereK q g • x) := by
  intro k hk
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul,
    ← map_inv, ← map_mul, ← map_mul]
  exact hx _ (cut_conj _ _ hg hk)

lemma cut_power (hx : Stable q (cut q d) x) (hd : d ∣ (q : ℕ) - 1) :
    jewel q ^ d • x = x := by
  rw [jewel, ← map_pow]
  exact hx _ (cut_pow _ _ hd (diamond_mem _))

lemma cut_restore (hx : Stable q (cut q d) x) (hd : d ∣ (q : ℕ) - 1)
    (ord : orderOf (gem q) = (q : ℕ) - 1)
    (hj : jewel q • x = x) :
    Stable q (flag q 1) x := by
  intro k hk
  obtain ⟨i,hi,-⟩ := cut_reps _ _ hd ord k hk
  have he := hx _ hi
  rw [map_mul, map_inv, map_pow, mul_smul, inv_smul_eq_iff] at he
  rw [he]
  exact (MulAction.stabilizer GA x).pow_mem hj _
