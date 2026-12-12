module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Ops
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.TwistZero
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct

/-!
# Spectral pieces on definite automorphic functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

abbrev two (f : NF 0) := Entry.mk 0 0 f

def UnitsFixed (π : Form S) (k : r ∈ S) (v : π) : Prop :=
  ∀ x ∈ Dq.U r, π.ρ (rg k x) v = v

structure Packet (π : Form S) (e : Entry) : Prop where
  split {q : Primes} (h : q ∉ S) : π.HasFactor (sg h) (e.loc q)
  fixed {r : Primes} (k : r ∈ S) {v : π} : v ≠ 0 → UnitsFixed π k v →
    ∃ χ, IsSt (e.loc r) χ ∧ iner r χ = 1
  ram {r : Primes} (k : r ∈ S) {χ} : IsSt (e.loc r) χ →
    ∀ x v, π.ρ (rg k x) v = χ (Dq.nrd r x) • v

def Abelian (π : Form S) : Prop :=
  ∀ {q} (h : q ∉ S) x y, Commute (π.ρ (sg h x)) (π.ρ (sg h y))

structure Piece (D : Definite S) where
  π : Form S
  ai : π.IsAI
  inc : π.Hom' D.aut
  inj : Function.Injective inc
  pr : D.aut.Hom' π

variable {D : Definite S}

instance (a : Piece D) : Nontrivial a.π := a.ai.irred.nontrivial

section
variable [Definite.Theory] [JLSS]

theorem decompose (x : D.aut) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Piece D), ∑ i, (a i).inc ((a i).pr x) = x := by
  obtain ⟨ι, fin, π, f, g, ir, h, e⟩ := (JLSS.ss D).decompose_vec x
  have ai (i) : (π i).IsAI :=
    ⟨D.adm.of_injective _ (h i).injective, ir i⟩
  exact ⟨ι, fin, fun i => ⟨π i, ai i, f i, (h i).injective, g i⟩, e⟩

theorem detect {x : D.aut} (hx : x ≠ 0) : ∃ a : Piece D, a.pr x ≠ 0 := by
  by_contra! h
  obtain ⟨_, _, a, e⟩ := decompose x
  exact hx (e.symm.trans (Finset.sum_eq_zero fun _ _ => by rw [h, map_zero]))

end

namespace Piece
variable (a : Piece D)

abbrev LeftRep (S : Finset Primes) := Rep.{0} ℂ (R.away K S)

def push (τ : LeftRep S) : (a.π.mult τ).Hom' (D.M τ) :=
  Rep.multMap a.inc (.id _)

lemma push_inj (τ) : Function.Injective (a.push τ) := by
  intro x y e
  ext v
  exact a.inj (congrArg (fun z : D.M τ => z v) e)

variable [ProductTheory]

lemma ram_detect {τ : LeftRep S} (fac : a.π.HasFactor (.inl ..) τ)
    {v : a.π} (hv : v ≠ 0) :
    ∃ F : (a.π.pull (MonoidHom.inr ..)).Hom' (D.M τ), F v ≠ 0 := by
  obtain ⟨f, hf⟩ := (ProductTheory.hasFactor_mult a.ai fac).exists_detect hv
  refine ⟨(a.push τ).comp' f, fun e => hf (a.push_inj τ ?_)⟩
  rw [map_zero]; exact e

lemma mult_nontrivial {τ : LeftRep S} (fac : a.π.HasFactor (.inl ..) τ) :
    Nontrivial (D.M τ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : a.π)
  obtain ⟨_, h⟩ := a.ram_detect fac hv
  exact ⟨_, _, h⟩

variable [Packets] [JLResult] (odd : Odd S.card)
include odd

lemma packet {f : NF 0} (fac : a.π.HasFactor (.inl ..) (f.away S)) :
    Packet a.π (two f) where
  split h := by
    rw [two, Entry.mk_zero_loc]
    exact fac.trans (f.away_loc S _ h)
  fixed {r} k v hv fix := by
    rw [two, Entry.mk_zero_loc]
    obtain ⟨F, h⟩ := a.ram_detect fac hv
    apply JLResult.unit D odd (q := ⟨r, k⟩)
    suffices F v ∈ (D.transferAt f ⟨r, k⟩).Fixed (Dq.U r) from
      fun e => h ((Submodule.mem_bot ℂ).mp (by rwa [e] at this))
    intro x
    exact (F.isIntertwining _ _ (DR.single (S := S) ⟨r, k⟩ x) v).symm.trans
      (congrArg _ (fix x x.property))
  ram {r} k χ st x v := by
    rw [two, Entry.mk_zero_loc] at st
    by_contra ne
    obtain ⟨F, h⟩ := a.ram_detect fac (sub_ne_zero.mpr ne)
    apply h
    rw [map_sub, sub_eq_zero, map_smul]
    exact (F.isIntertwining _ _ (DR.single (S := S) ⟨r, k⟩ x) v).trans
      (JLResult.st D odd ⟨r, k⟩ st x (F v))

theorem classify : Abelian a.π ∨ ∃ f, Packet a.π (two f) := by
  let τ := a.π.factor (MonoidHom.inl ..)
  have fac : a.π.HasFactor (.inl ..) τ := ProductTheory.hasFactor_inl a.ai
  by_cases nc : ∃ x y, ¬Commute (τ.ρ x) (τ.ρ y)
  · obtain ⟨f, e⟩ := JLResult.packet D odd τ fac.ai nc (a.mult_nontrivial fac)
    exact .inr ⟨f, a.packet odd (fac.congr_right e)⟩
  · push Not at nc
    left
    suffices ∀ x y, Commute ((a.π.pull (MonoidHom.inl ..)).ρ x)
        ((a.π.pull (MonoidHom.inl ..)).ρ y) from
      fun _ _ x y => this (R.prAway K S (GLAd.single _ x)) (R.prAway K S (GLAd.single _ y))
    intro x y
    refine LinearMap.ext fun v => fac.ext fun F => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, F.isIntertwining, F.isIntertwining,
        F.isIntertwining, F.isIntertwining]
    exact DFunLike.congr_fun (nc x y).eq (F v)

theorem of_transfer [Definite.Theory] [JLSS] {f : NF 0} (nt : Nontrivial (D.transfer f)) :
    ∃ a : Piece D, Packet a.π (two f) := by
  obtain ⟨F, hF⟩ := exists_ne (0 : D.transfer f)
  obtain ⟨v, hv⟩ : ∃ v, F v ≠ 0 := by by_contra! h; exact hF (DFunLike.ext _ _ h)
  obtain ⟨a, h⟩ := detect hv
  refine ⟨a, a.packet odd ((ProductTheory.hasFactor_inl_iff a.ai (f.away_ai S)).mpr ?_)⟩
  exact ⟨Rep.multMap a.pr (.id _) F, 0, fun e => h (DFunLike.congr_fun e v)⟩

end Piece

/-! ## Local spectral calculation -/

variable {π : Form S} {e : Entry} {h : q ∉ S} {v : π} {J : Subgroup (DAd S)}

lemma Abelian.gap_zero [Hecke] (ha : Abelian π) (hv : v ∈ sphere π h) : gap π h v = 0 := by
  refine Raising.gap_zero hv (mem_sphere.mpr fun x hx => ?_)
  exact (DFunLike.congr_fun (ha h x (W q)).eq v).trans
    (congrArg _ (mem_sphere.mp hv x hx))

namespace Packet

variable [Packets]
variable (a : Packet π e)
include a

lemma good (hv : v ∈ sphere π h) (nv : v ≠ 0) : e.Good q := by
  obtain ⟨f, hf⟩ := (a.split h).exists_detect nv
  exact (e.good_iff q).mpr fun eq =>
    hf ((Submodule.mem_bot ℂ).mp (eq ▸ f.mem_Fixed hv))

lemma heck_eq (hv : v ∈ sphere π h) : heck π h v = e.T q • v := by
  refine (a.split h).ext fun f => ?_
  rw [map_smul]
  exact (map_T f v).trans (e.T_loc (f.mem_Fixed hv))

lemma cent_eq (hv : v ∈ sphere π h) : cent π h v = e.S q • v := by
  by_cases z : v = 0
  · rw [z, map_zero, smul_zero]
  refine (a.split h).ext fun f => ?_
  rw [map_smul]
  exact (map_S f v).trans (e.S_loc (a.good hv z) (f v))

lemma gap_eq (hv : v ∈ sphere π h) :
    gap π h v = (e.T q ^ 2 - (q.val + 1 : ℂ)^2 * e.S q) • v := by
  rw [gap_apply, a.heck_eq hv, map_smul, a.heck_eq hv, a.cent_eq hv]
  rw [pow_two (e.T q), sub_smul, mul_smul, mul_smul]

variable [Theory]

lemma cycle_st (hv : Cycle π h v) (nv : v ≠ 0) :
    ∃ χ, IsSt (e.loc q) χ ∧ iner q χ = 1 ∧ fricke π h v = (-χ (πq q)) • v := by
  obtain ⟨f, nf⟩ := (a.split h).exists_detect nv
  have fi := f.mem_Fixed hv.1
  have iwne : (e.loc q).Fixed (I q) ≠ ⊥ :=
    fun eq => nf ((Submodule.mem_bot ℂ).mp (eq ▸ fi))
  rcases (Spherical.i_iff (e.generic q)).mp iwne with g | ⟨χ, st, u⟩
  · have bt0 {w} (hw : bt π h w = 0) : trI (e.loc q) (f w) = 0 :=
      (map_trI f w).symm.trans (show f (bt π h w) = 0 by rw [hw, map_zero])
    refine (nf (Spherical.trI_pair_ker (e.generic q) g fi (bt0 (hv.2 false)) ?_)).elim
    rw [← f.map_ρ]
    exact bt0 (neg_eq_zero.mp (hv.2 true))
  · refine ⟨χ, st, u, (a.split h).ext fun F => ?_⟩
    rw [map_smul]
    exact (F.map_ρ (W q) v).trans (Spherical.W_st (e.generic q) st u (F.mem_Fixed hv.1))

omit a in
lemma nongap (g : e.Good q) : (e.T q)^2 - (q.val + 1 : ℂ)^2 * e.S q ≠ 0 := by
  obtain ⟨_, _, ps, u⟩ := (Spherical.k_iff (e.generic q)).mp ((e.good_iff q).mp g)
  obtain ⟨t, s⟩ := e.satake g (.inl ps)
  rw [t, s]
  exact sub_ne_zero.mpr (Spherical.gap (e.generic q) ps u)

lemma no_dup (hv : v ∈ sphere π h) (hw : fricke π h v ∈ sphere π h) : v = 0 := by
  by_contra nv
  exact smul_ne_zero (nongap (a.good hv nv)) nv
    ((a.gap_eq hv).symm.trans (Raising.gap_zero hv hw))

omit a [Packets] [Theory] in
private lemma solve (n t s : ℂ) (g : t^2 - n^2*s ≠ 0) (c d : ℂ) :
    ∃ x y, x*n + y*t = c ∧ -(x*t + y*s*n) = d := by
  refine ⟨(-n*s*c - t*d)/(t^2-n^2*s), (t*c+n*d)/(t^2-n^2*s), ?_, ?_⟩
  all_goals field_simp; ring

lemma preimage (hj : Full h J) (hv : v ∈ π.Fixed J) (c : Bool → ℂ) :
    ∃ w ∈ π.Fixed (edge q J), ∀ b, bd π h b w = c b • v := by
  by_cases nv : v = 0
  · exact ⟨0, Submodule.zero_mem _, fun _ => by rw [map_zero, nv, smul_zero]⟩
  have s := (hj.vertex.mp hv).1
  have i : v ∈ π.Fixed (edge q J) := π.Fixed_anti inf_le_left hv
  obtain ⟨x, y, r, t⟩ := solve _ _ _ (nongap (a.good s nv)) (c false) (c true)
  refine ⟨x • v + y • fricke π h v, Submodule.add_mem _ (Submodule.smul_mem _ _ i)
    (Submodule.smul_mem _ _ (hj.fricke_edge i)), ?_⟩
  rintro (_|_)
  · rw [bd_false, map_add, map_smul, map_smul, bt_fixed s, bt_fricke s, a.heck_eq s,
        smul_smul, smul_smul, ← add_smul, r]
  · rw [bd_true, map_add, map_smul, map_smul, map_add, map_smul, map_smul, bt_fricke s,
        fricke_twice (sphere_le π h s), a.heck_eq s, a.cent_eq s, map_smul, bt_fixed s, ← t]
    rw [neg_smul, add_smul (x * _)]
    rw [mul_smul, mul_smul, mul_smul]

end Packet

/-! ## Global consequences -/

variable [Definite.Theory] [JLSS] [ProductTheory] [Packets] [JLResult] [Theory]
variable {k : r ∉ S} (odd : Odd S.card)
include odd

theorem gap_kills_dup {x : D.aut}
    (h1 : x ∈ sphere D.aut h) (h2 : fricke D.aut h x ∈ sphere D.aut h)
    (h3 : x ∈ sphere D.aut k) : gap D.aut k x = 0 := by
  by_contra e
  obtain ⟨a, n⟩ := detect e
  apply n
  refine ((local_map k a.pr).map_gap x).trans ?_
  rcases a.classify odd with ab | ⟨_, p⟩
  · exact ab.gap_zero ((local_map k a.pr).on_sphere h3)
  · have m := local_map h a.pr
    have z := p.no_dup (m.on_sphere h1) ((m.map_fricke x) ▸ m.on_sphere h2)
    rw [z, map_zero]

theorem gap_preimage (hj : Full h J) (kj : Full k J)
    {x : D.aut} (hx : x ∈ D.aut.Fixed J) (c : Bool → ℂ) :
    ∃ w ∈ D.aut.Fixed (edge q J), ∀ b, bd D.aut h b w = c b • gap D.aut k x := by
  let y := gap D.aut k x
  have loc (a : Piece D) :
      ∃ w ∈ a.π.Fixed (edge q J), ∀ b, bd a.π h b w = c b • a.pr y := by
    rcases a.classify odd with ab | ⟨_, p⟩
    · have z : a.pr y = 0 :=
        ((local_map k a.pr).map_gap x).trans
          (ab.gap_zero ((local_map k a.pr).on_sphere (kj.vertex.mp hx).1))
      exact ⟨0, Submodule.zero_mem _, fun b => by rw [map_zero, z, smul_zero]⟩
    · exact p.preimage hj (a.pr.mem_Fixed (kj.gap_vertex hx)) c
  obtain ⟨_, _, a, e⟩ := decompose y
  choose w m bnd using fun i => loc (a i)
  refine ⟨∑ i, (a i).inc (w i), Submodule.sum_mem _ fun i _ => (a i).inc.mem_Fixed (m i),
    fun b => ?_⟩
  change _ = _ • y
  rw [map_sum, ← e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine ((local_map h (a i).inc).map_bd b _).symm.trans ?_
  rw [bnd, map_smul]
  rfl

end Raising
end OAI.NumberTheory.Transcendence.Modularity
