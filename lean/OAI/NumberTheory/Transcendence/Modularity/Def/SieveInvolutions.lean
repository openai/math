module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveSpec
import OAI.NumberTheory.Transcendence.Modularity.Def.SieveLinearGroup
import OAI.NumberTheory.Transcendence.Modularity.Galois.Eisen
import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr

/-!
# Residual image elements (for the Kummer sieve, modularity)

In the projective image on the cyclotomic kernel we can find involutions
whose product has order prime to p and is nonidentity. We don't classify:
try an absolutely irreducible pair; its trace triple (tr a, tr b, tr ab)
transforms interestingly under taking words.

Also: full image for p = 2; a scalar for p = 5.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Sieving

open Arith Local Matrix

variable {p : Nat.Primes}

section Search
variable {n : ℕ}
local notation "k" => ZMod n

private def comm (x y z : k) : k := x^2 + y^2 + z^2 - x*y*z - 2

private def search : ℕ → k → k → k → Bool
  | 0, _, _, _ => false
  | r+1, x, y, z =>
    if x = 0 ∧ y = 0 ∧ z^2 ≠ 4 then true else
    let t := comm x y z
    if x = 0 ∧ t ≠ -2 ∨ x^2 = 1 ∧ t ≠ 0 ∧ t ≠ -1 then
      search r x x (x^2 - t)   -- (a, b a b⁻¹)
    else
      search r y z (y*z - x)   -- (b, a b)

private lemma search_ok (hn : n.Prime) (sm : n ≤ 5) :
    ∀ x y z : k, comm x y z ≠ 2 → search 9 x y z := by
  have h := hn.two_le
  interval_cases n
  · decide +kernel
  · decide +kernel
  · exact absurd hn (by decide)
  · decide +kernel

private lemma realize {G : Type*} [Group G] {ρ : GR G k}
    (d : ∀ a, ρ.det a = 1) {r : ℕ} {a b : G}
    (h : search r (ρ.tr a) (ρ.tr b) (ρ.tr (a*b))) :
    ∃ g h, ρ.tr g = 0 ∧ ρ.tr h = 0 ∧ ρ.tr (g*h)^2 ≠ 4 := by
  induction r generalizing a b with
  | zero => simp [search] at h
  | succ r ih =>
    simp only [search] at h
    split at h
    · exact ⟨a, b, by assumption⟩
    split at h
    · apply ih (a := a) (b := b * a * b⁻¹)
      rw [eq_sub_of_add_eq (GR.tr_skein d a (b*a*b⁻¹)), GR.tr_conj,
        show a * (b*a*b⁻¹)⁻¹ = a*b*a⁻¹*b⁻¹ by group, GR.fricke d, ← sq]
      exact h
    · apply ih (a := b) (b := a*b)
      rw [GR.tr_mul ρ b, eq_sub_of_add_eq (GR.tr_skein d (a*b) b),
        mul_inv_cancel_right, mul_comm (ρ.tr _)]
      exact h

end Search

private lemma trace_cases {n : ℕ} (hn : n.Prime) (sm : n ≤ 5) :
    (n ≠ 2 → (0 : ZMod n) ≠ 4) ∧
    ∀ x : ZMod n, x^2 ≠ 4 → (x^2 = 0 ∧ n ≠ 2) ∨ (x^2 = 1 ∧ n ≠ 3) := by
  have h := hn.two_le
  interval_cases n
  · decide
  · decide
  · exact absurd hn (by decide)
  · decide

open ProjGenLinGroup

local notation "k" => ZMod p
variable {ρ : Res p} {g h : GQ}

private lemma proj_one (a : k) (ha : (ρ g).val = a • (1 : Mat p)) : proj ρ g = 1 := by
  apply mk_eq_one.mpr
  rw [Subgroup.mem_center_iff]
  intro b
  apply Units.ext
  simp [ha]

private lemma trace_sq_eq (d : ρ.det g = 1) (d' : ρ.det h = 1)
    (he : proj ρ g = proj ρ h) : ρ.tr g ^ 2 = ρ.tr h ^ 2 := by
  obtain ⟨u,hu⟩ := mk_eq_mk_iff.mp he
  have usq := congrArg GeneralLinearGroup.det hu
  change GeneralLinearGroup.det (ρ g) = _ at d
  change GeneralLinearGroup.det (ρ h) = _ at d'
  simp [d, d', GeneralLinearGroup.det_scalar] at usq
  rw [GR.tr, GR.tr, ← hu, Units.val_mul, GeneralLinearGroup.coe_scalar,
    scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, mul_one, trace_smul,
    smul_eq_mul, mul_pow, ← Units.val_pow_eq_pow_val, usq, Units.val_one, one_mul]

private lemma sq_formula (g : GQ) :
    (ρ (g^2)).val = ρ.tr g • (ρ g).val - (ρ.det g).val • (1 : Mat p) := by
  rw [sq, map_mul, Units.val_mul, GR.det_apply, ← mul_adjugate, eq_sub_iff_add_eq,
      ← mul_add, GR.cayley, mul_smul_comm, mul_one]
  rfl

private lemma scalar_pow {r : ℕ} (d : ρ.det g = 1)
    (he : (r = 2 ∧ ρ.tr g^2 = 0) ∨ (r = 3 ∧ ρ.tr g^2 = 1)) :
    ∃ a : k, a^2 = 1 ∧ (ρ (g^r)).val = a • (1 : Mat p) := by
  rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact ⟨-1, by simp, by rw [sq_formula]; simp [sq_eq_zero_iff.mp h, d]⟩
  · refine ⟨-ρ.tr g, by simpa using h, ?_⟩
    rw [pow_succ, map_mul, Units.val_mul, sq_formula, d, Units.val_one, one_smul,
      sub_mul, one_mul, smul_mul_assoc, ← Units.val_mul, ← map_mul, ← sq, sq_formula, d]
    simp [smul_sub, smul_smul, ← sq, h]

structure Probe (ρ : Res p) (r : ℕ) (g : GQ) : Prop where
  cyc : cycQ p g = 1
  power : proj ρ (g ^ r) = 1
  test_of {s} : cycQ p s = 1 → proj ρ s = proj ρ g → Test ρ s

private lemma mkProbe (good : ρ.Good) {r : ℕ}
    (c : cycQ p g = 1)
    (he : (r = 2 ∧ ρ.tr g^2 = 0) ∨ (r = 3 ∧ ρ.tr g^2 = 1))
    (pr : p.val ≠ 2 → ¬ p.val ∣ r)
    (disc : p.val ≠ 2 → ρ.tr g^2 ≠ 4) (ne : proj ρ g ≠ 1) :
    Probe ρ r g := by
  have dg : ρ.det g = 1 := good.det_ker ⟨g,c⟩
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨a,-,ha⟩ := scalar_pow dg he
    exact proj_one _ ha
  intro s cs ps
  have ds : ρ.det s = 1 := good.det_ker ⟨s,cs⟩
  have tr := trace_sq_eq ds dg ps
  refine ⟨fun ⟨a, ha⟩ => ne (ps.symm.trans (proj_one a ha)), ?_, ?_⟩
  · intro hp h
    rw [← tr] at he
    obtain ⟨a,asq,ha⟩ := scalar_pow ds he
    have one : ρ s ^ (r*2) = 1 := Units.ext (by
      rw [pow_mul, ← map_pow, sq, Units.val_mul, ha, smul_mul_assoc, one_mul,
        smul_smul, ← sq, asq, one_smul, Units.val_one])
    have dvd := p.2.dvd_mul.mp (h.trans (orderOf_dvd_of_pow_eq_one one))
    exact hp ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp (dvd.resolve_left (pr hp)))
  · rw [ds, Units.val_one, mul_one, tr]
    exact disc

private lemma nontriv (d : ρ.det g = 1) (disc : ρ.tr g ^ 2 ≠ 4) : proj ρ g ≠ 1 := by
  intro he
  apply disc
  rw [← map_one (proj ρ)] at he
  rw [trace_sq_eq d (map_one _) he, GR.tr_id]; norm_num

private lemma leftProbe (good : ρ.Good) (g h : (cycQ p).ker)
    (tg : ρ.tr g = 0) (th : ρ.tr h = 0) (t : ρ.tr (g.val * h.val)^2 ≠ 4) :
    Probe ρ 2 g := by
  have disc (hp : p.val ≠ 2) : ρ.tr g^2 ≠ 4 := by
    simpa only [tg, sq, mul_zero] using (trace_cases p.2 good.small).1 hp
  refine mkProbe good g.2 (.inl ⟨rfl, by simp [tg]⟩)
    (mt (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp) disc ?_
  by_cases hp : p.val ≠ 2
  · exact nontriv (good.det_ker g) (disc hp)
  intro he
  apply t
  rw [trace_sq_eq (d := show ρ.det (g.val * h.val) = _ from good.det_ker (g*h))
        (d' := show ρ.det h.val = _ from good.det_ker h) (by rw [map_mul, he, one_mul]), th]
  rw [show p = ⟨2,Nat.prime_two⟩ from Subtype.ext (not_ne_iff.mp hp)]; decide

lemma probe_pair (good : ρ.Good) :
    ∃ g h r, Probe ρ 2 g ∧ Probe ρ 2 h ∧ (¬ p.val ∣ r) ∧ Probe ρ r (g*h) := by
  obtain ⟨a,b,ne⟩ := good.strong.exists_tr_comm good.det_ker
  rw [GR.fricke good.det_ker] at ne
  obtain ⟨g,h,tg,th,t⟩ := realize good.det_ker (search_ok p.2 good.small _ _ _ ne)
  change ρ.tr (g.val * h.val)^2 ≠ 4 at t
  have left := leftProbe good g h tg th t
  have right := leftProbe good h g th tg (by rw [GR.tr_mul]; exact t)
  have ne := nontriv (d := show ρ.det (g.val * h.val) = _ from good.det_ker (g*h)) t
  rcases (trace_cases p.2 good.small).2 _ t with ⟨e,hp⟩ | ⟨e,hp⟩
  · have pr := mt (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hp
    exact ⟨g,h,2,left,right,pr,
      mkProbe good (g*h).prop (.inl ⟨rfl,e⟩) (fun _ => pr) (fun _ => t) ne⟩
  · have pr := mt (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_three).mp hp
    exact ⟨g,h,3,left,right,pr,
      mkProbe good (g*h).prop (.inr ⟨rfl,e⟩) (fun _ => pr) (fun _ => t) ne⟩

private lemma card_lb {G : Type*} [Group G] {r : GR G k} (h : r.AbsIrr) :
    4 ≤ Nat.card r.range := by
  let := Fintype.ofFinite r.range
  have ht : Submodule.span k (Set.range fun g : r.range => g.val.val) = ⊤ :=
    top_unique (h.ge.trans (Submodule.span_mono (by
      rintro _ ⟨g,rfl⟩
      exact ⟨r.rangeRestrict g,rfl⟩)))
  have hn := finrank_range_le_card (R := k) (fun g : r.range => g.val.val)
  rw [Set.finrank, ht, finrank_top, Module.finrank_matrix] at hn
  rw [Nat.card_eq_fintype_card]
  simpa using hn

lemma disjoint_two (good : ρ.Good) (hp : p.val = 2) (t : ℤ_[p]ˣ) :
    ∃ g, cycQ p g = t ∧ proj ρ g = 1 := by
  let r := ρ.comp (cycQ p).ker.subtype
  have surj : Function.Surjective r := by
    apply MonoidHom.range_eq_top.mp
    apply r.range.eq_top_of_card_eq
    have hg : Nat.card (GL (Fin 2) k) = 6 := by rw [card_gl, hp]; rfl
    rw [hg]
    have eq := r.range.index_mul_card.trans hg
    have lb : 4 ≤ Nat.card r.range := card_lb good.strong
    rcases Nat.lt_or_ge r.range.index 2 with h|h
    · interval_cases r.range.index <;> omega
    · have := Nat.mul_le_mul h lb
      omega
  obtain ⟨g,rfl⟩ := cycQ_surjective p t
  obtain ⟨h,eh⟩ := surj (ρ g)⁻¹
  change ρ h.val = _ at eh
  refine ⟨g * h, by rw [map_mul, (cycQ p).mem_ker.mp h.prop, mul_one], ?_⟩
  rw [proj, MonoidHom.comp_apply, map_mul, eh, mul_inv_cancel, map_one]

private lemma trace_choice (good : ρ.Good) (dvd : p.val ∣ Nat.card ρ.range)
    (s : GQ) :
    ∃ g, ρ.det g = ρ.det s ∧ ρ.tr g = 0 := by
  obtain ⟨w,z,hz⟩ := contains_n ρ.range dvd
  let r : Res p := ρ.change w
  have hn : G2.n k 1 ∈ r.range := ⟨z, by
    rw [show r z = _ from ρ.change_apply z w, hz]; group⟩
  have hb : ∃ x : (cycQ p).ker, (r (x.val * s)).val 1 0 ≠ 0 := by
    by_contra! hb
    have eq : (r s).val * single 0 1 1 = (r s).val * 0 := by
      apply (good.strong.change w).trace_ext
      intro x
      change trace ((r x.val).val * _) = _
      rw [← mul_assoc, ← Units.val_mul, ← map_mul]
      simp [trace_mul_single, hb, -map_mul]
    simpa using congrArg (fun a : Mat p => a 0 1) ((r s).mul_right_inj.mp eq)
  obtain ⟨x,hx⟩ := hb
  let b := x.val * s
  obtain ⟨y,hy⟩ := n_all_mem hn (-r.tr b / (r b).val 1 0)
  have dy : ρ.det y = 1 := by
    rw [← ρ.det_change w, GR.det, MonoidHom.comp_apply, hy, G2.det_n]
  refine ⟨b*y, ?_, ?_⟩
  · unfold b
    rw [map_mul, dy, mul_one, map_mul, show ρ.det x.val = _ from good.det_ker x, one_mul]
  · rw [← ρ.tr_change _ w]
    change r.tr _ = _
    rw [GR.tr, map_mul, hy, Units.val_mul, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    change (r b).val 1 0 ≠ 0 at hx
    rw [mul_div_cancel₀ _ hx, GR.tr, trace_fin_two]
    ring

lemma minus_five (good : ρ.Good) (hp : p.val = 5)
    (dvd : p.val ∣ Nat.card (projG ρ)) :
    ∃ g, proj ρ g = 1 ∧ (cycMod p g).val = -1 := by
  rw [projG, proj, MonoidHom.range_comp] at dvd
  have hd := dvd.trans (Subgroup.card_dvd_of_surjective _ (mk.subgroupMap_surjective _))
  let t : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨g,d,tr⟩ := trace_choice good hd (FrobQ t)
  refine ⟨g^2, proj_one (-(ρ.det g).val) (by rw [sq_formula, tr]; simp), ?_⟩
  have tp : t ≠ p := by rintro h; rw [← h] at hp; exact (by decide : 2 ≠ 5) hp
  rw [← good.det_cyc, map_pow, d, good.det_cyc]
  simp [cycMod, cycQ_FrobQ tp]
  rw [show p = ⟨5,by decide⟩ from Subtype.ext hp]; decide

end OAI.NumberTheory.Transcendence.Modularity.Def.Sieving
