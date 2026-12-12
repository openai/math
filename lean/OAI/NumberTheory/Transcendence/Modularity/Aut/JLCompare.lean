module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLSteps
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLGeoSpec
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Multiplicity
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct

/-!
# Trace comparison

First the geometric comparison with an arbitrary test away;
then spectral isolation on the away-from-S group.
-/

@[expose] public section
noncomputable section

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity.JL

/-- Auxiliary semisimplicity node. -/
def SplitSS : Prop := ∀ S, (A.onSplit 2 S).IsSS

section

variable {G P : Type} [Group G] [Group P]
  {J K : Subgroup G} {J' K' : Subgroup P}
  {g : G} {d : P}

lemma Corr.prod (h : Corr J g K) (h' : Corr J' d K') :
    Corr (J.prod J') (g, d) (K.prod K') :=
  ⟨fun _ e => ⟨h.1 e.1, h'.1 e.2⟩, fun _ e => ⟨h.2 _ e.1, h'.2 _ e.2⟩⟩

lemma Corr.boxSelf {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
    {d : ∀ i, D i} {K : ∀ i, Subgroup (D i)}
    (hn : ∀ i, d i ∈ Subgroup.normalizer (K i : Set (D i))) :
    Corr (box K) d (box K) :=
  ⟨le_rfl, fun _ e => mem_box.mpr fun i =>
    (Subgroup.mem_normalizer_iff''.mp (hn i) _).mp (mem_box.mp e i)⟩

variable [TopologicalSpace G] [TopologicalSpace P]

lemma Corr.comap (e : P ≃ₜ* G) (h : Corr J g K) :
    Corr (J.comap e.toMonoidHom) (e.symm g) (K.comap e.toMonoidHom) := by
  refine ⟨fun _ hx => h.1 hx, ?_⟩
  intro x hx
  change e _ ∈ K
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
  exact h.2 _ hx

lemma relIndex_comap (e : P ≃ₜ* G) (J K : Subgroup G) :
    (J.comap e.toMonoidHom).relIndex (K.comap e.toMonoidHom) = J.relIndex K := by
  rw [Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective e.toMulEquiv.surjective]

lemma comap_co (e : P ≃ₜ* G) (h : K.IsCO) :
    (K.comap e.toMonoidHom).IsCO :=
  ⟨e.toHomeomorph.isCompact_preimage.mpr h.isCompact, h.isOpen.preimage e.continuous⟩

lemma pull_trace [IsTopologicalGroup G] [IsTopologicalGroup P]
    (e : P ≃ₜ* G) {π : Rep.{0} ℂ P} (h : π.IsSmooth)
    (hk : K.IsCO) (x : G) :
    (π.pull e.symm.toMonoidHom).cosetTrace x K =
      π.cosetTrace (e.symm x) (K.comap e.toMonoidHom) := by
  have := h.cosetTrace_pull (i := e.symm.toMonoidHom) e.symm.continuous hk.isCompact x
  have eq : K.comap e.toMonoidHom = K.map e.symm.toMonoidHom :=
    Subgroup.comap_equiv_eq_map_symm e.toMulEquiv K
  rwa [eq]

end

variable {S : Finset Primes}

/-- A configuration of matching cosets on a nonempty finite set. -/
structure Pack (S : Finset Primes) where
  D : Definite S
  nonempty : S.Nonempty
  g : (q : S) → GLq q
  K : (q : S) → Subgroup (GLq q)
  d : DR S
  H : (q : S) → Subgroup (Dq q)
  test : ∀ q, TestPair (g q) (K q) (d q) (H q)

namespace Pack

variable (p : Pack S) {L : Subgroup (GLAd.Away S)}

lemma co_K : (box p.K).IsCO := co_box (fun q => (p.test q).1.co_K)

lemma co_H : (box p.H).IsCO := co_box (fun q => (p.test q).1.co_H)

lemma co_G (hl : L.IsCO) : (Match.levG L p.K).IsCO :=
  comap_co (GLAd.splitAway S) (hl.prod p.co_K)

lemma co_D (hl : L.IsCO) : (Match.levD L p.H).IsCO :=
  hl.prod p.co_H

abbrev gx (a : GLAd.Away S) := (GLAd.splitAway S).symm (a, p.g)

structure Clean (L : Subgroup (GLAd.Away S)) : Prop where
  co : L.IsCO
  neatY : Neat Y (Match.levG L p.K)
  neatZ : Neat (Z p.D.Γ) (Match.levD L p.H)

lemma ell (a : GLAd.Away S) (L) : Ell (p.gx a) (Match.levG L p.K) := by
  obtain ⟨q, hq⟩ := p.nonempty
  let i : S := ⟨q, hq⟩
  refine ⟨i, fun k hk => ?_⟩
  rw [RestrictedProduct.mul_apply, show p.gx a i = p.g i from
    R.splitFinite_symm_mem GLq.K S (a, p.g) hq]
  have hmem : ((GLAd.splitAway S) k).2 i ∈ p.K i := mem_box.mp hk.2 i
  rw [GLAd.splitAway, R.splitFinite_snd] at hmem
  exact (p.test i).1.elliptic _ hmem

lemma exists_clean [Definite.Theory] [GeoTrace] (hl : L.IsCO) :
    ∃ J, J ≤ L ∧ p.Clean J := by
  obtain ⟨U, u, n⟩ := p.D.lattice.neat_of_local (p.co_D hl)
    (MonoidHom.fst ..) continuous_fst
    (by
      rintro _ ⟨x, rfl⟩ (e : p.D.away x = 1)
      rw [p.D.away_injective (e.trans (map_one _).symm), map_one])
  obtain ⟨J, hj, e⟩ := Subgroup.exists_co
    (Filter.inter_mem (Filter.inter_mem hl.nhds u)
      (continuous_subtype_val.continuousAt (GLAd.co_Kp 4).nhds))
  have le : J ≤ L := fun _ h => (e h).1.1
  refine ⟨J, le, hj, GeoTrace.neat.shrink ?_,
    n _ (fun _ h => ⟨le h.1, h.2⟩) (fun _ h => (e h.1).1.2)⟩
  intro k hk
  rw [GLAd.mem_Kp]
  intro q

  by_cases hq : q ∈ S
  · let i : S := ⟨q, hq⟩
    have : ((GLAd.splitAway S) k).2 i ∈ p.K i := mem_box.mp hk.2 i
    rw [GLAd.splitAway, R.splitFinite_snd] at this
    exact (p.test i).2 this
  · have hmem : ((GLAd.splitAway S) k).1.val ∈ GLAd.Kp 4 := (e hk.1).2
    rw [GLAd.splitAway, R.splitFinite_fst, GLAd.mem_Kp] at hmem
    rw [← R.prAway_apply_notMem GLq.K (show q ∉ (S:Set Primes) from hq) k]
    exact hmem q

lemma count_match [Definite.Theory] (m : Match.Global) (hl : p.Clean L) (a : GLAd.Away S) :
    FiniteFix Y (p.gx a) (Match.levG L p.K) ∧
    count Y (p.gx a) (Match.levG L p.K) =
      2 * p.D.aut.cosetTrace (a, p.d) (Match.levD L p.H) := by
  let J := srcLevel L a
  have hj := src_co hl.co a
  have hc : Corr J a L := le_srcLevel.mp le_rfl
  have cg : Corr (Match.levG J p.K) (p.gx a) (Match.levG L p.K) :=
    (hc.prod (Corr.boxSelf (fun q => (p.test q).1.normal_K))).comap (GLAd.splitAway S)
  have cd : Corr (Match.levD J p.H) (a, p.d) (Match.levD L p.H) :=
    hc.prod (Corr.boxSelf (fun q => (p.test q).1.normal_H))

  have fd := p.D.lattice.finite_orb (p.co_D hj).isOpen
  obtain ⟨e⟩ := m p.nonempty p.D a L J hc.1 hc.2 p.g p.K p.d p.H
    (fun q => (p.test q).1) hl.neatY hl.neatZ
  refine ⟨⟨_, cg, Finite.of_equiv _ e.symm⟩, ?_⟩
  rw [count_eq (p.co_G hl.co) (p.co_G hj) hl.neatY cg, Definite.aut,
      p.D.lattice.cosetTrace_count (p.co_D hl.co) hl.neatZ,
      count_eq (p.co_D hl.co) (p.co_D hj) hl.neatZ cd,
      gx, Nat.card_congr e, Nat.card_prod]
  have ig : (Match.levG J p.K).relIndex (Match.levG L p.K) = J.relIndex L :=
    (relIndex_comap (GLAd.splitAway S) (J.prod (box p.K)) (L.prod (box p.K))).trans
      ((slice_prod (box p.K)).relIndex J L)
  have id : (Match.levD J p.H).relIndex (Match.levD L p.H) = J.relIndex L :=
    (slice_prod (box p.H)).relIndex J L
  rw [ig, id, Nat.cast_mul, show (Nat.card Bool:ℂ) = 2 by simp, mul_div_assoc]

def combo (a : GLAd.Away S) (L : Subgroup (GLAd.Away S)) : ℂ :=
  (A.onSplit 2 S).cosetTrace (a, p.g) (L.prod (box p.K)) +
  p.D.aut.cosetTrace (a, p.d) (L.prod (box p.H))

lemma combo_eq [Bridge] (a) (hl : L.IsCO) :
    p.combo a L =
      (A.rep 2).cosetTrace (p.gx a) (Match.levG L p.K) +
      p.D.aut.cosetTrace (a, p.d) (Match.levD L p.H) :=
  congrArg₂ _ (pull_trace (GLAd.splitAway S) (Bridge.adm 2).smooth
    (hl.prod p.co_K) (a, p.g)) rfl

lemma gx_comm (x y a : GLAd.Away S) :
    ∃ u v : GLAd, p.gx (x * y * x⁻¹ * y⁻¹ * a) = u * v * u⁻¹ * v⁻¹ * p.gx a := by
  let e := (GLAd.splitAway S).symm
  refine ⟨e (x, 1), e (y, 1), ?_⟩
  change e _ = _ * e _
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  simp

end Pack

lemma onSplit_adm [Bridge] (S) : (A.onSplit 2 S).IsAdm :=
  (Bridge.adm 2).pull (i := (GLAd.splitAway S).symm.toMonoidHom)
    (GLAd.splitAway S).symm.continuous
    (GLAd.splitAway S).symm.toHomeomorph.isOpenMap

private lemma balance {r r' s s' : ℂ}
    (h : 2 * s - 2 * s' = -2 * (r-r')) : r'+s' = r+s := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  linear_combination -h

section

variable [Bridge] [Definite.Theory] [GeoTrace]

lemma Pack.combo_comm_clean (p : Pack S) (m : Match.Global)
    {L : Subgroup (GLAd.Away S)} (hl : p.Clean L) (x y a : GLAd.Away S) :
    p.combo (x * y * x⁻¹ * y⁻¹ * a) L = p.combo a L := by
  let b := x * y * x⁻¹ * y⁻¹ * a
  obtain ⟨fa, ca⟩ := p.count_match m hl a
  obtain ⟨fb, cb⟩ := p.count_match m hl b
  obtain ⟨u, v, e⟩ := p.gx_comm x y a
  rw [p.combo_eq _ hl.co, p.combo_eq _ hl.co]
  apply balance
  rw [← ca, ← cb]
  exact GeoTrace.trace (p.co_G hl.co) hl.neatY
    (p.ell a L) (p.ell b L) fa fb u v e

lemma Pack.combo_comm (p : Pack S) (m : Match.Global)
    (L : Subgroup (GLAd.Away S)) (hl : L.IsCO) (x y a : GLAd.Away S) :
    p.combo (x * y * x⁻¹ * y⁻¹ * a) L = p.combo a L := by
  have h : DistRule p.combo :=
    ((DistRule.trace (onSplit_adm S)).away p.g p.co_K).add
      ((DistRule.trace p.D.adm).away p.d p.co_H)
  obtain ⟨J, e, hj⟩ := p.exists_clean hl
  exact (h.translate _).compare h hl hj.co e a (fun k _ => p.combo_comm_clean m hj x y (a * k))

variable [ProductTheory] [JLSS]

lemma Pack.isolate (p : Pack S) (m : Match.Global) (ss : SplitSS)
    {τ : Rep.{0} ℂ (GLAd.Away S)} (ht : τ.IsAI)
    (hn : ∃ x y, ¬Commute (τ.ρ x) (τ.ρ y)) :
    (p.D.M τ).cosetTrace p.d (box p.H) =
      - ((A.onSplit 2 S).mult τ).cosetTrace p.g (box p.K) :=
  eq_neg_of_add_eq_zero_left ((add_comm ..).trans <|
    (onSplit_adm S).isolate (ss S) p.D.adm (JLSS.ss _) ht hn
      p.co_K p.co_H p.g p.d (p.combo_comm m))

end

theorem TraceIdentity.assemblyStep
    [Bridge] [Definite.Theory] [GeoTrace] [ProductTheory] [JLSS]
    [Packets] [Multiplicity] (m : Match.Global) (ss : SplitSS) :
    TraceIdentity := by
  constructor
  · intro S D hs f g K d H hm
    let p : Pack S := ⟨D, hs, g, K, d, H, hm⟩
    refine (p.isolate m ss (Packets.away_ai f S) (Packets.away_noncommute f S)).trans
      (congrArg Neg.neg ?_)
    exact (Multiplicity.ai f S).cosetTrace_pi (Multiplicity.hasFactor f S)
      (fun q => (hm q).1.co_K) g
  · intro S D hs τ ht hn absent g K d H hm
    let p : Pack S := ⟨D, hs, g, K, d, H, hm⟩
    have : Subsingleton ((A.onSplit 2 S).mult τ) := by
      by_contra! nt
      exact absent (Multiplicity.occurs (m := 0) S ht nt)
    refine (p.isolate m ss ht hn).trans ?_
    rw [Rep.cosetTrace_zero, neg_zero]

end OAI.NumberTheory.Transcendence.Modularity.JL
