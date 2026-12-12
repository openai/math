module

public import OAI.NumberTheory.Transcendence.Groups.Torus.Conjugate
public import OAI.NumberTheory.Transcendence.Groups.SemisimpleConjugacy

/-!
# Groups with dense semisimple locus

A reductive group, including disconnected ones, has Zariski
dense semisimple locus. Consequently a dense open of the group
consists of semisimple elements that uniquely determine an
element given its semisimple part.

When a connected group (not necessarily reductive) has
dense semisimple locus, even an open part of a maximal torus
sweeps a dense constructible subset by conjugation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Groups Matrix Set

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G T : Subgroup (GL n ℂ)}

def ssLocus (G : Subgroup (GL n ℂ)) : Set (GL n ℂ) :=
  {x | x ∈ G ∧ IsSS x.val}

def DenseSS (G : Subgroup (GL n ℂ)) : Prop :=
  (G : Set _) ⊆ zClosure (ssLocus G)

lemma constructible_ssLocus (hG : ZClosed (SetLike.coe G)) :
    ZConstructible (ssLocus G) := by
  let f (p : GL n ℂ × (n → ℂ)) := p.1.val * diagonal p.2 * p.1⁻¹.val
  have hf : Regular f :=
    (regular_fst.units_val.mul regular_snd.matrix_diagonal).mul regular_fst.inv.units_val
  have e : {x : Matrix n n ℂ | IsSS x} = range f := by
    ext x
    constructor
    · intro hx
      obtain ⟨g, d, rfl⟩ := IsSS.exists_diagonal hx
      exact ⟨(g,d), rfl⟩
    · rintro ⟨⟨g,d⟩, rfl⟩
      exact (isSS_diagonal d).conj g
  refine hG.zConstructible.inter (ZConstructible.preimage
    (u := {x : Matrix n n ℂ | IsSS x}) ?_ regular_units_val)
  rw [e, ← image_univ]
  exact zClosed_univ.zConstructible.image hf

lemma denseSS_connected (hG : ZClosed (SetLike.coe G)) (hr : Reductive G)
    (hc : ZConnected (SetLike.coe G)) : DenseSS G := by
  obtain ⟨T, ht⟩ := exists_isMaxTorus G
  obtain ⟨u, ho, hn, hu⟩ := ht.toIsTorus.sweeping_component hG ht.le (one_mem _)
  have h : MapsTo Subtype.val u (ssLocus G) := by
    intro y hy
    obtain ⟨g, _, x, ⟨hx, _⟩, e⟩ := hu y hy
    refine ⟨y.prop, ?_⟩
    rw [ht.self_centralizing hG hc hr] at hx
    rw [← e]
    exact (ht.diagonalizable.isSS hx).conj g
  have du : zClosure u = zClosure univ := by
    simpa using hc.univ_subgroup.zIrreducible_univ.zClosure_inter ho (by simpa)
  intro g hg
  exact regular_subtype_val.mapsTo_zClosure h
    (show (⟨g,hg⟩ : G) ∈ zClosure u by rw [du]; exact subset_zClosure trivial)

lemma denseSS_reductive (hG : ZClosed (SetLike.coe G)) (hr : Reductive G) : DenseSS G := by
  intro x hx
  let H := zSubgroupClosure {ssPart x}
  have sh : ssPart x ∈ H := subset_zSubgroupClosure _ (mem_singleton _)
  have sg := hG.ssPart_mem hx
  have hH : H ≤ G := (zSubgroupClosure_le_iff hG).mpr (singleton_subset_iff.mpr sg)
  let C := fixedCentralizer G H
  have hC := closed_fixedCentralizer hG H
  have hd : DenseSS (zIdentityComponent C) :=
    denseSS_connected hC.zIdentityComponent ((reductive_iff_component hC).mp
      (reductive_fixedCentralizer hG hr
        (isSS_ssPart x).diagonalizable_closure.reductive
        (hH.trans Subgroup.le_normalizer))) (zConnected_zIdentityComponent _)
  have hu : uPart x ∈ zIdentityComponent C := by
    refine hC.unip_mem_component ⟨hG.uPart_mem hx, ?_⟩ (isUnip_uPart _)
    unfold H
    rw [centralizer_zSubgroupClosure]
    rintro _ rfl
    exact commute_parts x
  rw [← ssPart_mul_uPart x]
  refine (regular_const.mul regular_id').mapsTo_zClosure ?_ (hd hu)
  rintro y ⟨hy, hs⟩
  have hm := zIdentityComponent_le _ hy
  exact ⟨G.mul_mem sg hm.1, isSS_mul (isSS_ssPart x) hs (hm.2 _ sh)⟩

section

variable {X : Type} [Group X] [Preaffine X] [RegularMul X] [ZFiniteType X]

lemma zClosure_range_pow (x : X) :
    zClosure (range fun k : ℕ => x ^ k) = SetLike.coe (zSubgroupClosure {x}) := by
  have hx := subset_zSubgroupClosure {x} (mem_singleton x)
  refine Subset.antisymm (zClosure_minimal ?_ (zClosed_zSubgroupClosure _)) ?_
  · rintro _ ⟨k,rfl⟩; exact pow_mem hx _
  · rw [← Submonoid.coe_powers, ← coe_zSubgroupClosure_submonoid]
    exact zSubgroupClosure_mono (singleton_subset_iff.mpr (Submonoid.mem_powers x))

lemma zClosure_range_zpow (x : X) :
    zClosure (range fun k : ℤ => x ^ k) = SetLike.coe (zSubgroupClosure {x}) := by
  have hx := subset_zSubgroupClosure {x} (mem_singleton x)
  refine Subset.antisymm (zClosure_minimal ?_ (zClosed_zSubgroupClosure _)) ?_
  · rintro _ ⟨k,rfl⟩; exact zpow_mem hx _
  · rw [← zClosure_range_pow]
    exact zClosure_mono (range_subset_iff.mpr fun k => ⟨k, zpow_natCast ..⟩)

lemma recurrence (x : X) {u : Set X} (ho : ZOpen u) (h : 1 ∈ u) :
    ∃ k : ℕ, 0 < k ∧ x ^ k ∈ u := by
  have hx : x⁻¹ ∈ zClosure (range fun k : ℕ => x ^ k) := by
    rw [zClosure_range_pow]
    exact inv_mem (subset_zSubgroupClosure {x} (mem_singleton x))
  obtain ⟨_, hm, k, rfl⟩ := (@mem_closure_iff X (zariski X) _ _).mp hx
    ((· * x) ⁻¹' u) (ho.preimage (regular_id'.mul regular_const))
    (mem_preimage.mpr (by simpa))
  exact ⟨k+1, Nat.succ_pos _, by rw [pow_succ]; exact hm⟩

end

/-- An element of the semisimple locus that also absorbs:
a possible semisimple part of an element only if that element
is itself semisimple. -/
structure ClearSS (G : Subgroup (GL n ℂ)) (s : GL n ℂ) : Prop where
  mem : s ∈ G
  ss : IsSS s.val
  absorb {x} (hx : x ∈ G) : ssPart x = s → x = s

lemma clearSS_of_open (hG : ZClosed (SetLike.coe G)) {u : Set (GL n ℂ)} (ho : ZOpen u)
    (hu : SetLike.coe G ∩ u ⊆ ssLocus G) {s} (hs : s ∈ SetLike.coe G ∩ u) :
    ClearSS G s := by
  refine ⟨hs.1, (hu hs).2, fun {x} hx he => ?_⟩
  subst s
  obtain ⟨k, hk, hm⟩ := recurrence (uPart x) (u := (ssPart x * ·) ⁻¹' u)
    (ho.preimage (regular_const.mul regular_id')) (by simpa using hs.2)
  have hun (j : ℕ) : IsUnip (uPart x ^ j) := by
    induction j with
    | zero => rw [pow_zero]; exact isUnip_one
    | succ j ih =>
      rw [pow_succ]; exact ih.mul (isUnip_uPart _) ((Commute.refl _).pow_left _)
  have hk' : uPart x ^ k = 1 := by
    have h1 := (hu ⟨G.mul_mem hs.1 (G.pow_mem (hG.uPart_mem hx) k), hm⟩).2.ssPart_eq
    have h2 := (jordan_unique (isSS_ssPart x) (hun k) ((commute_parts x).pow_right _) rfl).1
    exact mul_left_cancel (by rw [mul_one, ← h1, h2])
  have : uPart x = 1 :=
    (isUnip_uPart _).eq_one_of_isSS (IsSS.of_pow (m := k) (by exact_mod_cast hk.ne')
      (by rw [← Units.val_pow_eq_pow_val, hk']; rfl))
  simpa [this] using (ssPart_mul_uPart x).symm

lemma DenseSS.exists_open (hd : DenseSS G) (hG : ZClosed (SetLike.coe G)) :
    ∃ u, ZOpen u ∧ SetLike.coe G ⊆ zClosure (SetLike.coe G ∩ u) ∧
      ∀ x ∈ SetLike.coe G ∩ u, ClearSS G x := by
  obtain ⟨u, ho, hu, hd⟩ := (constructible_ssLocus hG).exists_relative_dense_open
    (fun x hx => hx.1) hd
  exact ⟨u, ho, hd, fun _ => clearSS_of_open hG ho hu⟩

lemma ClearSS.conj {x} (hx : ClearSS G x) {g} (hg : g ∈ G) : ClearSS G (g * x * g⁻¹) := by
  refine ⟨G.mul_mem (G.mul_mem hg hx.mem) (G.inv_mem hg), hx.ss.conj _, ?_⟩
  intro y hy he
  have h : g⁻¹ * y * g⁻¹⁻¹ = x :=
    hx.absorb (G.mul_mem (G.mul_mem (G.inv_mem hg) hy) (G.inv_mem (G.inv_mem hg))) (by
      rw [ssPart_conjugate, he]
      simp [mul_assoc])
  rw [← h]
  simp [mul_assoc]

lemma clearSS_of_conj {g x} (hg : g ∈ G) (h : ClearSS G (g * x * g⁻¹)) : ClearSS G x := by
  simpa [mul_assoc] using h.conj (G.inv_mem hg)

/-- Conjugates under G. -/
def sweep (G : Subgroup (GL n ℂ)) (s : Set (GL n ℂ)) :=
  {y | ∃ g ∈ G, ∃ t ∈ s, y = g * t * g⁻¹}

lemma sweep_subset {s : Set (GL n ℂ)} (hs : s ⊆ G) : sweep G s ⊆ G := by
  rintro y ⟨g, hg, t, ht, rfl⟩
  exact G.mul_mem (G.mul_mem hg (hs ht)) (G.inv_mem hg)

lemma constructible_sweep (hG : ZClosed (SetLike.coe G)) {s : Set (GL n ℂ)}
    (hs : ZConstructible s) : ZConstructible (sweep G s) := by
  let f (p : GL n ℂ × GL n ℂ) := p.1 * p.2 * p.1⁻¹
  have e : sweep G s = f '' (SetLike.coe G ×ˢ s) := by
    ext x
    constructor
    · rintro ⟨g,hg,t,ht,rfl⟩; exact ⟨(g,t),⟨hg,ht⟩,rfl⟩
    · rintro ⟨⟨g,t⟩,⟨hg,ht⟩,rfl⟩; exact ⟨g,hg,t,ht,rfl⟩
  rw [e]
  exact ((hG.zConstructible.preimage regular_fst).inter (hs.preimage regular_snd)).image
    ((regular_fst.mul regular_snd).mul regular_fst.inv)

lemma zClosure_sweep_mono {s t : Set (GL n ℂ)} (h : s ⊆ zClosure t) :
    zClosure (sweep G s) ⊆ zClosure (sweep G t) := by
  refine zClosure_minimal ?_ zClosed_zClosure
  rintro _ ⟨g,hg,x,hx,rfl⟩
  refine ((regular_const.mul regular_id').mul regular_const).mapsTo_zClosure ?_ (h hx)
  exact fun y hy => ⟨g,hg,y,hy,rfl⟩

lemma DenseSS.sweep_torus (hd : DenseSS G) (hG : ZClosed (SetLike.coe G))
    (hc : ZConnected (SetLike.coe G)) (ht : IsMaxTorus G T) :
    zClosure (sweep G T) = SetLike.coe G := by
  refine Subset.antisymm (zClosure_minimal (sweep_subset ht.le) hG)
    (hd.trans (zClosure_mono ?_))
  rintro x ⟨hx, hs⟩
  obtain ⟨g,hg,h⟩ := ht.conjugate_ss hG hc hx hs
  exact ⟨g⁻¹, G.inv_mem hg, _, h, by simp [mul_assoc]⟩

lemma DenseSS.sweep_open (hd : DenseSS G) (hG : ZClosed (SetLike.coe G))
    (hc : ZConnected (SetLike.coe G)) (ht : IsMaxTorus G T) {u}
    (ho : ZOpen u) (hn : (SetLike.coe T ∩ u).Nonempty) :
    SetLike.coe G ⊆ zClosure (sweep G (SetLike.coe T ∩ u)) := by
  apply (hd.sweep_torus hG hc ht).ge.trans
  exact zClosure_sweep_mono (by
    rw [ht.connected.zIrreducible_subgroup.zClosure_inter ho hn]
    exact subset_zClosure)

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
