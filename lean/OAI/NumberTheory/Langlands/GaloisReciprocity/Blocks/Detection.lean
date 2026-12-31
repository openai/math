module

public import OAI.NumberTheory.Langlands.URep.URepBasic
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-! Component detection by finite types; conjugacy detection by types on open subgroups. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

section Compact

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

lemma isConj_of_irrep {x y : K}
    (h : ∀ X : FRep ℂ K, X.Simple → X.IsContinuous → X.char x = X.char y) :
    IsConj x y := by
  refine isConj_of_char_eq x y (fun u => ?_)
  have e := h _ u.simple u.urep.isContinuous_rep
  change u.urep.char x = _
  simpa only [UDual.rep, URep.char_rep] using e

lemma detect_id {x : K} (h : ∀ X : FRep ℂ K, X.Simple → X.IsContinuous →
    (Set.range X.ρ).Finite → X.ρ x = 1) :
    x ∈ connectedComponent (1 : K) := by
  rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter]
  rintro ⟨W, hw, hw'⟩
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hw hw'
  let p := QuotientGroup.mk' N.toSubgroup
  have r : IsConj (p x) 1 := by
    refine isConj_of_irrep (fun X hs hc => ?_)
    have lt := h _ (hs.comp_of_surjective (QuotientGroup.mk'_surjective _))
      (hc.comp p QuotientGroup.continuous_mk) ((Set.finite_range X.ρ).subset (by
        rintro _ ⟨a, rfl⟩; exact ⟨p a, rfl⟩))
    simp [FRep.char, show X.ρ (p x) = 1 from lt]
  exact hN ((QuotientGroup.eq_one_iff x).mp (show p x = 1 by simpa using r))

variable {G A : Type} [Group G] [Group A] (p : G →* A)

abbrev Zone (R : Subgroup A) := R.comap p

def into (i : K →* G) (R : Subgroup A) :
    Zone (p.comp i) R →* Zone p R :=
  (i.comp (Zone _ R).subtype).codRestrict _ (fun k => k.property)

lemma isConj_of_lifts (i : K →* G)
    (lift : ∀ X : FRep ℂ K, X.Simple → X.IsContinuous →
      ∃ Y : FRep ℂ G, (Y.comp i).Iso X)
    {x y : K} (h : IsConj (i x) (i y)) : IsConj x y := by
  refine isConj_of_irrep (fun X hs hc => ?_)
  obtain ⟨Y, hY⟩ := lift X hs hc
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  rw [← hY.char, FRep.char_comp, FRep.char_comp, ← ha, Y.char_conj]

lemma detect_conj (i : K →* G)
    (closed : ∀ R, IsClosed (Zone (p.comp i) R : Set K))
    (lift : ∀ R (X : FRep ℂ (Zone (p.comp i) R)), X.Simple → X.IsContinuous →
      ∃ Y : FRep ℂ (Zone p R), (Y.comp (into p i R)).Iso X)
    (x y : K) (g : G) (hg : p g = 1) (h : g * i x * g⁻¹ = i y) :
    ∃ a, p (i a) = 1 ∧ a * x * a⁻¹ = y := by
  let R := Subgroup.zpowers (p (i x))
  have hx : p (i x) ∈ R := Subgroup.mem_zpowers _
  have hy : p (i y) ∈ R := by rw [← h, map_mul, map_mul, map_inv, hg]; simpa
  have hz : p g ∈ R := hg.symm ▸ R.one_mem
  have : CompactSpace (Zone (p.comp i) R) := isCompact_iff_compactSpace.mp (closed R).isCompact
  obtain ⟨⟨a, ha⟩, ea⟩ := isConj_iff.mp (isConj_of_lifts _ (lift R)
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (isConj_iff.mpr ⟨⟨g, hz⟩, Subtype.ext h⟩))
  have : a*x*a⁻¹ = y := congrArg Subtype.val ea
  obtain ⟨n, (hn : _ = p (i a))⟩ := ha
  refine ⟨a * x^(-n), by simp [← hn], ?_⟩
  rw [← this]
  group

end Compact

/-! ### Finite-type parity via tensor-square and Hodge–Tate weights. -/

variable {G K : Type} [Group G] [Group K]

abbrev Small {k : Type} [Field k] (X : FRep k G) := (Set.range X.ρ).Finite

section

variable {k : Type} [Field k] {X Y : FRep k G}

lemma ρ_iso {g h : G} (e : Y.Iso X) (he : X.ρ g = X.ρ h) : Y.ρ g = Y.ρ h := by
  obtain ⟨e⟩ := e
  refine LinearMap.ext fun x => e.injective ?_
  exact (e.isIntertwining _ _ g x).trans (by rw [he]; exact (e.isIntertwining _ _ h x).symm)

lemma Small.from_finite {ι : Type} {s : G → ι} (h : (Set.range s).Finite)
    (he : ∀ g g', s g = s g' → Y.ρ g = Y.ρ g') : Small Y := by
  classical
  have := h.fintype
  refine (Set.finite_range (fun i : Set.range s => Y.ρ i.property.choose)).subset ?_
  rintro _ ⟨g, rfl⟩
  let i : Set.range s := ⟨s g, g, rfl⟩
  exact ⟨i, he _ _ i.property.choose_spec⟩

lemma Small.iso (h : Small X) (e : Y.Iso X) : Small Y :=
  .from_finite h (fun _ _ => ρ_iso e)

lemma Small.comp (h : Small X) (i : K →* G) : Small (X.comp i) := by
  exact h.subset (by rintro _ ⟨g, rfl⟩; exact ⟨i g, rfl⟩)

lemma Small.sq (h : Small X) : Small (X.tensor X) :=
  .from_finite h (fun _ _ e => by rw [FRep.ρ_tensor, FRep.ρ_tensor, e])

lemma Small.back {l : Type} [Field l] {σ : k →+* l} (h : Small (X.map σ)) : Small X := by
  let := σ.toAlgebra
  change Small (X.baseChange l) at h
  refine .from_finite h (fun _ _ e => LinearMap.ext fun x => X.injective_toBaseChange l ?_)
  rw [← X.ρ_toBaseChange l, ← X.ρ_toBaseChange l, e]

end

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
variable (ι : QpBar p →+* ℂ) (r : AbsGal F →* G) (X : FRep (QpBar p) (AbsGal F)) (Y : FRep ℂ G)

def Pairing : Prop := (X.map ι).Iso (Y.comp r)

variable {ι r X Y}

lemma Pairing.square (e : Pairing ι r X Y) :
    Pairing ι r (X.tensor X) (Y.tensor Y) := by
  unfold Pairing at *
  rw [FRep.comp_tensor]
  refine (FRep.map_tensor_iso ..).trans ?_
  exact e.tensor e

lemma Pairing.tate (e : Pairing ι r X Y) (n : ℤ) (χ : G →* ℂ)
    (h : ∀ g, χ (r g) = ι (cycloPow F p n g)) :
    Pairing ι r (X.tate n) (Y.twist χ) := by
  rw [Pairing, FRep.comp_twist, show χ.comp r = ι.toMonoidHom.comp (cycloPow F p n)
    from MonoidHom.ext h]
  rw [FRep.tate]
  unfold Pairing at e
  refine (FRep.map_twist_iso ..).trans ?_
  exact e.twist _

variable [NumberField F] [PeriodRings] [GeoAPI]

lemma Pairing.parity (e : Pairing ι r X Y) (h : X.Geometric) (d : 0 < X.dim)
    (k : ℤ) (χ : G →* ℂ) (hχ : ∀ g, χ (r g) = ι (cycloPow F p (-k) g))
    (sm : Small ((Y.tensor Y).twist χ)) :
    ∃ m, k = 2 * m := by
  have e' := e.square.tate _ _ hχ
  unfold Pairing at e'
  have s := ((sm.comp r).iso e').back
  have op := ((h.tensor h).tate _).isContinuous.openKer_of_finite s
  let τ : F →+* QpBar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have ex := h.ht_card τ
  obtain ⟨n, hn⟩ := Multiset.card_pos_iff_exists_mem.mp (ex ▸ d)
  have : n+n+-k ∈ ((X.tensor X).tate (-k)).ht τ := by
    rw [(h.tensor h).ht_tate, h.ht_tensor h]
    exact Multiset.mem_map.mpr ⟨_, Multiset.mem_bind.mpr ⟨_, hn,
      Multiset.mem_map.mpr ⟨_, hn, rfl⟩⟩, rfl⟩
  rw [op.ht_eq] at this
  have := (Multiset.mem_replicate.mp this).2
  exact ⟨n, by omega⟩
