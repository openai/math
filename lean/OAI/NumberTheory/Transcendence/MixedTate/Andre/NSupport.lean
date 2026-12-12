module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NMotivated
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Localization
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Patches
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI

/-! # The support characterization of algebraic classes -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

open TopologicalSpace AlgebraicGeometry.SFT

variable {X : SP} {Z : Closeds X.alg.X} {a : ℕ} {i : ℤ}

abbrev Supported (Z : Closeds X.alg.X) (x : X.H ℚ i) : Prop :=
  pullH ℚ ((X.alg.complImm Z).an qc) i x = 0

def PrimeClasses (X : SP) (a : ℕ) : Set (X.H ℚ (2*a)) :=
  {x | ∃ (p : X.alg.X) (h : Order.coheight p = a), x = X.cycleClass (Cycles.prime p h)}

lemma alg_cycleClass (c : X.alg.Cycles a) : X.cycleClass c ∈ X.algebraic _ :=
  Submodule.subset_span (show X.IsCycleClass _ _ from .mk c)

lemma supported_cycle (c : X.alg.Cycles a) : Supported c.support (X.cycleClass c) := by
  rw [Supported, cycleClass, ← extendH_pullH, pullH_πH, map_zero]

lemma forget_enlarge {R : Type} [Ring R] {W} (h : Z ≤ W) (x : X.alg.suppH qc R Z i) :
    πH R _ _ (enlargeSupp h x) = πH R _ _ x := by
  erw [enlargeSupp, Hom.pullSupp_def, πH_relPullH, id_an, pullH_id]
  rfl

lemma Supported.mono {x : X.H ℚ i} (hx : Supported Z x) {W} (h : Z ≤ W) :
    Supported W x := by
  obtain ⟨x,rfl⟩ := (exact_πH_pullH ℚ _ _ _).mp hx
  rw [← forget_enlarge h, Supported, pullH_πH]

lemma alg_supported {x : X.H ℚ i} (hx : x ∈ X.algebraic _)
    (hi : i = 2*a) : ∃ Z, X.alg.CodimGE a Z ∧ Supported Z x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    change X.IsCycleClass i x at h
    cases h with
    | @mk b c =>
      obtain rfl : a = b := by omega
      exact ⟨_, c.codimGE, supported_cycle c⟩
  | zero => exact ⟨⊥, .bot, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨A,ha,hx⟩ := hx
    obtain ⟨B,hb,hy⟩ := hy
    exact ⟨_, ha.sup hb, by rw [Supported, map_add, hx.mono le_sup_left, hy.mono le_sup_right, zero_add]⟩
  | smul r x _ hx =>
    obtain ⟨A,ha,hx⟩ := hx
    exact ⟨_, ha, by rw [Supported, map_smul, hx, smul_zero]⟩

lemma red_generic {Y : SchFT qbar} {Z : Closeds Y.X} {x : Y.X}
    (h : IsGenericPoint x Z) :
    ∃ y, (Y.redImm Z).hom y = x ∧ IsGenericPoint y Set.univ := by
  rw [← range_redImm Y Z] at h
  obtain ⟨y,rfl⟩ := h.mem
  refine ⟨y,rfl,Set.eq_univ_of_forall (fun z => ?_)⟩
  exact specializes_iff_mem_closure.mp <|
    (Y.redImm Z).hom.isClosedEmbedding.isInducing.specializes_iff.mp (h.specializes ⟨z,rfl⟩)

variable [Analytic.Connectivity] [AnRegular]

lemma paths (Y : SchFT qbar) [ConnectedSpace Y.X] :
    PathConnectedSpace (Y.pt qc) := by
  have : StronglyLocallyContractibleSpace (Y.pt qc) := (Y.bettiRegular qc).slc
  rw [pathConnectedSpace_iff_connectedSpace, Analytic.Connectivity.conn_iff]
  infer_instance

variable [CycleBettiBase] [Purity]

lemma local_span (hz : X.alg.CodimGE a Z) (t : X.alg.CycleTest a Z)
    (v : X.alg.suppH qc ℚ Z (2*a)) :
    ∃ (w : X.alg.suppH qc ℚ Z (2*a)) (r : ℚ), πH ℚ _ _ w ∈ PrimeClasses X a ∧
      t.u.pullSupp le_rfl v = r • t.u.pullSupp le_rfl w := by
  let c : X.alg.Cycles a := Cycles.prime t.x t.coheight
  have hcz : c.support ≤ Z := by simpa [c, Closeds.closure_le] using t.mem
  obtain ⟨y,_,hy⟩ := red_generic t.generic
  have : IrreducibleSpace (t.U.redSub t.W).X := (irreducibleSpace_def _).mpr hy.isIrreducible
  have := paths (t.U.redSub t.W)
  obtain ⟨r,hr⟩ := (t.thom.bijective_smul_theta qc ℚ).surjective (t.u.pullSupp le_rfl v)
  let s := algebraMap qbar ℂ
  refine ⟨relExtendH ℤ ℚ _ _ (c.bettiClass s Z), r, ⟨t.x,t.coheight,?_⟩, ?_⟩
  · rw [relExtendH_eq, ← postH_πH, ← CycleBettiBase.enlarge c s hz hcz le_rfl, forget_enlarge]
    rfl
  · have e : t.u.pullSupp le_rfl (c.bettiClass s Z) = t.thom.theta qc ℤ := by
      rw [c.isBettiClass s hz t]
      simp [c]; rfl
    rw [Hom.pullSupp_def] at e
    conv_rhs =>
      rw [Hom.pullSupp_def, ← relExtendH_relPullH, e, relExtendH_eq, t.thom.relPostH_theta]
    exact hr.symm

lemma prime_span (hz : X.alg.CodimGE a Z) (v : X.alg.suppH qc ℚ Z (2*a)) :
    πH ℚ _ _ v ∈ Submodule.span ℚ (PrimeClasses X a) := by
  induction Z using (wellFounded_lt (α := Closeds X.alg.X)).induction with
  | h Z ih =>
    by_cases ht : Nonempty (X.alg.CycleTest a Z)
    · obtain ⟨t⟩ := ht
      have := t.isOpen
      obtain ⟨w,r,hw,e⟩ := local_span hz t v
      obtain ⟨u,hu⟩ := (t.u.exact_pullSupp rfl (v - r • w)).mp
        (by rw [map_sub, e, map_smul, sub_self])
      rw [← sub_add_cancel v (r • w), ← hu, map_add, forget_enlarge, map_smul]
      exact Submodule.add_mem _
        (ih _ (t.u.away_lt t.gen t.mem) (hz.mono t.u.away_le) u)
        (Submodule.smul_mem _ r (Submodule.subset_span hw))
    · have : v = 0 := ProbeDetect.ext hz (fun p => (ht ⟨p.toCycleTest⟩).elim)
      rw [this, map_zero]
      exact Submodule.zero_mem _

lemma alg_support (x : X.H ℚ (2*a)) :
    x ∈ X.algebraic _ ↔ ∃ Z, X.alg.CodimGE a Z ∧ Supported Z x := by
  refine ⟨fun h => alg_supported h rfl, ?_⟩
  rintro ⟨Z,hz,h⟩
  obtain ⟨v,rfl⟩ := (exact_πH_pullH ℚ _ _ _).mp h
  refine Submodule.span_le.mpr ?_ (prime_span hz v)
  rintro _ ⟨p,hp,rfl⟩
  exact alg_cycleClass _

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
