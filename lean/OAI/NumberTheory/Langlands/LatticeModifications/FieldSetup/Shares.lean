module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple

/-!
# A safe edge lemma

For each rigging we have a diagonal multiplier. Factoring the source multiplier
as the target one times ratio Z we can fit a pair by using the right-action
dynamics of Z on labels. Indeed the ledger has its apartment condition to
ensure diagonal commutation (we allow one omitted place where Z must be
trivial); we can additionally adjust away any archimedean offsets in the fit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Tori MGL Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {J : Type} {I : Type*} {p q : Nat.Primes} {l : S.Scope p} {m : S.Scope q}

/-- Omitted place available for apt fitting with a given ratio. -/
def FreeAt (S : FieldSetup F) (B : Finset Nat.Primes) (Z : Fin S.n → Idele F) : Prop :=
  ∃ v, (∀ w : FinPlace F, w.toPlace = v → w.p ∈ B) ∧ eval v (diag Z) = 1

theorem Writable.offset {B} {h} (hh : S.Writable B h) (g : Offset S.n F) :
    S.Writable B (h * Offset.adel g) := by
  intro w hw
  rw [map_mul, show eval w.toPlace (Offset.adel g) = 1 from rfl,mul_one]
  exact hh w hw

namespace Scope

/-- Label dynamics moving across an edge have compact control, up to noise. -/
def Safe (m : S.Scope q) (u : Filter I) (Z : I → Fin S.n → Idele F) : Prop :=
  ∀ K, IsCompact K → ∃ C, IsCompact C ∧
    ∀ᶠ i in u, ∀ d ∈ K, ∃ v, (diag (Z i))⁻¹ • m.view d (1,1,v) ∈ C

variable (m)

lemma viewArch (d) (g : Offset S.n F) :
    m.view d (g,1,1) = (Offset.adel g)⁻¹ • d := by
  change (1:S.Ink)⁻¹ • ((insertPrime (m.localize 1))⁻¹ • ((Offset.adel g)⁻¹ • d)) = _
  rw [map_one,map_one,inv_one,one_smul,one_smul]

lemma safe_bounded {u : Filter I} {Z} (C : Set S.Ink) (hC : IsCompact C)
    (he : ∀ᶠ i in u, diag (Z i) ∈ C) : m.Safe u Z := by
  intro K hK
  refine ⟨_, (hC.prod hK).image (f:=fun x => x.1⁻¹ • x.2) (by fun_prop), ?_⟩
  filter_upwards [he] with i hi d hd
  refine ⟨1,⟨_,_⟩,⟨hi,hd⟩,?_⟩
  simp [m.viewArch]

end Scope

namespace Maple

variable (M : S.Maple J) {B : Finset Nat.Primes} {s : l.Rigging J I} {t : m.Rigging J I}

lemma label_offset (t : m.Rigging J I) (i h g) :
    t.label M i (h * Offset.adel g) = (Offset.adel g)⁻¹ • t.label M i h := by
  rw [Scope.Rigging.label,← mul_assoc,toAuto_mul]
  rfl

variable [Fit]

/-- Omission allows a dense image that commutes with ratio. -/
theorem fit {Z : Fin S.n → Idele F} {i : I}
    (hz : S.FreeAt B Z) (he : s.multiplier M i = Z * t.multiplier M i)
    (d : AutoSpace S.n F) {U} (hd : U ∈ 𝓝 d) :
    ∃ h, S.Writable B h ∧ t.label M i h ∈ U ∧
      s.label M i h = (diag Z)⁻¹ • t.label M i h := by
  obtain ⟨v,hv,hZ⟩ := hz
  obtain ⟨x,rfl⟩ := toAuto_surjective d
  obtain ⟨_,hx,_,⟨γ,rfl⟩,g,hg,rfl⟩ :=
    mem_closure_iff_nhds.mp (Fit.dense _ (Set.singleton_nonempty v) x) (toAuto ⁻¹' U)
      (continuous_toAuto.tendsto _ hd)
  change toAuto (rat γ * g) ∈ U at hx
  rw [toAuto_rat_mul] at hx
  refine ⟨(diag (t.multiplier M i))⁻¹ * g, ?_, ?_, ?_⟩
  · intro w hw
    rw [map_mul,map_inv,eval_diag]
    exact diag.range.mul_mem (diag.range.inv_mem ⟨_,rfl⟩)
      (hg _ (fun e => hw (hv _ e)))
  · rwa [Scope.Rigging.label,mul_inv_cancel_left]
  · rw [Scope.Rigging.label,Scope.Rigging.label,he,map_mul,mul_assoc,mul_inv_cancel_left,
      ← toAuto_mul]
    congr 1
    apply ext_eval
    intro w; rw [map_mul,map_mul]
    by_cases e : w = v
    · subst w; rw [hZ,one_mul,mul_one]
    obtain ⟨a,ha⟩ := hg w e
    rw [← ha, eval_diag, ← map_mul, ← map_mul,mul_comm]


theorem shares_of_safe
    (ok : letI := m.action; m.geometry.OK) {u : Filter I}
    {Z} (safe : m.Safe u Z)
    (free : ∀ᶠ i in u, S.FreeAt B (Z i))
    (rel : ∀ᶠ i in u, s.multiplier M i = Z i * t.multiplier M i) :
    M.Shares B u s t := by
  intro K hK
  let := m.action
  obtain ⟨C,hC,eC⟩ := safe K hK
  obtain ⟨L,hL,hCL⟩ := exists_compact_superset hC
  refine ⟨L,hL,?_⟩
  filter_upwards [eC,free,rel] with i he hf hr d hd U hU
  obtain ⟨v,hv⟩ := he d hd
  let good : Set m.Window := {x | x.2.1 ∈ U ∧
    Offset.adel x.1 • ((diag (Z i))⁻¹ • m.view d x) ∈ L}
  have hn : good ∈ 𝓝 (1,1,v) := by
    have hc : Continuous (m.view d) :=
      ok.continuous.comp (f := fun x => (d,x)) (continuous_const.prodMk continuous_id)
    have cl : Continuous (fun x : m.Window =>
        Offset.adel x.1 • ((diag (Z i))⁻¹ • m.view d x)) := by fun_prop
    refine inter_mem (((continuous_snd (X:=Offset S.n F)).fst).tendsto (1,1,v) hU :
      (fun x : m.Window => x.2.1) ⁻¹' U ∈ 𝓝 (1,1,v)) ?_
    exact cl.tendsto (1,1,v) (mem_interior_iff_mem_nhds.mp (by simpa using hCL hv))

  obtain ⟨h,hh,⟨⟨g,j,n⟩,⟨hj,hL'⟩,e⟩,h'⟩ :=
    M.fit hf hr (m.view d (1,1,v)) ((ok.openMap d).image_mem_nhds hn)
  refine ⟨h * Offset.adel g⁻¹,hh.offset _, ?_, j,hj,n,?_⟩
  · rw [label_offset,h',map_inv,inv_inv,← e]
    exact hL'
  · rw [label_offset,← e,← m.viewArch]
    simpa using ok.act d (g,j,n) (g⁻¹,1,1)
