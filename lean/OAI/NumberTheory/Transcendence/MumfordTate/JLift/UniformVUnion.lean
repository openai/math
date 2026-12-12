module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVRational
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.AlgebraicClosure


noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

open Polynomial

variable {R Ω Γ : Type} [CommRing R] [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    {ρ : R →+* Ω} {v : Valuation Ω Γ} {F E : Subfield Ω}

lemma eval_mem {A : Type} [CommRing A] (i : A →+* Ω) (p : A[X])
    {B : Subring Ω} (h : ∀ n, i (p.coeff n) ∈ B) {x : Ω} (hx : x ∈ B) :
    eval₂ i x p ∈ B := by
  rw [eval₂_eq_sum]
  exact B.sum_mem (fun _ _ => mul_mem (h _) (pow_mem hx _))

lemma etale {A : Type} [CommRing A] (f : A[X]) (hm : f.Monic) :
    ((algebraMap (AdjoinRoot f) (Localization.Away (AdjoinRoot.mk f (derivative f)))).comp
      (AdjoinRoot.of f)).Etale := by
  change (algebraMap _ _).Etale
  rw [RingHom.etale_algebraMap]
  let P : StandardEtalePair A := ⟨f, hm, derivative f, 1, 0, 1, by simp⟩
  exact Algebra.Etale.of_equiv P.equivAwayAdjoinRoot

lemma simple (cap : Capture ρ v F (plus v F)) (hfe : F ≤ E)
    (p : F[X]) (hm : p.Monic) (hir : Irreducible p) (hi : H.IntegralCoeffs v p)
    {x : Ω} (hx : x ∈ plus v E) (hp : aeval x p = 0)
    (hd : v (aeval x (derivative p)) = 1) :
    Capture ρ v E (↑(plus v F) ∪ {x}) := by
  let c (n : ℕ) := (p.coeff n : Ω)
  refine cap.union ?_ (p.support.finite_toSet.image c) ?_
  · rintro _ ⟨n, -, rfl⟩
    exact ⟨(p.coeff n).2, hi n⟩
  intro A ha hb hs
  let i : A →+* F := Subring.inclusion (fun _ h => (hb h).1)
  have inj : Function.Injective i :=
    fun _ _ e => Subtype.ext (congrArg (fun a : F => (a:Ω)) e)
  obtain ⟨f, e⟩ : ∃ f, map i f = p := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro n
    by_cases h : p.coeff n = 0
    · exact ⟨0, (map_zero i).trans h.symm⟩
    exact ⟨⟨c n, hs ⟨n, mem_support_iff.mpr h, rfl⟩⟩, rfl⟩
  have mf : f.Monic := inj.monic_map_iff.mpr (e.symm ▸ hm)
  have eq (q : A[X]) : aeval x (map i q) = eval₂ A.subtype x q := eval₂_map ..
  have hf : eval₂ A.subtype x f = 0 := by rwa [← eq, e]
  let η := AdjoinRoot.lift A.subtype x hf
  have injη : Function.Injective η := by
    rw [injective_iff_map_eq_zero]
    intro b
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [AdjoinRoot.lift_mk, ← eq, AdjoinRoot.mk_eq_zero, ← map_dvd_map i inj mf, e]
    intro hq
    have ep : p = minpoly F x := by
      simpa [hm.leadingCoeff] using minpoly.eq_of_irreducible hir hp
    rw [ep]
    exact minpoly.dvd _ _ hq
  have bd (b) : η b ∈ plus v E := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [AdjoinRoot.lift_mk]
    exact eval_mem _ q (fun _ => plus_mono v hfe (hb (q.coeff _).2)) hx
  have df : v (η (AdjoinRoot.mk f (derivative f))) = 1 := by
    rwa [AdjoinRoot.lift_mk, ← eq, ← derivative_map, e]
  obtain ⟨C, hc, hce, hac, hr, -⟩ := ha.localize (AdjoinRoot.of f) η injη
    (fun _ => AdjoinRoot.lift_of ..) bd _ df (etale f mf)
  exact ⟨C, hc, hce, hac, Set.singleton_subset_iff.mpr
    (hr ⟨AdjoinRoot.root f, AdjoinRoot.lift_root ..⟩)⟩

lemma certified (cap : Capture ρ v F (plus v F)) (hfe : F ≤ E)
    {s : Set Ω} {x : Ω} (hs : s ⊆ plus v E) (xe : x ∈ E)
    (cert : H.Certified v F s x) : Capture ρ v E s := by
  obtain ⟨p, hm, hir, hi, hx, hp, hd, exp⟩ := cert
  obtain ⟨A, ca, hl, hsu⟩ := (simple cap hfe p hm hir hi ⟨xe, hx⟩ hp hd).exists_local
  rw [Set.union_subset_iff, Set.singleton_subset_iff] at hsu
  have val (g : F[X]) (hg : H.IntegralCoeffs v g) : aeval x g ∈ A :=
    eval_mem F.subtype g (fun n => hsu.1 ⟨(g.coeff n).2, hg n⟩) hsu.2
  apply ca.mono
  intro y hy
  obtain ⟨a, g, h, hg, hh, vg, vh, e⟩ := exp y hy
  have ba : v y ≤ 1 := (hs hy).2
  rw [e, map_mul, map_div₀, vg, vh, div_one, mul_one] at ba
  rw [e, div_eq_mul_inv]
  exact mul_mem (hsu.1 ⟨a.2, ba⟩) (mul_mem (val g hg) (hl _ (val h hh) vh))

def Good (ρ : R →+* Ω) (v : Valuation Ω Γ) (F : Subfield Ω) : Prop :=
  IsAlgClosed F ∧ Capture ρ v F (plus v F)

variable [IsAlgClosed Ω] [CharZero Ω] [H.CoordTheorem]

lemma next (h : Good ρ v F) (w : Ω) :
    ∃ E : Subfield Ω, F ≤ E ∧ w ∈ E ∧ Good ρ v E := by
  by_cases hw : w ∈ F
  · exact ⟨_, le_rfl, hw, h⟩
  have := h.1
  let F' := H.adj F w
  let L := algebraicClosure F' Ω
  let E := L.toSubfield
  have le : F' ≤ E := fun z hz => L.algebraMap_mem ⟨z, hz⟩
  have le' := (le_sup_left : F ≤ F').trans le
  refine ⟨E, le', ?_, ?_, ?_⟩
  · exact ((le_sup_right : Subfield.closure {w} ≤ F').trans le)
      (Subfield.subset_closure rfl)
  · exact IsAlgClosure.isAlgClosed (K := L) F'
  intro s hs hf
  obtain ⟨x, t, hx, hxe, hte, c⟩ := H.CoordTheorem.exists_coord v F w hw s hf
    (fun _ hz => mem_algebraicClosure_iff.mp (hs hz).1)
  have le'' : H.adj F x ≤ E := sup_le le' (Subfield.closure_le.mpr
    (Set.singleton_subset_iff.mpr (mem_algebraicClosure_iff.mpr hxe)))
  exact certified (rational h.2 hx) le'' hs (mem_algebraicClosure_iff.mpr hte) c s
    Set.Subset.rfl hf

lemma many (h : Good ρ v F) {s : Set Ω} (hf : s.Finite) :
    ∃ E : Subfield Ω, s ⊆ E ∧ Good ρ v E := by
  induction s, hf using Set.Finite.induction_on with
  | empty => exact ⟨_, Set.empty_subset _, h⟩
  | @insert x s _ _ ih =>
    obtain ⟨L, hs, g⟩ := ih
    obtain ⟨E, le, hx, g'⟩ := next g x
    exact ⟨_, Set.insert_subset hx (hs.trans le), g'⟩

variable {K : Type} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) (i : K →+* Ω)

omit [IsAlgClosed Ω] [CharZero Ω] [H.CoordTheorem] in
lemma start (hb : ∀ x : O, v (i x) ≤ 1) :
    Good (i.comp O.subtype) v i.fieldRange := by
  constructor
  · let e : K ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
      ⟨i.rangeRestrict.injective, i.rangeRestrict_surjective⟩
    exact IsAlgClosed.of_ringEquiv _ _ e
  let j := i.comp O.subtype
  have bd : j.range ≤ plus v i.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, hb x⟩
  obtain ⟨A, ca, hl, ha⟩ := ((charted_base (ρ := j)
    (i.injective.comp Subtype.val_injective)).capture bd).exists_local
  refine ca.mono (fun y hy => ?_)
  obtain ⟨x, rfl⟩ := hy.1
  by_cases h : x ∈ O
  · exact ha ⟨⟨x, h⟩, rfl⟩
  let z : O := ⟨x⁻¹, (O.mem_or_inv_mem x).resolve_left h⟩
  have ne : x ≠ 0 := fun e => h (e.symm ▸ zero_mem O)
  have e : i z = (i x)⁻¹ := map_inv₀ i x
  have val : v (i z) = 1 := (hb z).antisymm (by
    rw [e, map_inv₀, one_le_inv₀ (v.pos_iff.mpr ((_root_.map_ne_zero i).mpr ne))]
    exact hy.2)
  rw [← inv_inv (i x), ← e]
  exact hl _ (ha ⟨z, rfl⟩) val

public theorem union_theorem (W : ValuationSubring Ω)
    (hb : ∀ x : O, i x ∈ W) {s : Set Ω}
    (hs : s ⊆ W) (hf : s.Finite) :
    ∃ A : Subring Ω, Charted (i.comp O.subtype) A ∧ A ≤ W.toSubring ∧ s ⊆ A := by
  obtain ⟨F, hsf, -, cap⟩ := many (start O i
    (fun x => (W.valuation_le_one_iff _).mpr (hb x))) hf
  obtain ⟨A, ha, le, hs⟩ := cap s (fun x hx =>
    ⟨hsf hx, (W.valuation_le_one_iff _).mpr (hs hx)⟩) hf
  exact ⟨A, ha, fun _ hx => (W.valuation_le_one_iff _).mp (le hx).2, hs⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V
