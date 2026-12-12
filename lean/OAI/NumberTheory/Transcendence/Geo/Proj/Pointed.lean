module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
public import OAI.NumberTheory.Transcendence.Geo.Proj.Perturb
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Pointed Bertini

Interpolating transverse jets at finitely many rational points by a single
transverse slice. Includes finding an ample slice passing through such
points on a projective variety.
-/

public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory Limits Filter IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

variable {X : Scheme.{0}} {K : Type} [Field K] {f : X ⟶ Sp K}
  {ι τ κ : Type} {D : τ → X.IdealSheafData} {L : X.Line}

private theorem open_sep {s : ι → X.Raw} (hs : ∀ i, L.Reg (s i)) {v : Set X}
    (h : ∀ x ∈ v, f.JetSeparatesAt x s)
    (hn : ∀ x ∉ v, ∀ i, s i x ∈ maximalIdeal _) : IsOpen v := by
  suffices v = ↑(⨆ i, X.unitOpen (s i)) from this.symm ▸ TopologicalSpace.Opens.isOpen _
  ext x
  rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
  simp only [(hs _).mem_unitOpen]
  exact ⟨fun hx => (h x hx).exists_isUnit, fun ⟨i, hi⟩ => by_contra fun hx => hn x hx i hi⟩

theorem SNC.bertini_fixed [Fintype ι] [QuasiCompact f]
    (h : f.SNC D) {b : X.Raw} (hb : L.Reg b)
    {s : ι → X.Raw} (hs : ∀ i, L.Reg (s i)) {B : Set X}
    (hj : ∀ x ∉ B, f.JetSeparatesAt x s)
    (hn : ∀ x ∈ B, ∀ i, s i x ∈ maximalIdeal _ ^ 2)
    (ha : ∀ x ∈ B, f.SliceAt x D (b x)) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        f.SNC (Option.elim · I D) := by
  have := h.smooth
  have := h.finite
  have ho : IsOpen Bᶜ := open_sep hs hj fun x hx i =>
    Ideal.pow_le_self (by decide : 2 ≠ 0) (hn x (not_not.mp hx) i)
  filter_upwards [bertiniOn ho (fun x _ => h.sncAt x) hb hs hj] with c hc
  obtain ⟨I, hI, e⟩ := hc
  have fg := fg_line (hb.add (f.reg_sum_spCoord hs c)) hI
  refine ⟨I, hI, snc_iff.mpr fun x => ?_⟩
  by_cases hx : x ∈ B
  · refine (h.sncAt x).option (fg.fgAt x) (hI x) ((ha x hx).congr ?_)
    rw [Pi.add_apply, sub_add_cancel_left, Finset.sum_apply]
    exact neg_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hn x hx i))
  · exact e x hx

variable [Infinite K] [Fintype κ] {x : κ → X.pt K}

open MvPolynomial hiding X

/-- Bertini with prescribed jets, in a projective embedding.
The slice is cut out by a homogeneous polynomial of degree n
provided the total of the jet orders is < n. Also allows avoiding a
finite set of points (not assumed rational). -/
theorem SNC.bertini_poly [QuasiCompact f] (h : f.SNC D)
    [Finite ι] {g : X ⟶ PSpace ι} [Mono (prod.lift f g)]
    {s : ι → X.Raw} (hs : PSpace.HasCoords g s)
    (hx : ∀ i, f.pt (x i) = Sp.pt (.id K)) (hinj : Function.Injective x)
    {u : ∀ i, X.Os (x i).support} (hu : ∀ i, f.SliceAt (x i).support D (u i))
    {m : κ → ℕ} (hm : ∀ i, 2 ≤ m i) {n : ℕ} (hn : ∑ i, m i < n)
    {A : Set X} (hA : A.Finite) (hd : ∀ i, (x i).support ∉ A) :
    ∃ (I : X.IdealSheafData) (p : MvPolynomial ι K),
      f.SNC (Option.elim · I D) ∧ p.IsHomogeneous n ∧
      (∀ z, I.stalk z = Ideal.span {f.polyRaw s p z}) ∧
      (∀ i, u i - f.polyRaw s p (x i).support ∈ maximalIdeal _ ^ m i) ∧
      (∀ z ∈ A, z ∉ I.support) := by
  obtain ⟨b, hb, hb'⟩ := hs.jets f hx hinj (hn.le.trans (Nat.le_succ _)) u
  obtain ⟨σ, t, _, ht, ht', hj⟩ := hs.perturb f hx hn
  let := Fintype.ofFinite σ
  have hf := h.bertini_fixed (B := Set.range fun i => (x i).support)
    (f.reg_polyRaw hb hs.generates.reg) (fun j => f.reg_polyRaw (ht j) hs.generates.reg)
    (fun z hz => hj z (fun i e => hz ⟨i, e.symm⟩))
    (by rintro _ ⟨i, rfl⟩ j; exact Ideal.pow_le_pow_right (hm i) (ht' i j))
    (by rintro _ ⟨i, rfl⟩; exact (hu i).congr (Ideal.pow_le_pow_right (hm i) (hb' i)))
  have ha := (eventually_all_finite hA).mpr fun z hz =>
    f.eventually_isUnit_sum (f.polyRaw s b) (hj z (fun i e => hd i (e ▸ hz))).exists_isUnit
  obtain ⟨c, ⟨I, hI, e⟩, hc⟩ := (hf.and ha).exists
  refine ⟨I, b + ∑ j, t j * C (c j), e,
    hb.add (IsHomogeneous.sum _ _ _ fun j _ => (ht j).mul (isHomogeneous_C ..)),
    ?_, fun i => ?_, fun z hz => ?_⟩
  · simpa [mul_comm] using hI
  · rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply, ← sub_sub]
    refine sub_mem (hb' i) (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (ht' i j)
  · rw [mem_support_iff_stalk_ne_top, not_ne_iff, hI, Ideal.span_singleton_eq_top]
    exact hc z hz

theorem SNC.bertini_jets [QuasiCompact f] (h : f.SNC D) (hL : L.IsVeryAmple f)
    (hx : ∀ i, f.pt (x i) = Sp.pt (.id K)) (hinj : Function.Injective x)
    {u : ∀ i, X.Os (x i).support} (hu : ∀ i, f.SliceAt (x i).support D (u i))
    {m : κ → ℕ} (hm : ∀ i, 2 ≤ m i) {n : ℕ} (hn : ∑ i, m i < n)
    {A : Set X} (hA : A.Finite) (hd : ∀ i, (x i).support ∉ A) :
    ∃ (I : X.IdealSheafData) (s : X.Raw),
      f.SNC (Option.elim · I D) ∧ (L ^ n).Reg s ∧
      (∀ z, I.stalk z = Ideal.span {s z}) ∧
      (∀ i, u i - s (x i).support ∈ maximalIdeal _ ^ m i) ∧
      (∀ z ∈ A, z ∉ I.support) := by
  obtain ⟨_, _, _, hg, _⟩ := LineBundle.isVeryAmple_iff.mp hL
  obtain ⟨I, p, e, hp, h'⟩ := h.bertini_poly hg.hasCoords hx hinj hu hm hn hA hd
  exact ⟨I, _, e, f.reg_polyRaw hp hg.reg, h'⟩

theorem SNC.bertini_pointed [IsProjective f] (h : f.SNC D)
    {B : Set (X.pt K)} (hB : B.Finite)
    (hx : ∀ p ∈ B, f.pt p = Sp.pt (.id K))
    (hd : ∀ p ∈ B, Nat.card (active p.support D) < f.rdim p.support) :
    ∃ I : X.IdealSheafData, f.SNC (Option.elim · I D) ∧
      (∀ p ∈ B, p.support ∈ I.support) ∧ IsAffineOpen I.support.compl := by
  have := IsProjective.isProper f
  have := QuasiCompact.compactSpace_of_compactSpace f
  let := hB.fintype
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple f
  choose u hu hu' using fun i : B => (h.sncAt _).exists_sliceAt i.val
    (by rw [hx _ i.property, Sp.toRingHom_pt]) (hd _ i.property)
  obtain ⟨I, s, e, hs, hI, hj, -⟩ := h.bertini_jets hL
    (fun i => hx _ i.property) Subtype.val_injective hu' (fun _ => le_refl 2) (Nat.lt_succ_self _)
    Set.finite_empty (fun _ => Set.notMem_empty _)
  have supp (z) : z ∉ I.support ↔ IsUnit (s z) := by
    rw [mem_support_iff_stalk_ne_top, not_ne_iff, hI, Ideal.span_singleton_eq_top]
  have e' : I.support.compl = X.unitOpen s := SetLike.ext fun z =>
    (supp z).trans hs.mem_unitOpen.symm
  refine ⟨I, e, fun p hp => ?_, e'.symm ▸
    (hL.isAmple.pow (Nat.zero_lt_succ _)).isAffineOpen f hs⟩
  let i : B := ⟨p, hp⟩
  have hi : u i ∈ maximalIdeal _ := fun h => (h.map p.evalOs).ne_zero (hu i)
  have hv : s i.val.support ∈ maximalIdeal _ := by
    rw [← sub_sub_cancel (u i) (s i.val.support)]
    exact sub_mem hi (Ideal.pow_le_self (by decide : 2 ≠ 0) (hj i))
  exact by_contra fun hn => hv ((supp _).mp hn)

end AlgebraicGeometry.Scheme.Hom
