module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.Degree
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameFil

/-!
# Degree and tier of an input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt Matrix Filter _root_.Topology

section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)

lemma degree_ofFr {ι : Type} [Fintype ι] [DecidableEq ι] (x : Fr p ι) :
    Residual.degree (GeneralLinearGroup.map (Frame.red p K) x) = Fr.deg x := by
  have h := Residual.ord_det (GeneralLinearGroup.map (Frame.red p K) x)
  change ((Frame.red p K).mapMatrix x.val).det.ord = _ at h
  rw [← RingHom.map_det, Laurent.ord_eq_iff] at h
  refine (IsLeast.csInf_eq ⟨h.2, fun i hi ↦ ?_⟩).symm
  exact le_of_not_gt (fun hh => hi (h.1 _ hh))

lemma Coset.redDegree_mk_Fr {E : Type} {n} (x : Gauge n E (FrameC p)) :
    (mk (AinfC p) x).redDegree = ∑ᶠ e, Fr.deg (x e) := by
  rw [redDegree_mk]
  simp only [degree_ofFr]

lemma isInt_iff_frameFil (x : FrameC p) (t : ℝ) :
    Fr.IsInt t x ↔ x ∈ Frame.fil p K (t / Digit.logP p) 0 := by
  rw [Frame.mem_fil]
  constructor
  · rintro ⟨a,h⟩
    rw [Frame.algebraMap_eq] at h
    exact ⟨_, Laurent.fil_of _, h⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨a,rfl⟩ := Laurent.fil_zero_iff.mp ha
    exact ⟨a, by rw [Frame.algebraMap_eq]; exact h⟩

lemma eventually_isInt_iff (x : FrameC p) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Fr.IsInt t x) ↔ (Frame.red p K x).Fil 0 := by
  simp only [isInt_iff_frameFil]
  constructor
  · intro h
    obtain ⟨t,ht,H⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact Frame.red_fil (div_pos ht (Digit.logP_pos p)) H
  · intro h
    obtain ⟨s,hs,H⟩ := Frame.fil_small_of_red h
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (mul_pos hs (Digit.logP_pos p)))] with t ht
    exact Frame.fil_anti ((div_le_iff₀ (Digit.logP_pos p)).mpr ht) le_rfl H

lemma eventually_intM_iff {E : Type} [Finite E] {n} (x : Gauge n E (FrameC p)) (m : ℕ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, Fr.IntM t (p ^ m • (x i).val)) ↔
      (Gauge.matrix (Gauge.map (Frame.red p K) x)).Fil (-m) := by
  simp only [Fr.IntM, eventually_all, Matrix.smul_apply,
    eventually_isInt_iff, nsmul_eq_mul, map_mul, map_pow, map_natCast, Nat.cast_pow,
    ← Laurent.pz_natCast, Laurent.fil_pz_mul, zero_sub]
  rfl

end

namespace FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

lemma Plate.Clear.mono_depth {a s} {X : l.Plate a s} {n r t}
    (h : X.Clear n t) (hr : r ≤ t) : X.Clear n r := by
  intro i
  have move {x : Matrix (Fin S.n) (Fin S.n) (FrameC p)} (hx : Fr.IntM t x) :
      Fr.IntM r x := by
    simp only [Fr.IntM, isInt_iff_frameFil] at hx ⊢
    intro j k
    exact Frame.fil_anti (div_le_div_of_nonneg_right hr (Digit.logP_pos _).le) le_rfl (hx j k)
  exact ⟨move (h i).1, move (h i).2⟩

lemma Plate.thick_iff_eventually {a s} (X : l.Plate a s) (n) :
    X.Thick n ↔ ∀ᶠ t in 𝓝[>] (0 : ℝ), X.Clear n t := by
  constructor
  · rintro ⟨r,hr,h⟩
    exact eventually_nhdsWithin_of_eventually_nhds ((ge_mem_nhds hr).mono fun _ ↦ h.mono_depth)
  · exact fun h => (eventually_mem_nhdsWithin.and h).exists

lemma Plate.thick_iff {a s} (X : l.Plate a s) (n) :
    X.Thick n ↔ (Coset.mk (AinfC p) (X.vertex (Fin.last _))).Bounded n := by
  rw [thick_iff_eventually, Coset.bounded_mk, Gauge.Bounded, ← map_inv,
    ← eventually_intM_iff, ← eventually_intM_iff, ← eventually_and]
  simp only [Clear, forall_and, Pi.inv_apply]

lemma Plate.Thick.mono {a s} {X : l.Plate a s} {n n'} (h : X.Thick n) (hle : n ≤ n') :
    X.Thick n' :=
  (X.thick_iff _).mpr (((X.thick_iff _).mp h).weaken (by exact_mod_cast hle))

lemma Plate.exists_thick {a s} (X : l.Plate a s) : ∃ n, X.Thick n := by
  obtain ⟨m,h⟩ := (Coset.mk (AinfC p) (X.vertex (Fin.last _))).exists_bounded
  exact ⟨m.toNat, (X.thick_iff _).mpr (h.weaken (by omega))⟩

lemma vertexDeg_eq (x : S.Rows (FrameC p)) :
    vertexDeg x = (Coset.mk (AinfC p) x).redDegree := by
  let := Fintype.ofFinite S.Emb
  rw [Coset.redDegree_mk_Fr, finsum_eq_sum_of_fintype]
  exact S.idxEmb.sum_comp (fun e ↦ Fr.deg (x e))

namespace Quake

variable {q : l.Quake} {s} {X : l.Plate q.shape s} {x : q.String s}

lemma Presents.degree (h : q.Presents X x) : X.degree = x.redDegree := by
  rw [Plate.degree, vertexDeg_eq, h.vertex]; rfl

lemma Presents.thick_iff (h : q.Presents X x) (n) : X.Thick n ↔ x.Bounded n := by
  rw [Plate.thick_iff, h.vertex]; rfl

lemma Site.plate_degree (x : q.Site s) : x.plate.degree = x.string.redDegree :=
  (q.presents_plate _ _).degree

lemma Site.plate_thick (x : q.Site s) (n) : x.plate.Thick n ↔ x.string.Bounded n :=
  (q.presents_plate _ _).thick_iff _

end Quake
end FieldSetup.Scope
end OAI.NumberTheory.Langlands.LatticeModifications
