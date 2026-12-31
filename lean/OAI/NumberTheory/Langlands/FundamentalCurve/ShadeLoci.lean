module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowLoci
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Unary closed loci: proof

Two-column method of Theorem fc:stack:closed.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Filter Topology TopologicalSpace

namespace ProofLoci

variable {k W M : Type} [Field k] {P : Pool W} {m : M → Model k P}
variable {G : Ground} {A : Arena G}
variable {B : Stage m} {i : M} {s : Scores A (m i).R}
variable {I : Ideal B.Chart}

theorem rad (hI : B.ClosedPart I) : I.radical = I := by
  rw [← hI 1, Ideal.radical_idem]

/-- Power of each equation expressed in terms of equations in a
second column. -/
theorem column (i : M) (hI : B.ClosedPart I) {x} (hx : x ∈ I) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (g a : ι → B.Chart), (∀ j, g j ∈ I) ∧
      x ^ n = ∑ j, a j * g j ∧
      Scores.Column (m i) (B.read i (x ^ n)) (B.read i ∘ g) (B.read i ∘ a) := by
  obtain ⟨S, hS⟩ := (m i).cover (B.read i x)
  obtain ⟨p, hp⟩ := B.row_avoiding _ (Pool.finite_small S)
  obtain ⟨n, hn⟩ : x ∈ (I.map (B.rowMap p)).radical := by rwa [hI]
  change x ^ n ∈ Ideal.span ((B.rowMap p) '' (I : Set _)) at hn
  obtain ⟨T, hT, hx'⟩ := Submodule.mem_span_finite_of_mem_span hn
  let g : T → B.Chart := Subtype.val
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun B.Chart
    (v := g) (x := x ^ n)).mp (by simpa [g] using hx')
  have eq : x ^ n = ∑ j, a j * g j := ha.symm
  choose y hy he using fun j : T => hT j.prop
  refine ⟨n, T, inferInstance, g, a, ?_, eq, ?_, ?_⟩
  · intro j
    change j.val ∈ I
    rw [← he j, ← hI p]
    exact Ideal.le_radical (Ideal.mem_map_of_mem _ (hy j))
  · obtain ⟨U, hU⟩ := B.common_support y
    refine ⟨S, U.map p.emb, Finset.disjoint_left.mpr ?_, ?_, ?_⟩
    · intro j hj hj'
      obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hj'
      exact hp l hj
    · rw [map_pow]; exact pow_mem hS n
    · intro j
      change B.read i j.val ∈ _
      rw [← he j]
      exact B.valid ((B.mem_word _ _).mp (B.rowMap_mem (hU j) p)).bg i
  · simp only [eq, map_sum, map_mul, Function.comp_apply]

variable [Scores.Play (m i) s] (l : B.Localizes i s)

def sp (l : B.Localizes i s) (p : A.Pt) : B.Chart →ₐ[k] (m i).R :=
  B.tanSections i p (fun x => (l.strict x).strictAt p)

def rk (s : Scores A (m i).R) (x : B.Chart) (p : A.Pt) : ℝ :=
  s.q p 0 (B.read i x)

theorem rk_sp (x : B.Chart) (p) : rk s x p = s.rank (sp l p x) :=
  (s.rank_tan ((l.strict x).strictAt p)).symm

theorem unit_sp (x : B.Chart) (p) : IsUnit (sp l p x) ↔ rk s x p = 1 := by
  rw [rk_sp l]
  exact (s.rank_eq_one).symm


section
variable [(m i).Pencils] [Scores.ColumnTest (m i) s]
variable (d : B.HasDiffuse i s)
include d

/-- Replace x by a pencil y in the same ideal, which witnesses that
the closed set is missed on an open (and cocompact if x is
generic-unit). At a compact point where y fails to witness a miss, x
already vanishes on that cell. -/
theorem replace (hI : B.ClosedPart I) {x} (hx : x ∈ I) :
    ∃ n : ℕ, ∃ y ∈ I,
      (∀ p, 0 < rk s (x ^ n) p → IsUnit (sp l p y)) ∧
      (∀ q, ¬ IsUnit (sp l (A.inc q) y) → x ∈ B.cell i s {q}) := by
  obtain ⟨n, ι, _, g, a, hg, e, c⟩ := column i hI hx
  obtain ⟨y, hy, u⟩ := d.pencil l.strict g
  have sub : Ideal.span (Set.range g) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hg j)
  refine ⟨n, y, sub hy, ?_, ?_⟩
  · intro p hp
    rw [rk_sp l, s.rank_pos] at hp
    apply u p
    by_contra h
    apply hp
    have c' : Scores.Column (m i) (sp l p (x ^ n))
        (fun j => sp l p (g j)) (fun j => sp l p (a j)) := by
      obtain ⟨S, T, hst, hS, hT⟩ := c.disjoint
      exact ⟨⟨S, T, hst, s.tan_word ((l.strict _).strictAt p) hS,
        fun j => s.tan_word ((l.strict _).strictAt p) (hT j)⟩,
        by rw [e]; simp only [map_sum, map_mul]⟩
    exact s.column_zero c' (fun j => s.clear_tan ((l.strict _).strictAt p)) h
  · intro q hq
    obtain ⟨r, hr, h⟩ := s.column_depth c q
      (fun j => ⟨(l.strict _).strictAt _, (l.strict _).strictAt _⟩)
      (fun k => hq (u _ k))
    refine ⟨n, Stage.pass_mem (fun p hp => ?_)⟩
    have : p = q := hp
    subst p
    exact ⟨r, hr, h.mono fun _ k => k fun _ =>
      ⟨(l.strict _).strictAt _, (l.strict _).strictAt _⟩⟩

theorem miss_local (hI : B.ClosedPart I) {p} (hp : B.Misses i s I p) :
    ∃ y ∈ I, ∀ᶠ q in 𝓝 p, IsUnit (sp l q y) := by
  obtain ⟨x, hx, h⟩ := hp
  obtain ⟨n, y, hy, u, -⟩ := replace l d hI hx
  have hp : 0 < rk s (x ^ n) p := by
    rw [(unit_sp l _ _).mp (by rw [map_pow]; exact h.pow n)]
    exact zero_lt_one
  have hc : Continuous (rk s (x ^ n)) := s.continuous_q0 (l.strict _)
  exact ⟨y, hy, (hc.continuousAt.eventually (lt_mem_nhds hp)).mono u⟩

include l

theorem misses (hI : B.ClosedPart I) : IsOpen {p | B.Misses i s I p} :=
  isOpen_iff_mem_nhds.mpr fun _ hp =>
    let ⟨y, hy, h⟩ := miss_local l d hI hp
    h.mono fun _ u => ⟨y, hy, u⟩

variable [s.Compactifies]

theorem miss_tail (hI : B.ClosedPart I) {p} (hp : B.Misses i s I p) :
    ∃ y ∈ I, ∀ᶠ q in cocompact _, IsUnit (sp l q y) := by
  obtain ⟨x, hx, h⟩ := hp
  obtain ⟨n, y, hy, u, -⟩ := replace l d hI hx
  have k := s.tendsto_q0 (l.strict (x ^ n))
  have hr : IsUnit (B.read i (x ^ n)) := by
    rw [map_pow]; exact (s.isUnit_of_tan ((l.strict x).strictAt p) h).pow _
  rw [s.rank_eq_one.mpr hr] at k
  exact ⟨y, hy, (k.eventually (lt_mem_nhds zero_lt_one)).mono u⟩

variable [G.Top]

theorem full (hI : B.ClosedPart I) (h : ∀ p, B.Misses i s I p) : I = ⊤ := by
  obtain ⟨y, hy, u⟩ := miss_tail l d hI (h (Classical.ofNonempty))
  obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp u
  choose z hz v using fun p => miss_local l d hI (h p)
  obtain ⟨S, -, hS⟩ := hK.elim_nhds_subcover
    (fun p => {q | IsUnit (sp l q (z p))}) (fun p _ => v p)
  let g : Option S → B.Chart := fun a => a.elim y (fun p => z p)
  have sub : Ideal.span (Set.range g) ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨(_|p), rfl⟩
    · exact hy
    · exact hz p
  obtain ⟨x, hx, h⟩ := d.pencil l.strict g
  refine Ideal.eq_top_of_isUnit_mem _ (sub hx) (l.isUnit (fun p => h p ?_))
  by_cases hp : p ∈ K
  · obtain ⟨q, hq, u⟩ := Set.mem_iUnion₂.mp (hS hp)
    exact LeftCover.of_unit _ (i := some ⟨q, hq⟩) u
  · exact LeftCover.of_unit _ (i := none) (hK' hp)

end

include l

theorem no_miss {C : Compacts G.Pt} {p} (hp : p ∈ C) :
    ¬ B.Misses i s (B.cell i s C) (A.inc p) := by
  let := s.nontrivial
  rintro ⟨x, ⟨n, hx⟩, hu⟩
  have hd : 0 < s.depth (A.inc p) (B.read i (x ^ n)) := by
    simpa using (l.mem_unaryIdeal.mp hx).lt hp
  have hz : sp l (A.inc p) (x ^ n) = 0 :=
    s.tan_eq_zero (l.rat _) hd
  rw [map_pow] at hz
  exact (hu.pow n).ne_zero hz

theorem point_ne (p) : B.cell i s {p} ≠ ⊤ := by
  intro h
  apply no_miss l (C := {p}) (show p = p from rfl)
  exact ⟨1, by rw [h]; trivial, by simp⟩

variable [G.Top]

theorem outside (C : Compacts G.Pt) {V : Set G.Pt}
    (hV : IsOpen V) (hC : (C : Set G.Pt) ⊆ V) :
    ∃ x ∈ B.cell i s C, ∀ p ∉ A.inc '' V, IsUnit (sp l p x) := by
  obtain ⟨F, U, hF, hU, x, hx⟩ := l.gate_avoid (Pattern.base C C.isCompact) hV hC
  refine ⟨x, Ideal.le_radical (Stage.pass_mem (hx.pass hF)), fun p hp => ?_⟩
  obtain ⟨-, g, e, h₁, h₂⟩ := hx
  have hg : s.StrictAt p ↑g := e ▸ (l.strict x).strictAt p
  change IsUnit (s.tan p _)
  rw [e, ← s.strictAt_inv_iff hg]
  refine ⟨(s.unit g).rat hg.rat, ?_⟩
  by_cases k : A.Wandering p
  · exact h₂ p k
  obtain ⟨q, rfl⟩ := not_not.mp k
  have hq : q ∉ U.carrier := fun h => hp ⟨q, hU h, rfl⟩
  simpa [Pattern.of_notMem hq] using h₁ q

theorem cell_closed (C) : B.ClosedPart (B.cell i s C) := by
  intro p
  unfold Stage.cell
  generalize he : B.unaryIdeal i s _ = J
  have map : J.map (B.rowMap p) = J := by rw [← he, l.rowMap_unaryIdeal]
  calc
    _ = (J.map (B.rowMap p)).radical := by
      refine le_antisymm ?_ (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
      exact (Ideal.radical_mono (Ideal.map_radical_le _)).trans
        (Ideal.radical_idem _).le
    _ = _ := by rw [map]

variable [A.Top]

theorem cell_le {C D} : B.cell i s C ≤ B.cell i s D ↔ D ≤ C := by
  constructor
  · intro h p hp
    by_contra hn
    apply no_miss l hp
    obtain ⟨x, hx, u⟩ := outside l C (V := {p}ᶜ)
      isOpen_compl_singleton (Set.subset_compl_singleton_iff.mpr hn)
    exact ⟨x, h hx, u _ (by rintro ⟨q, hq, e⟩; exact hq (A.inc_injective e))⟩
  · exact fun h => Ideal.radical_mono (B.unaryIdeal_anti i s ⟨h, fun _ => le_rfl⟩)

omit l [G.Top] [A.Top] [Scores.Play (m i) s] in
theorem cell_bot (B : Stage m) : B.cell i s ⊥ = ⊤ := by
  change (B.unaryIdeal i s 0).radical = _
  rw [Stage.unaryIdeal_zero]
  exact top_unique Ideal.le_radical

private def germ (p : G.Pt) := Pattern.base ({p} : Set G.Pt) isCompact_singleton

omit [G.Top] [A.Top] in
theorem germ_open (x : B.Chart) :
    IsOpen {p | x ∈ B.unaryIdeal i s (germ p)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨r, hr, h⟩ := l.mem_unaryIdeal.mp hp p rfl
  filter_upwards [eventually_eventually_nhds.mpr h] with q hq
  apply Stage.pass_mem
  rintro v (e : v = q)
  exact ⟨r, hr, e ▸ hq⟩

theorem union (C) (J : Ideal B.Chart) (hJ : J.IsPrime) :
    B.cell i s C ≤ J ↔ ∃ p ∈ C, B.cell i s {p} ≤ J := by
  classical
  constructor
  · intro h
    by_contra! bad
    have pick (p : G.Pt) (hp : p ∈ C) :
        ∃ x ∈ B.unaryIdeal i s (germ p), x ∉ J := by
      by_contra! hn
      have le : B.unaryIdeal i s (germ p) ≤ J := hn
      exact bad p hp ((Ideal.radical_mono le).trans hJ.radical.le)
    choose! x hx out using pick
    obtain ⟨S, hS, hcov⟩ := C.isCompact.elim_nhds_subcover
      (fun p => {q | x p ∈ B.unaryIdeal i s (germ q)})
      (fun p hp => (germ_open l _).mem_nhds (hx p hp))
    have ne : ∏ p ∈ S, x p ∉ J := J.primeCompl.prod_mem fun p hp => out p (hS p hp)
    apply ne
    apply h
    apply Ideal.le_radical
    apply Stage.pass_mem
    intro p hp
    obtain ⟨q, hq, u⟩ := Set.mem_iUnion₂.mp (hcov hp)
    have t : ∏ r ∈ S, x r ∈ B.unaryIdeal i s (germ p) := by
      rw [← Finset.mul_prod_erase _ _ hq]
      exact Ideal.mul_mem_right _ _ u
    exact l.mem_unaryIdeal.mp t p rfl
  · rintro ⟨p, hp, h⟩
    exact ((cell_le l).mpr (show ({p} : Set G.Pt) ⊆ C from
      Set.singleton_subset_iff.mpr hp)).trans h

variable [(m i).Pencils] [Scores.ColumnTest (m i) s]
variable (d : B.HasDiffuse i s)
include d

omit [G.Top] [A.Top] in
theorem point_le (hI : B.ClosedPart I) (p : G.Pt) :
    I ≤ B.cell i s {p} ↔ ¬ B.Misses i s I (A.inc p) := by
  constructor
  · rintro le ⟨x, hx, h⟩
    exact no_miss l (C := {p}) (show p = p from rfl) ⟨_, le hx, h⟩
  · intro hn x hx
    obtain ⟨_, y, hy, -, k⟩ := replace l d hI hx
    exact k p (fun h => hn ⟨_, hy, h⟩)

theorem apart (hI : B.ClosedPart I) (p : G.Pt) :
    I ⊔ B.cell i s {p} = ⊤ ↔ B.Misses i s I (A.inc p) := by
  constructor
  · intro h
    by_contra hn
    exact point_ne l p (by rwa [sup_eq_right.mpr ((point_le l d hI p).mpr hn)] at h)
  · intro h
    obtain ⟨x, hx, hx'⟩ := miss_local l d hI h
    obtain ⟨U, u, hu, hp⟩ := mem_nhds_iff.mp hx'
    obtain ⟨y, hy, v⟩ := outside l {p} (hu.preimage A.continuous_inc)
      (Set.singleton_subset_iff.mpr hp)
    let g : Bool → B.Chart := fun b => if b then y else x
    have le : Ideal.span (Set.range g) ≤ I ⊔ B.cell i s {p} := by
      apply Ideal.span_le.mpr
      rintro _ ⟨(_|_), rfl⟩
      · exact (show I ≤ _ from le_sup_left) hx
      · exact (show B.cell i s {p} ≤ _ from le_sup_right) hy
    obtain ⟨z, hz, w⟩ := d.pencil l.strict g
    refine Ideal.eq_top_of_isUnit_mem _ (le hz) (l.isUnit fun q => w q ?_)
    by_cases hq : q ∈ U
    · exact LeftCover.of_unit _ (i := false) (u hq)
    · exact LeftCover.of_unit _ (i := true) (v q (by rintro ⟨q, h, rfl⟩; exact hq h))

theorem upper (hI : B.ClosedPart I) (C : Compacts G.Pt) (le : B.cell i s C ≤ I) :
    ∃ D, B.cell i s D = I := by
  let D : Compacts G.Pt :=
    ⟨(C : Set _) ∩ (A.inc ⁻¹' {p | B.Misses i s I p})ᶜ, C.isCompact.inter_right
      ((misses l d hI).preimage A.continuous_inc).isClosed_compl⟩
  refine ⟨D, ?_⟩
  have eq (J : Ideal B.Chart) (hJ : J.IsPrime) : B.cell i s D ≤ J ↔ I ≤ J := by
    rw [union l D J hJ]
    constructor
    · rintro ⟨p, hp, k⟩
      exact ((point_le l d hI p).mpr hp.2).trans k
    · intro h
      obtain ⟨p, hp, k⟩ := (union l C J hJ).mp (le.trans h)
      refine ⟨p, ⟨hp, ?_⟩, k⟩
      intro m
      exact hJ.ne_top (top_unique
        (by rw [← (apart l d hI p).mpr m]; exact sup_le h k))
  rw [← rad hI, ← rad (cell_closed l D), Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
  congr 1
  ext J
  exact and_congr_left fun h => eq J h

variable [s.Compactifies]

theorem invariant (hI : B.ClosedPart I) (hinv : B.TurnInvariant i s I) (hne : I ≠ ⊤) :
    ∃ p, I ≤ B.cell i s {p} := by
  by_contra! h
  have miss (q) : B.Misses i s I (A.inc q) :=
    not_not.mp (mt (point_le l d hI q).mpr (h q))
  apply hne
  apply full l d hI
  intro p
  by_cases hp : p ∈ Set.range A.inc
  · obtain ⟨q, rfl⟩ := hp; exact miss q
  obtain ⟨x, hx, e⟩ := miss_tail l d hI (miss Classical.ofNonempty)
  obtain ⟨K, hK, u⟩ := mem_cocompact.mp e
  obtain ⟨z, hz⟩ := A.escapes hp K hK
  obtain ⟨y, hy, f⟩ := hinv z x hx
  exact ⟨y, hy, (unit_sp l _ _).mpr ((f p).trans ((unit_sp l _ _).mp (u hz)))⟩

theorem loci : B.Loci i s where
  cell_closed := cell_closed l
  cell_le := cell_le l
  cell_bot := cell_bot _
  point_ne := point_ne l
  union := union l
  upper := upper l d
  invariant := invariant l d
  misses := misses l d
  point_le := point_le l d
  disjoint := apart l d

end ProofLoci

/-- Two-column locus criterion. -/
public theorem haveLoci : HaveLoci where
  loci _ _ _ _ _ _ _ l d := ProofLoci.loci l d

attribute [instance] haveLoci
