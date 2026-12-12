module

public import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Height comparisons for linear systems, and finiteness

Compare a Weil height with the ordinary absolute logarithmic projective
height of the values of a finite family of sections (upper bound for the
latter off base locus; equality up to bounded error in the basepoint-free
case). Use to control values of regular functions on a principal open,
by clearing denominators. Deduce our bigness bound and Northcott.
-/

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

public section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {L : X.Line} {h : X → ℝ}
variable (S : CenterSpec) {ι : Type} [Finite ι] {s : ι → X.Raw}

namespace IsWeil

include S

lemma projective_le (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hs : ∀ j, L.Reg (s j)) :
    ∃ B : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      (fun j => x.eval (s j)) ≠ 0 →
        projectiveHeight (fun j => x.eval (s j)) ≤ h x.support + B := by
  obtain ⟨m, C, hm⟩ := hh
  choose D hD using fun j => m.uniform_upper S π (hs j)
  obtain ⟨E, hE⟩ := (Set.finite_range D).bddAbove
  refine ⟨C + ∑ᶠ b, E b, ?_⟩
  intro F _ _ x hn
  let t := fun j => x.eval (s j)
  have ht := Set.finite_range t
  have : Nonempty ι := (Function.ne_iff.mp hn).nonempty
  have loc (v : Place F) :
      Real.log (v.abvMax t) - m.price x v ≤ E v.base := by
    obtain ⟨j, hj⟩ := v.exists_eq_abvMax ht
    rw [← hj]
    refine (hD j x v ?_).trans (hE (Set.mem_range_self j) v.base)
    exact v.abv.pos_iff.mp (hj.symm ▸ v.abvMax_pos ht hn)
  have glob := E.weighted_sub_le (Place.hasFiniteSupport_log_abvMax ht) (m.finite_price x) loc
  unfold Place.abvMax at glob
  rw [← Place.logHeight_eq t ht, ← projectiveHeight_eq ht, ← HeightMetric.height] at glob
  change projectiveHeight t ≤ _
  linarith only [glob, (abs_le.mp (hm x)).1]

/-- Agreement with projective height up to a bounded error. -/
lemma projective (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hs : L.Generates s) :
    ∃ B : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |h x.support - projectiveHeight (fun j => x.eval (s j))| ≤ B := by
  obtain ⟨A, hA⟩ := hh.projective_le S π hs.reg
  obtain ⟨m, C, hm⟩ := hh
  obtain ⟨D, hD⟩ := S.uniform π
    (fun x v b => m.price x v - Real.log (v.abvMax (fun j => x.eval (s j))) ≤ b)
    (fun _ _ _ _ le h => le_trans h le) (by
      intro I u F _ _ x v c hc
      obtain ⟨j, hj⟩ := hs.exists_isUnit c
      obtain ⟨E, hE⟩ := m.frame hc (hs.reg j c) hj
      refine ⟨E, ?_⟩
      filter_upwards [hE, hc.eventually_ne (hs.reg j c) hj] with i hi hn
      exact (sub_le_sub_left (Real.log_le_log ((v i).abv.pos hn)
        ((v i).le_abvMax (Set.finite_range fun k => (x i).eval (s k)) j)) _).trans (abs_le.mp hi).2)
  refine ⟨max A (C + ∑ᶠ b, D b), fun x => ?_⟩
  let t := fun j => x.eval (s j)
  have ht := Set.finite_range t
  have glob := D.weighted_sub_le (m.finite_price x) (Place.hasFiniteSupport_log_abvMax ht) (hD x)
  unfold Place.abvMax at glob
  rw [← Place.logHeight_eq t ht, ← projectiveHeight_eq ht, ← HeightMetric.height] at glob
  refine abs_le.mpr ⟨neg_le.mp (le_max_of_le_left ?_), le_max_of_le_right ?_⟩
  · rw [neg_sub, sub_le_iff_le_add']
    obtain ⟨j, hj⟩ := hs.exists_isUnit x.support
    exact hA x (Function.ne_iff.mpr ⟨j, (hj.map x.evalOs).ne_zero⟩)
  · change _ - projectiveHeight t ≤ _
    simpa only [sub_add_sub_cancel] using add_le_add (abs_le.mp (hm x)).2 glob

lemma eval_unitOpen (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p r : X.Raw} (hp : L.Reg p) (hr : X.RegOn (X.unitOpen p) r) :
    ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∈ X.unitOpen p → height (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, hn, w, hw, he, _⟩ :=
    ((eventually_gt_atTop 0).and (hp.eventually_extend_func hr)).exists
  let g (i : Option Unit) := Option.elim i (p^n) (fun _ => w)
  have hg : ∀ i, (L^n).Reg (g i) := by
    rintro (_ | _)
    · exact hp.pow n
    · exact hw
  obtain ⟨C, hC⟩ := (hh.pow n).projective_le S π hg
  refine ⟨n, hn, C, ?_⟩
  intro F _ _ x hx
  let a := x.eval (p^n)
  have ha : a ≠ 0 := by
    unfold a
    rw [map_pow]
    exact pow_ne_zero _ ((hp.mem_unitOpen.mp hx).map x.evalOs).ne_zero
  let y (i : Option Unit) := Option.elim i (1 : F) (fun _ => x.eval r)
  have e : (fun i => x.eval (g i)) = fun i => a * y i := by
    funext i
    cases i with
    | none => exact (mul_one _).symm
    | some =>
      change x.eval w = x.eval (p^n) * x.eval r
      rw [← map_mul]
      exact x.eval_congr (he _ hx)
  change projectiveHeight y ≤ _
  rw [← projectiveHeight_mul (Set.finite_range _) ha, ← e]
  exact hC x (Function.ne_iff.mpr ⟨none, ha⟩)

lemma eval_big [IsIntegral X] (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hL : Big L) {r : X.Raw} (hr : X.RegAt (genericPoint X) r) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∉ Z → height (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨U, hU, hr⟩ := hr.exists_regOn
  obtain ⟨m, hm, p, hp, hne, _, hle⟩ := hL.exists_unitOpen_le hU
  obtain ⟨n, hn, C, hC⟩ := (hh.pow m).eval_unitOpen S π hp (hr.mono hle)
  refine ⟨_, (X.unitOpen p).isOpen.isClosed_compl, ?_, n*m, Nat.mul_pos hn hm, C, fun x hx => ?_⟩
  · intro he
    exact he.ge (Set.mem_univ _) hne
  · rw [Nat.cast_mul, mul_assoc]
    exact hC x (not_not.mp hx)

variable {F : Type} [Field F] [NumberField F]

omit S in
private lemma finite_height (C : ℝ) : {a : F | height a ≤ C}.Finite := by
  refine (NumberField.finite_setOfPred_logHeight₁_le F (C * Module.finrank ℚ F)).subset ?_
  intro a (ha : height a ≤ C)
  rw [height_eq] at ha
  exact (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mp ha

lemma northcott_on (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p : X.Raw} (hp : L.Reg p) (ha : IsAffineOpen (X.unitOpen p)) (C : ℝ) :
    {x : X.pt F | x.support ∈ X.unitOpen p ∧ h x.support ≤ C}.Finite := by
  obtain ⟨c, he⟩ := AChart.exists_chart π ha
  have hr (i : c.I) : X.RegOn (X.unitOpen p) (c.z i) := he ▸ c.reg i
  choose n hn B hB using fun i => hh.eval_unitOpen S π hp (hr i)
  let read (x : X.pt F) := ((π.pt x).toRingHom, c.ev x)
  refine Set.Finite.of_finite_image (f := read) ?_ ?_
  · refine (Set.finite_univ.prod
      (Set.Finite.pi' (fun i => finite_height (n i * C + B i)))).subset ?_
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨Set.mem_univ _, fun i => (hB i x hx).trans (by gcongr)⟩
  · rintro x ⟨hx, _⟩ y ⟨hy, _⟩ e
    refine c.pt_ext (by rwa [he]) (by rwa [he]) ?_ (congrArg Prod.snd e)
    simpa [read] using congrArg (fun a => Sp.pt a.1) e

lemma northcott (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (ha : L.IsAmple) (C : ℝ) :
    {x : X.pt F | h x.support ≤ C}.Finite := by
  obtain ⟨n, _, J, _, p, hp, ha⟩ := ha.exists_generates
  refine (Set.finite_iUnion fun i : J =>
    (hh.pow n).northcott_on S π (hp.reg i) (ha i) (n*C)).subset ?_
  intro x (hx : h _ ≤ C)
  obtain ⟨i, hi⟩ := hp.exists_isUnit x.support
  exact Set.mem_iUnion.mpr ⟨i, (hp.reg i).mem_unitOpen.mpr hi,
    mul_le_mul_of_nonneg_left hx (by positivity)⟩

end IsWeil

end OAI.NumberTheory.Vojta.Geometry
