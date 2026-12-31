module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Zenith

/-!
# One plan's wings

A wing is a mesh/chart with tags on slots and an orbit name on each piece.
Here the tag is projection to the scale field, respecting inertia, so the orbit
name can be chosen consistently.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real

open GField Incidence Restr

variable {K : GField} {b : Base} {t : ℕ} {H M : ℝ} {v : FinPlace K}
variable {s : FieldAt b} {P : Plan s} {z : Zenith b v}

structure Scope (v : FinPlace K) (P : Plan s) (t : ℕ) (H M : ℝ) : Prop where
  z : Zenith b v
  scale : Scale b t H M
  valid : P.Valid D t
  field : s.Valid t
  le : s.K ≤ K
  below : v.below le = s.v

lemma pieceOf_surj (m : Chart v.phaseData) :
    Function.Surjective (m.Q.pieceOf v.phaseData) := by
  rintro ⟨i, r, hr⟩
  obtain ⟨g, hg⟩ := PhaseData.mem_rows.mp hr
  obtain ⟨hmem, rfl⟩ := PhaseData.mem_fiber.mp hg
  exact ⟨(i, ⟨g, hmem⟩), rfl⟩

namespace Scope

variable (p : Scope v P t H M)

open Classical

def entry (h : P.High) : Entry b t where
  S := P.set h
  pick := ⟨(p.valid.selector h).1,
    fun hx hy he => ((p.valid.selector h).2 _ hy _ hx he).symm⟩
  j := P.j h
  lower := by
    by_cases late : P.Late h
    · exact le_trans (by omega) (p.valid.late_side h late).1
    · exact (p.valid.critical_side h late).1.ge
  upper := by
    by_cases late : P.Late h
    · exact (p.valid.late_side h late).2
    · exact (p.valid.critical_side h late).1.le.trans p.scale.critical_le
  n := if P.Late h then cuts b else p.scale.dial.mesh
  many := by
    split
    · exact le_rfl
    · rw [← Nat.cast_le (α := ℝ), p.scale.dial.mesh_cast, p.scale.r]
      exact p.scale.cuts_le.trans (le_self_pow₀ p.scale.r_one (by decide))
  few := by
    split
    · exact p.scale.cuts_le.trans (le_self_pow₀ p.scale.r_one (by decide))
    · rw [p.scale.dial.mesh_cast, p.scale.r]

lemma critical_n {h} (early : ¬ P.Late h) : (p.entry h).n = p.scale.dial.mesh :=
  ite_eq_right early

lemma late_n {h} (late : P.Late h) : (p.entry h).n = cuts b := ite_eq_left late

def tag (h) (i : (p.z.chart (p.entry h)).Slot) : P.H h :=
  ⟨res p.le i.2.1, by
    rw [FieldAt.res, res_res]
    exact (p.z.mem (p.entry h)).mp i.2.property⟩

def wing (h : P.High) : Wing v.phaseData P.board h where
  chart := p.z.chart (p.entry h)
  tag := p.tag h
  orbit k := P.orb h (p.tag h ((pieceOf_surj _ k).choose))
  tag_ok i := by
    let m := p.z.chart (p.entry h)
    let cut := m.Q.pieceOf v.phaseData
    let j := (pieceOf_surj m (cut i)).choose
    have eq : cut j = cut i := (pieceOf_surj m (cut i)).choose_spec
    have row : v.row j.2.1 = v.row i.2.1 := congrArg (fun a => a.2.val) eq
    change P.orb h _ = P.orb h (p.tag h j)
    apply p.valid.orbit
    rw [← p.below]
    simpa only [tag, map_mul, map_inv] using
      v.res_inertia p.le (v.row_eq.mp row)

end Scope

private lemma cell_shift {G : Type} {n n' : ℕ} (hn : n = n')
    (S S' : Finset G) (len y y' : ℝ) (i : Fin n) :
    ((Sparse.launch S len y n).cell i).shift (y - y') =
      (Sparse.launch S' len y' n').cell (finCongr hn i) := by
  subst n'
  exact Sparse.shift_cell_launch ..

namespace Zenith

open Langlands

/-- Matched entries with equal cuts have the same coefficient and admit
slot correspondence inducing the required piece shifts. -/
private theorem shuttle (z : Zenith b v) {t' : ℕ} (e : Entry b t) (e' : Entry b t')
    (hn : e.n = e'.n) (d : K.G) (hd : v.IsFrobPow d ((e'.j : ℤ) - e.j))
    (map : ∀ g, g ∈ e.S ↔ res z.le d * g ∈ e'.S) :
    (z.chart e).coeff = (z.chart e').coeff ∧
      ∃ f : (z.chart e).Slot ≃ (z.chart e').Slot, ∀ i,
        (f i).2.1 = d * i.2.1 ∧
        ((z.chart e).stack ((z.chart e).Q.pieceOf v.phaseData i)).Shift
          v.phaseData ((e.j : ℤ) - e'.j)
          ((z.chart e').stack ((z.chart e').Q.pieceOf v.phaseData (f i))) := by
  constructor
  · apply z.coeff_eq
    have : e'.S = e.S.leftMul (res z.le d) := by
      ext
      rw [Finset.mem_leftMul', map, mul_inv_cancel_left]
    rw [this, Finset.card_leftMul]
  have labels (g) : g ∈ (z.mesh e).S ↔ (Equiv.mulLeft d) g ∈ (z.mesh e').S := by
    rw [z.mem, z.mem]
    change _ ↔ res z.le (d*g) ∈ _
    rw [map_mul]
    exact map _
  let f : (z.chart e).Slot ≃ (z.chart e').Slot :=
    Equiv.prodCongr (finCongr hn) ((Equiv.mulLeft d).subtypeEquiv labels)
  refine ⟨f, fun i => ?_⟩
  have time : (((e.j : ℤ) - e'.j : ℤ) : ℝ) * v.phaseData.L =
      e.j * L b - e'.j * L b := by rw [z.phase_L]; push_cast; ring
  have cell : ((z.mesh e).cell i.1).shift
      ((((e.j : ℤ) - e'.j : ℤ) : ℝ) * v.phaseData.L) = (z.mesh e').cell (f i).1 := by
    rw [time]
    exact cell_shift hn ..
  refine ⟨rfl, ⟨congrArg Seg.lo cell.symm, congrArg Seg.hi cell.symm, ?_⟩⟩
  intro g hg k hk
  have row₁ : v.phaseData.row g = v.row i.2.1 := (PhaseData.mem_fiber.mp hg).2
  have row₂ : v.phaseData.row k = v.row (d * i.2.1) := (PhaseData.mem_fiber.mp hk).2
  rw [row₁, row₂, hd.row_mul, neg_sub]

end Zenith

namespace Scope

variable (p : Scope v P t H M)
variable {s' : FieldAt b} {P' : Plan s'} {t' : ℕ} {H' : ℝ} (p' : Scope v P' t' H' M)

private lemma aligns {h : P.High} {h' : P'.High} {g : P.O h → P'.O h'}
    (hn : (p.entry h).n = (p'.entry h').n)
    (le : s'.K ≤ s.K) (σ : s'.K.G)
    (hs : Shifts s' (P.j h) (P'.j h') σ)
    (map : ∀ x, x ∈ P.set h ↔ s'.res σ * x ∈ P'.set h')
    (orb : ∀ (x : P.H h) (y : P'.H h'), y.1 = σ * res le x.1 →
      g (P.orb h x) = P'.orb h' y) :
    (p.wing h).Aligned (p'.wing h') g ((P.j h : ℤ) - P'.j h') := by
  have hσ : (v.below p'.le).IsFrobPow σ ((P'.j h' : ℤ) - P.j h) := by
    rw [p'.below, FinPlace.isFrobPow_iff, zpow_neg]
    exact hs
  obtain ⟨d, hd, eσ⟩ := (FinPlace.exists_isFrobPow_res ..).mpr hσ
  have ed : res p.z.le d = s'.res σ := by rw [← eσ, FieldAt.res, res_res]
  obtain ⟨eq, f, hf⟩ := p.z.shuttle (p.entry h) (p'.entry h') hn d hd
    (fun x => by rw [ed]; exact map x)
  refine ⟨eq, ?_, ?_⟩
  · intro k
    obtain ⟨i, rfl⟩ := pieceOf_surj (p.wing h).chart k
    refine ⟨(p'.wing h').chart.Q.pieceOf v.phaseData (f i), (hf i).2, ?_⟩
    rw [← (p.wing h).tag_ok i, ← (p'.wing h').tag_ok (f i)]
    refine orb (p.tag h i) (p'.tag h' (f i)) ?_
    change res p'.le (f i).2.1 = σ * res le (res p.le i.2.1)
    rw [(hf i).1, map_mul, eσ, res_res]
  · intro k
    obtain ⟨i, rfl⟩ := pieceOf_surj (p'.wing h').chart k
    obtain ⟨j, he⟩ := f.surjective i
    rw [← he]
    exact ⟨(p.wing h).chart.Q.pieceOf v.phaseData j, (hf j).2⟩

variable {h h' : P.High} {g : P.O h → P.O h'}

private lemma same_scale (hn : (p.entry h).n = (p.entry h').n)
    (matchup : P.Match h h' g) :
    (p.wing h).Aligned (p.wing h') g ((P.j h : ℤ) - P.j h') := by
  obtain ⟨σ, hs, map, orb⟩ := matchup
  exact p.aligns p hn le_rfl σ hs map fun x y eq => orb x y (by simpa using eq)

lemma early_match (hc : ¬ P.Late h) (hc' : ¬ P.Late h') (pair : P.Match h h' g) :
    (p.wing h).Aligned (p.wing h') g 0 := by
  have a := p.same_scale ((p.critical_n hc).trans (p.critical_n hc').symm) pair
  rwa [(p.valid.critical_side _ hc).1, (p.valid.critical_side _ hc').1, sub_self] at a

lemma late_match (hl : P.Late h) (hl' : P.Late h') (pair : P.Match h h' g) :
    ∃ j, (p.wing h).Aligned (p.wing h') g j :=
  ⟨_, p.same_scale ((p.late_n hl).trans (p.late_n hl').symm) pair⟩

lemma cross_match {k : P'.High} {f : P.O h → P'.O k} {le : s'.K ≤ s.K}
    (hl : P.Late h) (hl' : P'.Late k) (pair : P'.MatchLate P le h k f) :
    ∃ j, (p.wing h).Aligned (p'.wing k) f j := by
  obtain ⟨_, _, σ, hs, map, orb⟩ := pair
  exact ⟨_, p.aligns p' ((p.late_n hl).trans (p'.late_n hl').symm) le σ hs map orb⟩

end Scope
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
