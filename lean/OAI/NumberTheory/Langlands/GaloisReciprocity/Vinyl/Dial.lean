module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.ColorLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Specialization of binary projector graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open ArithmeticIntersections Arith bip
open scoped Ac

variable {C : Ac} [Abel C] {X : C} (U V : Sb X)

/-- When complementary, graph of projector to U along V:
output in U, (input - output) in V. -/
def switch : Sb (bip X X) := snd.pull U ⊓ (fst - snd).pull V

theorem mem_pair (x y) : pair x y ∈ switch U V ↔ y ∈ U ∧ x-y ∈ V := by
  simp [switch]

theorem switch_graph (h : IsCompl U V) : (switch U V).IsGraph := by
  intro x
  simp only [mem_pair]
  have hx : x ∈ U ⊔ V := by rw [h.sup_eq_top]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Sb.mem_sup.mp hx
  refine ⟨y, ⟨hy, by simpa⟩, fun w hw => ?_⟩
  have : w-y ∈ U ⊓ V :=
    ⟨U.sub_mem hw.1 hy, by
      rw [show w-y = z - (y+z-w) by abel]
      exact V.sub_mem hz hw.2⟩
  rwa [h.inf_eq_bot, Sb.mem_bot, sub_eq_zero] at this

private theorem le_switch (Z : Sb (bip X X)) :
    Z ≤ switch U V ↔ snd.push Z ≤ U ∧ (fst - snd).push Z ≤ V := by
  simp only [switch, le_inf_iff, Mor.push_le_iff]

/-- Naturality for cell-preserving maps: whenever these are graphs,
this says that f intertwines the two projectors. Applies in
particular with `ETape.Color.Valid.res`, `ETape.Color.Valid.rad`
(once at s and once at its complement). -/
theorem switch_hom {Y : C} (f : Mor X Y) {U' V' : Sb Y}
    (hu : f.push U ≤ U') (hv : f.push V ≤ V') :
    (bip.map f f).push (switch U V) ≤ switch U' V' := by
  rw [le_switch, ← Mor.seq_push, ← Mor.seq_push, Mor.seq_sub, map_fst, map_snd,
    ← Mor.sub_seq, Mor.seq_push, Mor.seq_push]
  have h := (le_switch U V _).mp le_rfl
  exact ⟨(f.push_mono h.1).trans hu, (f.push_mono h.2).trans hv⟩

private theorem switch_le (Z : Sb (bip X X)) :
    switch U V ≤ Z ↔ (lift (aid _) (aid _)).push U ≤ Z ∧ inl.push V ≤ Z := by
  constructor
  · intro h
    constructor <;>
      apply le_trans _ h <;>
      rw [le_switch] <;>
      simp [← Mor.seq_push, Mor.seq_sub]
  · rintro ⟨h,k⟩
    rw [Mor.push_le_iff] at h k
    intro p hp
    rw [← pair_eta p] at hp ⊢
    generalize fst.act p = x, snd.act p = y at hp ⊢
    rw [mem_pair] at hp
    have e : pair x y = (lift (aid _) (aid _)).act y + inl.act (x-y) := by
      simp [pair]
      abel
    rw [e]
    exact Z.add_mem (h hp.1) (k hp.2)

variable {R : Arith} {v : Place R} (s : Specialization v) [s.Good]
  (a b : ℝ) (A : R.Bundle)

/-- Specializing the graph-cut gives exactly the graph-cut on the two
specialized cells. Does not need complementarity; to assert both
are graphs, use also `switch_graph`. -/
theorem specialize_switch (U V : A.Cut) :
    ((v.reduce a b).bipIso _ _).hom.push
        (s.sp a b (A.bip A) (switch U V)) =
      switch (s.sp a b A U) (s.sp a b A V) := by
  apply le_antisymm
  · rw [le_switch, ← Mor.seq_push, ← Mor.seq_push,
      Mor.seq_sub, AF.bipIso_hom_fst, AF.bipIso_hom_snd, ← AF.map_sub]
    have h := (le_switch U V _).mp le_rfl
    exact ⟨s.push_sp_le _ _ (A.bip A) _ _ (by rw [A.map_snd]; exact h.1),
      s.push_sp_le _ _ (A.bip A) _ _ (by rw [Bundle.map_sub, A.map_fst, A.map_snd]; exact h.2)⟩
  · rw [switch_le]
    have h := (switch_le U V _).mp le_rfl
    let F := v.reduce a b
    let P := (F.bipIso A.obj A.obj).hom
    have aux (X : A.Cut) (f : Mor A.obj (A.bip A).obj)
        (g : Mor (F A.obj) (bip (F A.obj) (F A.obj)))
        (m : (A.map (A.bip A) f).push X ≤ switch U V)
        (e : F.map f ≫ₐ P = g) :
        g.push (s.sp a b A X) ≤ P.push (s.sp a b (A.bip A) (switch U V)) := by
      rw [← e, Mor.seq_push]
      exact P.push_mono (s.push_sp_le a b A (A.bip A) f m)
    refine ⟨aux U (lift (aid _) (aid _)) _ ?_ ?_, aux V inl _ ?_ (F.bipIso_inl_hom _ _)⟩
    · simpa only [A.map_lift, Bundle.map_aid] using h.1
    · simpa [P] using F.bipIso_lift (aid A.obj) (aid A.obj)
    · rw [A.map_inl]
      exact h.2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

/-!
# Generic and specialized dials
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

open MeasureTheory.Langlands
open ArithmeticIntersections Set _root_.MeasureTheory
open scoped Ac

variable {F : GField} {Λ : Type} [Lattice Λ] [BoundedOrder Λ] [Ranked Λ]

/-- A finite uniform dial, expressed in the lattice of cuts. -/
structure Dial (x : Set F.G → Λ) : Prop where
  mono : Monotone x
  rank (s) : rk (x s) = rk (⊤ : Λ) * (haarProb F.G).real s
  full : x univ = ⊤
  compl (s) : IsCompl (x s) (x sᶜ)
  sum (s t) : Disjoint s t → x (s ∪ t) = x s ⊔ x t

private lemma full {x : Set F.G → Λ}
    (r : ∀ s, rk (x s) = rk (⊤ : Λ) * (haarProb F.G).real s) :
    x univ = ⊤ := eq_of_le_of_rk_ge le_top (by simp [r])

private lemma dial {x : Set F.G → Λ} (m : Monotone x) (z : rk (⊥ : Λ) = 0)
    (r : ∀ s, rk (x s) = rk (⊤ : Λ) * (haarProb F.G).real s)
    (span : ∀ s, x s ⊔ x sᶜ = ⊤) : Dial x := by
  have add (s t) (h : Disjoint s t) :
      rk (x s) + rk (x t) = rk (x (s ∪ t)) := by
    rw [r, r, r, measureReal_union h (t.toFinite.measurableSet), mul_add]
  have d (s) : Disjoint (x s) (x sᶜ) := by
    have v := Ranked.rk_sup_add_rk_inf (x s) (x sᶜ)
    rw [span, add _ _ disjoint_compl_right, union_compl_self, full r] at v
    rw [disjoint_iff]
    exact (eq_of_le_of_rk_ge bot_le (by rw [z]; linarith)).symm
  refine ⟨m, r, full r, fun s => ⟨d s, codisjoint_iff.mpr (span s)⟩, fun s t h => ?_⟩
  symm
  refine eq_of_le_of_rk_ge (sup_le (m subset_union_left) (m subset_union_right)) ?_
  have dj : Disjoint (x s) (x t) := (d s).mono_right (m h.subset_compl_left)
  rw [← add _ _ h, ← Ranked.rk_sup_add_rk_inf, dj.eq_bot, z, add_zero]

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
  {c : T.Color F}

theorem dial_color (hc : c.Valid) (B w) : Dial (c.cell B w) := by
  have r (s) : rk (c.cell B w s) = rk (⊤ : (T.S B w).Cut) * (haarProb F.G).real s := by
    rw [Sb.rk_top]
    exact hc.rank ..
  refine dial ?_ (Sb.rk_bot _) r ?_
  · intro s t h
    rw [← sup_eq_right, ← hc.union, union_eq_self_of_subset_left h]
  · intro s
    rw [← hc.union, union_compl_self, full r]

/-- The dials split and their projector graphs specialize literally. -/
structure DialsAt (c : T.Color F) (p : Nat.Primes) : Prop where
  generic (B w) : Dial (c.cell B w)
  specialized (B w a b) : a ≤ b → Dial (c.spCell p B w a b)
  graph (B w a b s) : a ≤ b →
    let A := T.S B w
    let generic := switch (c.cell B w s) (c.cell B w sᶜ)
    let localCut := switch (c.spCell p B w a b s) (c.spCell p B w a b sᶜ)
    generic.IsGraph ∧ localCut.IsGraph ∧
      ((P.reduce p a b).bipIso _ _).hom.push (P.sp p a b (A.bip A) generic) = localCut

theorem dialsAt (ht : T.Valid) (hc : c.Valid) {p h} (loc : c.LocalAt p h) :
    DialsAt c p := by
  have hp : p ∈ univ := trivial
  have spec (B w a b) (le : a ≤ b) : Dial (c.spCell p B w a b) := by
    refine dial ((ht.places.sp_mono hp ..).comp (dial_color hc B w).mono)
      Arith.rk_sb_bot ?_ (fun s => loc.spans B w s le)
    intro s
    rw [ht.places.rk_sp hp, (dial_color hc B w).rank, ht.places.rk_top hp, mul_assoc]
  have := ht.places.spec hp
  exact ⟨dial_color hc, spec, fun _ _ _ _ _ le =>
    ⟨switch_graph _ _ ((dial_color hc ..).compl _),
      switch_graph _ _ ((spec _ _ _ _ le).compl _),
      specialize_switch (P.spec p) ..⟩⟩

/-- Explicit shift. Our `Cross p j` maps the slot basking in
the shifted band to the slot in the original band; so its
*displacement* is **minus** j times log p. -/
def Jumps (c : T.Color F) (p : Nat.Primes) (h : P.Eval p → F.G) : Prop :=
  ∀ {j B C a b}, Cross p j B C a b →
    ∀ (w) (g : F.G) (e : P.Eval p),
      let X := (T.cross p B C w a b).push (c.spCell p C w a b {g})
      let Y := c.spCell p B w a b {g * h e ^ (-j)}
      e.len (X ⊔ Y).obj = e.len Y.obj

theorem jumps {p h} (loc : c.LocalAt p h) : Jumps c p h := by
  intro j B C a b hj w g e
  have r : {g * h e ^ (-j)} = (· * h e ^ j) ⁻¹' ({g} : Set F.G) := by
    ext
    simp [eq_mul_inv_iff_mul_eq]
  rw [r]
  exact loc.cross w {g} e hj

/-- Uniform bound even for unions; used with multiplier one. -/
def Discount (c : T.Color F) : Prop :=
  ∃ K : ℝ → ℝ, ∀ (B : Box L) s,
    -((T.S B 0).d (c.cell B 0 s)) ≤
      ((K B.band.len * Real.exp B.band.lo * B.age^2 : ℝ) : EReal)

theorem discount (hone : T.mult = 1) (hc : c.Valid) : Discount c := by
  let k l := (Real.exp l - 1) * Price.rate F l
  refine ⟨fun l => max 0 (k l), fun B s => ?_⟩
  have d := hc.price B 0 s
  rw [(hc.rational B 0 s).d_eq] at d ⊢
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
  rw [EReal.toReal_coe, hone, Box.quote, Box.moment] at d
  have m : B.band.moment = Real.exp B.band.lo * (Real.exp B.band.len - 1) := by
    rw [mul_sub, ← Real.exp_add, FBand.len, add_sub_cancel, mul_one]
    rfl
  have co : (haarProb F.G).real s * k B.band.len ≤ max 0 (k B.band.len) :=
    calc
      _ ≤ _ * max 0 (k B.band.len) :=
        mul_le_mul_of_nonneg_left (le_max_right ..) measureReal_nonneg
      _ ≤ _ := mul_le_of_le_one_left (le_max_left ..) measureReal_le_one
  rw [m] at d
  exact d.trans ((le_of_eq (by unfold k; ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co (Real.exp_pos _).le)
      (sq_nonneg _)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
