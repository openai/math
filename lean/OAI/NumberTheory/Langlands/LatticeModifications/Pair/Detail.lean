module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.House
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing

/-!
# Detail on a playback

These are the estimates that transfer to summand observations (using split
presentations of a functor) and also along ports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]

/-- Estimates at a single viewing functor. -/
structure Detail (F : AF D.ac E) {X Y : D.ac} (f : Mor X Y) (U : Sb (F X))
    (r : ℝ) (w : ℕ) : Prop where
  mask : (len E).sbDist U (F.map f).ker ≤ r
  epi : len E (F.map f).range.quot ≤ r
  pos (j : ℤ) : j ≠ 0 → len E (obs F (D.unpack Y) j) ≤ r
  support (j : ℤ) : (w : ℤ) < |j| → IsZeroA (obs F (D.unpack Y) j)

namespace Detail

section numeric

variable {X Y : E}

theorem dist_top (U : Sb X) : (len E).sbDist U ⊤ = len E U.quot := by
  rw [(len E).sbDist_of_le le_top, (len E).sb_top]
  exact sub_eq_of_eq_add' ((len E).sb_add_quot U).symm

/-- Target length is approximated by the quotient length. -/
theorem approx {f : Mor X Y} {U : Sb X} {r : ℝ}
    (he : len E f.range.quot ≤ r)
    (hm : (len E).sbDist U f.ker ≤ r) :
    |len E Y - len E U.quot| ≤ 2 * r := by
  let l := len E
  have h : l.sb f.ker + l.sb f.range = l X := l.ker_add_rk f
  rw [abs_le]
  constructor
  · rw [l.sbDist_comm] at hm
    linarith [l.sub_le_sbDist f.ker U, l.sb_add_quot U, l.sb_add_quot f.range,
      l.nonneg f.range.quot]
  · linarith [l.sub_le_sbDist U f.ker, l.sb_add_quot U, l.sb_add_quot f.range]

end numeric

section natural

omit [Measured E]

/-- A natural family of subobjects at a fixed input. -/
def Natural {X : D.ac} (U : ∀ F : AF D.ac E, Sb (F X)) : Prop :=
  ∀ ⦃F G⦄ (p : AT F G), (p.app X).push (U F) ≤ U G

variable {X Y : D.ac}

theorem natural_top : Natural fun F : AF D.ac E => (⊤ : Sb (F X)) := fun _ _ _ => le_top

theorem natural_bot : Natural fun F : AF D.ac E => (⊥ : Sb (F X)) :=
  fun _ _ _ => (Mor.push_bot _).le

theorem Natural.sup {U V : ∀ F : AF D.ac E, Sb (F X)} (h : Natural U) (k : Natural V) :
    Natural fun F => U F ⊔ V F := by
  intro _ _ p
  rw [Mor.push_sup]
  exact sup_le_sup (h p) (k p)

theorem natural_ker (f : Mor X Y) : Natural fun F : AF D.ac E => (F.map f).ker := by
  intro _ _ p
  rw [Mor.push_le_iff, ← Mor.ker_seq, ← p.natural, Mor.ker_seq]
  exact Mor.ker_le_pull ..

theorem natural_range (f : Mor X Y) : Natural fun F : AF D.ac E => (F.map f).range := by
  intro _ _ p
  rw [← Mor.range_seq, p.natural, Mor.range_seq]
  exact Mor.push_le_range ..

end natural

section splitting

variable {I : Type} [Fintype I] {F : AF D.ac E} {G : I → AF D.ac E}
    (p : ∀ i, AT F (G i)) (q : ∀ i, AT (G i) F)
    (split : ∀ X, ∑ i, ((p i).app X ≫ₐ (q i).app X) = aid _)
    {X Y : D.ac} {U V : ∀ F : AF D.ac E, Sb (F X)}

include split

omit [Measured E] in
theorem Natural.rep (h : Natural U) :
    U F = Finset.univ.sup fun i => ((q i).app X).push (U (G i)) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ => h (q i))
  let W := Finset.univ.sup fun i => ((q i).app X).push (U (G i))
  intro x hx
  suffices ∀ s : Finset I, (∑ i ∈ s, ((p i).app X ≫ₐ (q i).app X)) x ∈ W by
    simpa only [split, Mor.aid_apply] using this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Mor.add_apply, Mor.seq_apply]
    refine W.add_mem ?_ ih
    have : ((q i).app X).push (U (G i)) ≤ W := Finset.le_sup (f := fun j =>
      ((q j).app X).push (U (G j))) (Finset.mem_univ i)
    exact this (Mor.mem_push.mpr ⟨_, Mor.push_le_iff.mp (h (p i)) hx, rfl⟩)

theorem split_dist (h : Natural U) (k : Natural V) :
    (len E).sbDist (U F) (V F) ≤ ∑ i : I, (len E).sbDist (U (G i)) (V (G i)) := by
  rw [h.rep p q split, k.rep p q split]
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact ((len E).sbDist_sup ..).trans (add_le_add ((len E).sbDist_push ..) ih)

theorem split_len (X) : len E (F X) ≤ ∑ i, len E (G i X) := by
  simpa only [Length.sbDist, bot_sup_eq, bot_inf_eq, Length.sb_top, Length.sb_bot, sub_zero]
    using split_dist p q split (X := X) natural_bot natural_top

theorem split_detail {f : Mor X Y} {r : I → ℝ} {w : I → ℕ}
    (h : Natural U) (t : ∀ i, Detail (G i) f (U (G i)) (r i) (w i)) :
    Detail F f (U F) (∑ i, r i) (Finset.univ.sup w) where
  mask := (split_dist p q split h (natural_ker f)).trans (Finset.sum_le_sum fun i _ =>
    (t i).mask)
  epi := by
    rw [← dist_top]
    refine (split_dist p q split (natural_range f) natural_top).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [dist_top]
    exact (t i).epi
  pos j hj := (split_len p q split _).trans (Finset.sum_le_sum fun i _ => (t i).pos j hj)
  support j hj := by
    apply len_faithful
    refine le_antisymm ((split_len p q split _).trans (Finset.sum_nonpos fun i hi => ?_))
      ((len E).nonneg _)
    apply le_of_eq
    exact (len E).isZero ((t i).support j ((Int.ofNat_le.mpr (Finset.le_sup hi)).trans_lt hj))

end splitting

section conjugation

variable {X Y X' Y' : E}

theorem iso_codim (i : IsoA X X') (U : Sb X) :
    len E (i.hom.push U).quot = len E U.quot := by
  let l := len E
  have := l.sb_add_quot (i.hom.push U)
  rw [l.sb_push_monic i.hom_monic, ← l.iso i] at this
  linarith [l.sb_add_quot U]

theorem conjugate (i : IsoA X X') (j : IsoA Y Y') {f : Mor X Y} {g : Mor X' Y'}
    (eq : i.hom ≫ₐ g = f ≫ₐ j.hom)
    {r} {U : Sb X} (hm : (len E).sbDist U f.ker ≤ r) (he : len E f.range.quot ≤ r) :
    (len E).sbDist (i.hom.push U) g.ker ≤ r ∧ len E g.range.quot ≤ r := by
  have ker : i.hom.push f.ker = g.ker := by
    rw [← i.hom_epic.push_pull g.ker, ← Mor.ker_seq, eq, Mor.ker_seq, j.hom_monic.ker,
      Mor.pull_bot]
  have img : j.hom.push f.range = g.range := by
    rw [← Mor.range_seq, ← eq, Mor.range_seq, i.hom_epic.range, Mor.push_top]
  rw [← ker, ← img, iso_codim]
  exact ⟨((len E).sbDist_push ..).trans hm, he⟩

end conjugation

variable {X Y : D.ac} {f : Mor X Y} {F : AF D.ac E} {U : Sb (F X)} {r r' : ℝ} {w w' : ℕ}

theorem nonneg (h : Detail F f U r w) : 0 ≤ r := ((len E).nonneg _).trans h.epi

theorem mono (h : Detail F f U r w) (le : r ≤ r') (le' : w ≤ w') : Detail F f U r' w' where
  epi := h.epi.trans le
  mask := h.mask.trans le
  pos j hj := (h.pos j hj).trans le
  support j hj := h.support j ((Int.ofNat_le.mpr le').trans_lt hj)

end Detail

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-!
## Identifying played values

Two requests read the same charge in the limit based on matching
`Detail`s. Also packaging the sequential form.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

open Filter Topology

variable {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
    {P : Price D} {s : Format} {R : Screen s D E}

section reflect

namespace Projector.Sound

open CategoryTheory.Limits

variable {F : Projector R} (h : F.Sound P)
include h

private theorem conservative {X : D} (hx : IsZero (F.proj.obj X)) : IsZero X := by
  rw [← P.mass_eq_zero_iff]
  linarith [P.mass_nonneg X, h.mass' X, F.price.mass_of_isZero hx]

theorem reflect_range {a b : ℝ} {X : D}
    (hx : F.price.Icc (a + 1) (b - 1) (F.proj.obj X)) : P.Icc a b X := by
  constructor
  · let c := P.cut a X
    apply P.high_ge
    apply c.high_iff.mpr
    apply h.conservative
    exact F.price.isZero (F.price.high_right (c.ext.map F.exact)
      (hx.1 (by linarith : a + 1/100 < a + 1))
      (h.above (P.high_ge c.high) (by linarith : a - 1/2 < a - 1/100)) (by linarith))
      (h.below c.low)
  · let c := P.cut b X
    apply c.low_iff.mpr
    apply h.conservative
    exact F.price.isZero
      (h.above (P.high_ge c.high) (by linarith : b - 1/2 < b - 1/100))
      (F.price.low_left (c.ext.map F.exact)
        (F.price.low_mono hx.2 (by linarith))
        (h.below c.low) (by linarith))

end Projector.Sound

namespace Screen.Projects

variable (h : R.Projects P)
include h

theorem range_on_support {w : ℕ} {X : D}
    (hs : ∀ j : ℤ, (w : ℤ) < |j| → IsZeroA (obs (R.view s.box) X j)) :
    P.Icc (-w - 1/100 - 1) (w + (s.depth : ℝ) + 1) X := by
  obtain ⟨F, g⟩ := h.exists_sound
  apply g.reflect_range
  rw [sub_add_cancel, add_sub_cancel_right]
  refine ⟨g.model.box.above ?_, g.model.box.below ?_⟩
  · intro j hj
    have : (w : ℝ) < |(j : ℝ)| := by linarith [le_abs_self (j : ℝ), neg_le_abs (j : ℝ)]
    exact (hs j (by exact_mod_cast this)).of_iso (F.obsCompare s.box X j).symm
  · intro j hj
    have : (w : ℝ) < |(j : ℝ)| := hj.trans_le (neg_le_abs _)
    exact (hs j (by exact_mod_cast this)).of_iso
      (F.obsCompare s.box X j).symm

theorem support_on_range {X : D} (hx : P.Icc (-1) 2 X) (i : s.Label)
    (j : ℤ) (hj : ((s.depth + 3 : ℕ) : ℤ) < |j|) : IsZeroA (obs (R.view i) X j) := by
  have : (s.depth : ℝ) + 3 < |(j : ℝ)| := by exact_mod_cast hj
  rcases lt_abs.mp this with a | a
  · exact (h.forward i).above hx.1 j (by linarith)
  · exact (h.forward i).below hx.2 j (by linarith)

end Screen.Projects

end reflect

/-- Sequence of details, with uniform window of support. -/
def Details (F : AF D.ac E) {A B : ℕ → D.ac} (f : ∀ n, Mor (A n) (B n))
    (U : ∀ n, Sb (F (A n))) : Prop :=
  ∃ (r : ℕ → ℝ) (w : ℕ), Tendsto r atTop (𝓝 0) ∧ ∀ n, Detail F (f n) (U n) (r n) w

namespace Details

variable {A B C : ℕ → D.ac} {f : ∀ n, Mor (A n) (B n)} {g : ∀ n, Mor (A n) (C n)}

theorem split {I : Type} [Fintype I] {F : AF D.ac E} {G : I → AF D.ac E}
    (p : ∀ i, AT F (G i)) (q : ∀ i, AT (G i) F)
    (hp : ∀ X, ∑ i, ((p i).app X ≫ₐ (q i).app X) = aid _)
    {U : ∀ n (H : AF D.ac E), Sb (H (A n))} (hu : ∀ n, Detail.Natural (U n))
    (h : ∀ i, Details (G i) f (fun n => U n (G i))) :
    Details F f (fun n => U n F) := by
  choose r w hr hd using h
  refine ⟨_, _, ?_, fun n => Detail.split_detail p q hp (hu n) (fun i => hd i n)⟩
  simpa using tendsto_finsetSum Finset.univ (fun i _ => hr i)

variable {U : ∀ i n, Sb (R.view i (A n))} (hf : ∀ i, Details (R.view i) f (U i))

include hf

private theorem uniform [Finite s.Label] :
    ∃ (r : ℕ → ℝ) (w : ℕ), Tendsto r atTop (𝓝 0) ∧
      ∀ i n, Detail (R.view i) (f n) (U i n) (r n) w := by
  let := Fintype.ofFinite s.Label
  choose r w hr hd using hf
  refine ⟨fun n => ∑ i, r i n, Finset.univ.sup w, ?_, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ (fun i _ => hr i)
  · intro i n
    exact (hd i n).mono
      (Finset.single_le_sum (f := fun j => r j n) (fun j _ => (hd j n).nonneg) (Finset.mem_univ i))
      (Finset.le_sup (Finset.mem_univ i))

variable [QuantAPI]
    (hg : ∀ i, Details (R.view i) g (U i))
    (hA : ∀ i n j, j ≠ 0 → IsZeroA (obs (R.view i) (D.unpack (A n)) j))
    (h : R.Projects P) {χ : D → ℝ}

include hg hA h

private theorem error_unit (hc : IsCharge χ) (hb : ∀ X, |χ X| ≤ P.mass X) :
    Tendsto (fun n => χ (D.unpack (B n)) - χ (D.unpack (C n))) atTop (𝓝 0) := by
  have := h.ok.finite
  obtain ⟨r, a, hr, hf⟩ := uniform hf
  obtain ⟨t, b, ht, hg⟩ := uniform hg
  let w := max a b
  obtain ⟨M, _, hm⟩ := QuantAPI.unique s (- (w : ℝ) - 1/100 - 1) (w + (s.depth : ℝ) + 1)
  have htend : Tendsto (fun n => M * (r n + t n)) atTop (𝓝 0) := by
    simpa using (hr.add ht).const_mul M
  refine squeeze_zero_norm (fun n => ?_) htend
  rw [Real.norm_eq_abs]
  have ff i := (hf i n).mono (le_add_of_nonneg_right (hg i n).nonneg) (le_max_left _ b)
  have gg i := (hg i n).mono (le_add_of_nonneg_left (hf i n).nonneg) (le_max_right a _)
  have nn := (ff s.box).nonneg
  refine hm h nn (f n) (g n) ?_ (fun i => (ff i).pos) (fun i => (gg i).pos) ?_
    (h.range_on_support (ff s.box).support) (h.range_on_support (gg s.box).support)
    (fun i => (ff i).epi) (fun i => (gg i).epi) ?_ hc hb
  · intro i j hj
    rw [(len E).isZero (hA i n j hj)]
    exact nn
  · refine h.range_on_support fun j hj => hA _ n j ?_
    rintro rfl
    simp at hj
    omega
  · intro i
    refine ((len E).sbDist_triangle _ (U i n) _).trans ?_
    rw [(len E).sbDist_comm _ (U i n)]
    exact add_le_add (hf i n).mask (hg i n).mask

/-- Identifying played charges. -/
theorem error (hc : IsCharge χ) (hb : ∃ K, ∀ X, |χ X| ≤ K * P.mass X) :
    Tendsto (fun n => χ (D.unpack (B n)) - χ (D.unpack (C n))) atTop (𝓝 0) := by
  obtain ⟨K, hb⟩ := hb
  let L := max K 1
  have hp : 0 < L := zero_lt_one.trans_le (le_max_right ..)
  have hc' : IsCharge (fun X => χ X / L) := by
    intro _ _ _ t
    dsimp only
    rw [hc t, add_div]
  have hb' (X) : |χ X / L| ≤ P.mass X := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm]
    exact (hb X).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (P.mass_nonneg X))
  simpa only [← sub_div, div_mul_cancel₀ _ hp.ne', zero_mul] using
    (error_unit hf hg hA h hc' hb').mul_const L

end Details

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
