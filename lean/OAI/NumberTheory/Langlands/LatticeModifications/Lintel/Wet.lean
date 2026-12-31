module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Draft

/-! # Testing the through-site probes -/

@[expose] public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space Wall QC

namespace sprays

variable {k : Type} [Field k] (A : ValEnv k) {x y : A.R}

/-- Probe divisibility. -/
lemma dvd (hx : x ≠ 0) (hy : y ≠ 0)
    (h : A.val (A.ι x) ≤ A.val (A.ι y)) : x ∣ y := by
  have a : A.ι x ≠ 0 := by simpa
  have b : A.ι y ≠ 0 := by simpa
  obtain ⟨z, hz⟩ := (A.mem (mul_ne_zero (inv_ne_zero a) b)).mp (by
    rw [A.val_mul (inv_ne_zero a) b, A.val_inv a]
    rwa [add_comm, ← sub_eq_add_neg, sub_nonneg])
  exact ⟨z, A.inj (by rw [A.ι_mul, hz, mul_inv_cancel_left₀ a])⟩

lemma pow (hx : x ≠ 0) (n : ℕ) :
    A.val (A.ι (x^n)) = n * A.val (A.ι x) := by
  induction n with
  | zero =>
    rw [pow_zero, show A.ι 1 = 1 from A.ι.hom.map_one]
    simp
  | succ n ih =>
    rw [pow_succ, A.ι_mul, A.val_mul (by simp [hx]) (by simpa), ih, Nat.cast_succ, add_mul, one_mul]

variable {A} {ι : Type} {n : ι → ℕ} {a : ι → A.R}

lemma span (s : sprays A n a (A.val (A.ι x))) (hx : x ≠ 0) (hn : ∀ i, 0 < n i) :
    Ideal.span (Set.range fun i => a i ^ n i) = Ideal.span {x} := by

  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change a i ^ n i ∈ Ideal.span {x}
    by_cases h : a i = 0
    · rw [h, zero_pow (hn i).ne']
      exact Ideal.zero_mem _
    rw [Ideal.mem_span_singleton]
    exact dvd A hx (pow_ne_zero _ h) (by rw [pow A h]; exact s.1 i h)
  · obtain ⟨i, h, e⟩ := s.2
    apply le_trans (b := Ideal.span {a i ^ n i})
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd A (pow_ne_zero _ h) hx (by rw [pow A h, e])
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)

lemma trivial (hx : IsUnit x) (i : ι) (h : IsUnit (a i)) : sprays A n a (A.val (A.ι x)) := by
  rw [A.val_isUnit hx]
  exact ⟨fun j hj => mul_nonneg (Nat.cast_nonneg _) (A.val_nonneg (by simpa)),
    i, h.ne_zero, by rw [A.val_isUnit h, mul_zero]⟩

end sprays
open Well AG.QIdeal IsLocalRing

lemma test_agree {k : Type} [Field k] {X : Space k} {ι : Type}
    (a : ι → (QC.unit X).Sec) (l : List ι)
    {U : Set X.Pt} (L : QC.Line X) (D : L.sheaf.Sec)
    (hg : U ⊆ D.nonvanishing) (hs : D.zeroSet ⊆ SupMul.zeros a l)
    {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (test : ∀ (A : ValEnv k) (z : X A.R), point z ⊥ ∈ U →
      A.center z ∈ SupMul.zeros a l → ∀ b : L.Frame z,
        sprays A n (fun i => (a i).eval z) (A.val (A.ι (b.coeff (D.eval z))))) :
    Agree U (QIdeal.span (fun i => a i ^ n i)) (Stamp.ofSec L D).ideal := by
  intro A z hz
  obtain ⟨b⟩ := Line.Frame.nonempty L z
  rw [val_span, Stamp.val_ofSec _ _ b]
  simp only [Sec.eval_pow]
  have d : b.coeff (D.eval z) ≠ 0 :=
    (D.point_mem_nonvanishing_frame b _).mp (hg hz)
  apply sprays.span _ d hn
  by_cases c : A.center z ∈ SupMul.zeros a l
  · exact test _ _ hz c b
  have u : A.center z ∈ D.nonvanishing := by
    by_contra h
    exact c (hs (by rw [Sec.zeroSet_eq];exact h))
  rw [SupMul.mem_zeros] at c
  push Not at c
  obtain ⟨i, _, ci⟩ := c
  rw [Sec.zeroSet_eq, Set.notMem_compl_iff] at ci

  exact sprays.trivial
    (not_not.mp ((D.point_mem_nonvanishing_frame b (closedPoint _)).mp u))
    i (not_not.mp ((Sec.point_mem_nonvanishing_frame (L := Line.one _) (a i)
      (Line.Frame.one z) (closedPoint _)).mp ci))

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
    {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {p : Pocket O c}
    {M : Farm O} {f : M.space ⟶ O.space} {B : Booth M p}
    {y : O.space (baseAlg R.k)}

namespace Booth

open Langlands

lemma Fit.site_parent (h : B.Fit f) (hp : p.Fit y) :
    B.site ≫ B.table ≫ f = toPt _ ≫ here y := by
  rw [h.pb.w, ← Category.assoc, ← h.at_site.w, Category.assoc, here_naturality, hp.at_layer]

lemma Fit.parent (h : B.Fit f) (hp : p.Fit y) {z} (g : z ∈ Set.range (ptMap B.site)) :
    ptMap f (ptMap B.table z) = bpt (here y) := by
  obtain ⟨z, rfl⟩ := g
  rw [← ptMap_comp B.table, ← ptMap_comp, h.site_parent hp, ptMap_comp,
    terminal_pt (ptMap (toPt _) z)]
  rfl

variable (B)
abbrev cloth (s : Cup.Stroke M.gd) := s.L.val.pull B.table
abbrev well (s : Cup.Stroke M.gd) : (B.cloth s).sheaf.Sec := s.s.pull B.table
abbrev wires (i : Option S.Rung) := (p.cord i).pullUnit B.proj

variable {B} {s : Cup.Stroke M.gd}

lemma Localized.support (l : B.Localized s) :
    (B.well s).zeroSet ⊆ Set.range (ptMap B.site) := by
  erw [Sec.zeroSet_pull]
  exact l

lemma well_generic (hs : Vertical (M := M) s) : B.pass ⊆ (B.well s).nonvanishing := by
  intro z hz
  by_contra h
  have z0 : z ∈ (B.well s).zeroSet := by rw [Sec.zeroSet_eq];exact h
  erw [Sec.zeroSet_pull] at z0
  obtain ⟨x, hx⟩ := hs z0
  unfold pass time at hz
  rw [Set.mem_preimage, ptMap_comp, ← hx, ← ptMap_comp,
    show M.spIncl ≫ M.t = toPt _ ≫ R.origin from hom_ext fun _ x => M.t_spIncl x,
    ptMap_comp] at hz
  exact hz ⟨_, rfl⟩

lemma wet_agree (hp : p.Fit y) (h : B.Fit f)
    (eq0 : Set.range (ptMap (here p.site)) = SupMul.zeros p.cord (Water.tape _))
    (hs : Vertical (M := M) s) (l : B.Localized s) {N} (wet : Wet M f s y c N) :
    Agree B.pass (QIdeal.span (fun i => B.wires i ^ N i))
      (Stamp.ofSec (B.cloth s) (B.well s)).ideal := by
  have e : SupMul.zeros B.wires (Water.tape _) = Set.range (ptMap B.site) := by
    rw [h.at_site.flip.range_ptMap, eq0]
    exact SupMul.zeros_pull p.cord _ _
  apply test_agree _ (Water.tape _) _ _ (well_generic hs)
    (l.support.trans e.ge) wet.pos
  intro A z hz z0 b
  let m := B.table.app z
  let a := p.cut.app (B.proj.app z)
  let v := p.localize.app a

  have hv : (fun i => (B.wires i).eval z) = hose c v :=
    funext fun i => p.eval_cord _ _
  rw [hv]
  refine wet.formula A m ?_ v ?_ ?_ ?_ ⟨b.coeffL⟩
  · have c := h.parent hp (e.le z0)
    rwa [ValEnv.center, ptMap_point, ptMap_point] at c
  · exact (congrArg (·.app a) hp.localizes).trans
      (congrArg O.forget.app (h.pb.w_app z).symm)
  · exact (hp.cuts.w_app _).symm.trans (earth_app ..)
  · rw [pass, Ground.generic_eq, Set.mem_preimage, ptMap_point] at hz
    exact fun g => hz (R.coordinate.mem_zeroSet g _)

end Booth
end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
