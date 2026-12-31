module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.GrillProof
import OAI.NumberTheory.Langlands.LatticeModifications.Rent
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Subdividing both port footprints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
namespace Anchor

open CategoryTheory.Langlands

open scoped Ac
open Depths Filter _root_.Topology

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
    {A B D : FB C} (e : IsoA (A ⊗ₒ B) D) {W : ℝ}
variable {ι κ : Type}

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
private lemma killed (x : Sb (win W A)) : Killed W x.obj :=
  (killed_win ..).monic x.incl_monic

private lemma mosaicLeft (hw : 0 ≤ W)
    (x : ι → Sb (win W A)) (y : Sb (win W B)) (s : Finset ι) :
    enamel e W (s.sup x) y = s.sup fun i => enamel e W (x i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact enamel_bot_left _ hw (killed _)
  | @insert i s h ih =>
    rw [Finset.sup_insert, Finset.sup_insert,
      enamel_sup_left e hw (killed _) (killed _) (killed _), ih]

private lemma mosaicRight (hw : 0 ≤ W)
    (x : Sb (win W A)) (y : κ → Sb (win W B)) (s : Finset κ) :
    enamel e W x (s.sup y) = s.sup fun i => enamel e W x (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact enamel_bot_right _ hw (killed _)
  | @insert i s h ih =>
    rw [Finset.sup_insert, Finset.sup_insert,
      enamel_sup_right e hw (killed _) (killed _) (killed _), ih]

variable [Subsingleton (Eval C)] [GenericKit.{0}] [LengthComplete C]

private lemma joint (hw : 0 < W)
    (R : Sb (gen C A) → Sb (gen C B) → Sb (gen C D))
    (h : ∀ x y, ((gen C).iso e).sub (Sb.tensor (Y := gen C B) x y) = R x y)
    (x y) (s : Finset ι) (t : Finset κ) (u : ι → _) (v : κ → _)
    {X Y Z : ℝ} (p : 0 < X) (q : 0 < Y) (r : Z = X*Y) :
    gap (genRed W (R x y)) (s.sup fun i => t.sup fun j =>
      genRed W (R (u i) (v j))) / (Z*W) ≤
      (rdist (genRed W x) (s.sup fun i => genRed W (u i)) / (X*W)) * (rk y / Y) +
      (rk x / X) * (rdist (genRed W y) (t.sup fun j => genRed W (v j)) / (Y*W)) := by
  have eq (x y) : genRed W (R x y) = enamel e W (genRed W x) (genRed W y) := by
    simpa [h] using (enamel_tail e hw.le le_rfl le_rfl le_rfl x y).symm
  have a : rate (genRed W x) ≤ rk x := by simpa using tail_rate (W := W) le_rfl x
  have b : rate (genRed W y) ≤ rk y := by simpa using tail_rate (W := W) le_rfl y
  rw [r]
  simp only [eq, ← mosaicRight e hw.le, ← mosaicLeft e hw.le]
  rw [div_mul_div_comm,div_mul_div_comm,mul_right_comm X W Y,
      ← mul_assoc X Y W,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (gap_enamel e hw.le (killed _) (killed _) (killed _) (killed _)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left b (gap_nonneg ..) |>.trans
      (mul_le_mul_of_nonneg_right (gap_le_rdist ..) ((len _).sb_nonneg _))
  · exact mul_le_mul_of_nonneg_right a (gap_nonneg ..) |>.trans
      (mul_le_mul_of_nonneg_left (gap_le_rdist ..) ((len _).sb_nonneg _))

end

section
variable {a : S.QuakeShape} {b : Banner l a}
  {v : I → Venue l (fun _ => a)} {U : UFrame I}

abbrev Banner.Plaint.cell (d : b.Plaint v) (u w : Plaque S) : b.Plaint v :=
  { d with port := ⟨d.port.d,u,w⟩ }

def Thick (U : UFrame I) (W : I → ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ i in U.f, c ≤ W i

lemma Thick.pos {W} (h : Thick U W) : ∀ᶠ i in U.f, 0 < W i := by
  obtain ⟨c,p,b⟩ := h
  exact b.mono fun _ le => p.trans_le le

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}
  {P : Printer b g r X Y}

variable [∀ i, StarTensor (g.C i)] [∀ i, WindowTensor (g.C i)]
   [∀ i, Subsingleton (Eval (g.C i))] [VelocityKit.{0}] [Serre.Available.{0}] [U.CI]

theorem Printer.Issues.mosaic (pr : P.Issues U) (part : Partition b.x b.z X Y A)
    (voc : g.Vocally)
    {d : b.Plaint r.v} (hd : d.Valid U)
    (s : Finpartition d.port.U) (t : Finpartition d.port.V)
    {W} (hw : Thick U W) :
    Tendsto (fun i => gap (genRed (W i) (P.sale part d i))
      (s.parts.sup fun u => t.parts.sup fun w => genRed (W i) (P.sale part (d.cell u w) i)) /
      ((g.cap r A).unit i * W i)) U.f (𝓝 0) := by
  let f := b.left d.port d.c
  let f' := b.right d.port d.c
  let x u := P.x (f.withMask u) d.q.1
  let y w := P.z (f'.withMask w) d.q.2
  have hl {u} (le : u ≤ d.port.U) :=
    pr.x (p₀ := ⟨d.port.d,u,d.port.V⟩) (hd.reads.sub ⟨rfl,le,le_rfl⟩) hd.nears
  have hr {w} (le : w ≤ d.port.V) :=
    pr.z (p₀ := ⟨d.port.d,d.port.U,w⟩) (hd.reads.sub ⟨rfl,le_rfl,le⟩) hd.nears
  have hx : Rent (hl le_rfl).valid f b.j d.q.1 x :=
    ⟨hd.fits.left,fun le => (hl le).settled,fun le => (hl le).jet hd.fits.left⟩
  have hy : Rent (hr le_rfl).valid f' b.j d.q.2 y :=
    ⟨hd.fits.right,fun le => (hr le).settled,fun le => (hr le).jet hd.fits.right⟩
  obtain ⟨z⟩ := voc.split r part.cat part.apart
  have lim := ((hx.splitW s hw).mul (hy.rank le_rfl)).add
    ((hx.rank le_rfl).mul (hy.splitW t hw))
  rw [zero_mul,mul_zero,add_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [hw.pos] with i hi
    exact div_nonneg (gap_nonneg ..) (mul_pos ((g.cap r A).unit_pos i) hi).le
  filter_upwards [hw.pos] with i hi
  have eq u w : P.sale part (d.cell u w) = z.pair.top (x u) (y w) :=
    (z.top _ _).symm
  have eq0 : P.sale part d = _ := eq _ _
  simp only [eq0,eq]

  exact joint (z.pair.iso i) hi (fun x y =>
      ((gen _).iso (z.pair.iso i)).sub (Sb.tensor x y)) (fun _ _ => rfl)
    (x _ i) (y _ i) _ _ (fun u => x u i) (fun w => y w i)
    ((g.cap r X).unit_pos _) ((g.cap r Y).unit_pos _) (z.pair.unit i)

end

open _root_.MeasureTheory

lemma collar {Ω : Plaque S} (π : Finpartition Ω)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ W : Plaque S, area W < ε ∧
      ∀ g ∈ Ω, ∃ c : Plaque S, (c ∈ π.parts ∨ c = W) ∧
        g ∈ interior (c : Set (Offset S.n F)) := by
  let D := ⋃ c : π.parts, frontier (c.val : Set (Offset S.n F))
  have hc : IsCompact D :=
    isCompact_iUnion (fun c => c.val.isJordan.compact.of_isClosed_subset
      isClosed_frontier frontier_subset_closure)
  let μ := Offset.Haar S.n F S.b
  have h : μ D = 0 := measure_iUnion_null fun c => c.val.isJordan.null
  obtain ⟨E,sub,op,cost⟩ := D.exists_isOpen_lt_of_lt _
    (h.trans_lt (ENNReal.ofReal_pos.mpr pos))
  obtain ⟨W,ow,inc,we⟩ := Jordan.exists_between μ hc op sub
  have lt : μ W < ENNReal.ofReal ε :=
    lt_of_le_of_lt (measure_mono (Set.Subset.trans subset_closure we)) cost
  refine ⟨W,ENNReal.toReal_lt_of_lt_ofReal lt,fun g hg => ?_⟩
  obtain ⟨c,mem,y⟩ := (Jordan.mem_part π hg).exists
  by_cases z : g ∈ interior (c : Set (Offset S.n F))
  · exact ⟨c,.inl mem,z⟩
  · exact ⟨W,.inr rfl,ow.interior_eq.symm ▸ inc
      (Set.mem_iUnion.mpr ⟨⟨c,mem⟩,subset_closure y,z⟩)⟩

lemma Portico.mosaic {q : Portico S} {Ω : Plaque S}
    (h : q.Inside Ω) {use : Plaque S → Prop}
    (cov : ∀ g ∈ Ω, ∃ c, use c ∧ g ∈ interior (c : Set (Offset S.n F))) :
    ∃ (s : Finpartition q.U) (t : Finpartition q.V),
      ∀ u ∈ s.parts, ∀ v ∈ t.parts,
        ∃ c, use c ∧ (⟨q.d,u,v⟩ : Portico S).Inside c := by
  let := TopologicalSpace.metrizableSpaceMetric (Offset S.n F)
  let r (c : Subtype use) :=
    (fun x : Offset S.n F × Offset S.n F => x.1⁻¹ * x.2) ⁻¹'
      interior (c.val : Set (Offset S.n F))
  obtain ⟨δ,pos,ball⟩ := lebesgue_number_lemma_of_metric (c := r)
    (q.U.isJordan.compact.prod q.V.isJordan.compact)
    (fun _ => isOpen_interior.preimage (by fun_prop))
    (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain ⟨c,hc,z⟩ := cov _ (interior_subset (h x hx y hy))
      exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩,z⟩)
  obtain ⟨s,hs⟩ := (Jordan.eventually_small q.U _ (fun _ _ => Metric.ball_mem_nhds _ pos)).exists
  obtain ⟨t,ht⟩ := (Jordan.eventually_small q.V _ (fun _ _ => Metric.ball_mem_nhds _ pos)).exists
  refine ⟨s,t,fun u hu v hv => ?_⟩
  obtain ⟨x,hx,u'⟩ := hs u hu
  obtain ⟨y,hy,v'⟩ := ht v hv

  obtain ⟨c,g⟩ := ball (x,y) ⟨hx,hy⟩
  refine ⟨c,c.property, fun a ha b hb => @g (a,b) ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (u' ha) (v' hb)

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
