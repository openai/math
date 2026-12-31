module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Tenor
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Motet
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprinkles
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows

/-!
# Tuning Socket launches on one Album

Only for full launches do we need exact wage calibration.
Heat at ordinary stations instead uses membership of horizons
in the price space (no need to preserve the strict colour shape).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Campaign AG

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}
namespace Day
open Filter _root_.Topology Crochet FieldSetup

variable {x : h.Blaze} {d : h.Day} {X : d.D.Rig} {hx : d.k.on X}
  {b D' : ℕ} {u' : Album X.farm x.G.marks b}
  (mot : Motet d.k hx D' u')

include mot

set_option backward.isDefEq.respectTransparency.types false in
lemma stroke (χ) :
    Pie.tally u'.horiz χ ∈ LinearMap.range (d.k.price X hx) := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨k,w,rfl⟩ := x.good.atom_onto i
  change u'.horiz (x.G.marks.usual _ _ w) ∈ _
  rw [mot.horiz]
  exact ⟨_,rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma sticker :
    Pie.tally u'.horiz (x.G.hope p (x.G.full x.width)) =
      d.k.price X hx (h.pig x.W) := by
  rw [mot.calibrate _ x.good]
  refine congrArg _ ?_
  have e (s) :
      h.g.sectionAt s () (h.pig x.W) = h.g.pane s (h.r.s0.dab h.r.x x.W h.A) := by
    change h.g.pane s (h.r.s0.dab h.r.x x.W (h.A.atSlot h.j)) = _
    rw [h.atSlot]
  funext s ⟨_,j⟩
  change h.g.sectionAt s () (∑ i, _ ) j = h.g.sectionAt s () (h.pig x.W) j
  rw [e,x.dab,map_sum,map_sum]
  simp only [map_smul, Rise.sectionAt_ribbon, Rise.pane_ink, and_true]
  simp [eq_comm]

set_option backward.isDefEq.respectTransparency.types false in
lemma tune (hon : (d.k.crop X).Honest) {v} (hv : v < h.wage x.W) :
    ∃ y, (∀ k, y k ∈ Set.Ioo 0 (x.G.full x.width k)) ∧
      (∀ i, 0 < x.G.hope p y i) ∧ Pie.Exact (x.G.hope p y) ∧
      v < h.σ * (d.k.crop X).gross (Pie.tally u'.horiz (x.G.hope p y)) := by
  let R y := h.σ * (d.k.crop X).gross (Pie.tally u'.horiz (x.G.hope p y))
  let f₀ := x.G.full x.width
  have pos := x.G.full_pos x.width_pos
  have c : Continuous R := continuous_const.mul (hon.continuous_gross
    (((Pattern.pi continuous_id).map (x.G.hope p)).map (Pie.tally u'.horiz)))
  have gt : v < R f₀ := by
    unfold R f₀
    rw [sticker mot,d.wage]
    exact hv

  let T := {y : x.G.Socket → ℝ | ∀ k, y k ∈ Set.Ioo 0 (f₀ k)}
  have o : IsOpen T := by
    unfold T; rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_apply _)
  have t : Tendsto (fun r : ℝ => r • f₀) (𝓝[<] 1) (𝓝 f₀) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Iio (1:ℝ)) ((show Continuous fun r : ℝ => r • f₀ by fun_prop).tendsto 1))
  have ne : (T ∩ {y | v < R y}).Nonempty := by
    obtain ⟨r,(hr : r < 1),(hr' : 0 < r),z⟩ :=
      (eventually_mem_nhdsWithin.and
        (((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
          (((c.tendsto _).comp t).eventually (lt_mem_nhds gt)))).exists
    exact ⟨r • f₀,fun k => ⟨mul_pos hr' (pos k),mul_lt_of_lt_one_left (pos k) hr⟩,z⟩
  obtain ⟨y,⟨m,g⟩,e⟩ := x.good.tune (o.inter (isOpen_lt continuous_const c)) ne
  exact ⟨y,m,x.good.hope_pos (fun k => (m k).1),e,g⟩

end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
