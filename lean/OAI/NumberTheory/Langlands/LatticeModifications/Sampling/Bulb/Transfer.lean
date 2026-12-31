module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Vessel.Overlap
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Foot
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Model
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Transfer on total spaces

The pushed class on the monic cover (near the site) can be
determined by restriction to the overlap, because every
top component dominates the polynomial base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall Bin

namespace Bin

variable {k : Type} [Field k] {ι : Type} [Finite ι]
variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k] [AmpleAPI]
variable {p : Polynomial (P k ι)}

lemma flat_proj (mon : p.Monic) : BFlat (π p) 0 :=
  have := plane_qp k ι
  bflat mon

lemma flat_abs (mon : p.Monic) : BFlat (toPt (Spec (box p))) (Nat.card ι) :=
  abs_flat (flat_proj mon) (plane_smooth _ _).flat

lemma top_proj (mon : p.Monic) (x : (Spec (box p)).Pt) (hx : iDim x = Nat.card ι) :
    primeMap (into p) (ptSpec _ x) = ⊥ := by
  have := (plane_smooth k ι).rep.source
  have := (flat_abs mon).rep.source
  rw [← ptSpec_ptMap]
  exact plane_top _ ((dim_flat (flat_proj mon) x).trans hx)

end Bin

namespace Vessel

open Langlands

variable {G : Ground} {σ ρ : Type} {D : Raw G σ ρ} {H : Geometry D}
  {M : Root D} (V : Vessel M)

lemma open_o : OpenImm V.o := openImm_toAway V.d

abbrev Near := Spec (AwayAlg V.d)

def disc := (into V.χ).hom V.Δ

variable [Finite σ] [Finite ρ]
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Kit G.k] [AmpleAPI]

private lemma large : ∃ (L : Space G.k) (g : L ⟶ V.Near), OpenImm g ∧
    (∀ x, V.disc ∉ (ptSpec _ (ptMap (g ≫ V.o) x)).asIdeal) ∧
    ∀ y, iDim y = Nat.card (I σ ρ) → y ∈ Set.range (ptMap g) := by
  have := (flat_abs V.mon).rep.source
  have := V.open_o.bsmooth.rep.source
  have sq := pb.isPullback V.o (Spec.map (toAway V.disc))
  refine ⟨_, _, (openImm_toAway _).base sq.flip, fun x => ?_, fun y hy => ?_⟩
  · rw [← away_range, sq.w, ptMap_comp]; exact Set.mem_range_self _
  · rw [sq.range_ptMap, Set.mem_preimage, away_range]
    change V.Δ ∉ (primeMap (into V.χ) (ptSpec _ (ptMap V.o y))).asIdeal
    rw [top_proj V.mon _ ((dim_flat V.open_o.bsmooth.flat y).trans hy)]
    exact V.ne

variable [AffineEtaleAPI G.k] [ChartChow G.k]
variable (W : M.FieldView H) [Good (Spec D.R)]
  {a : CH (Spec D.R)} {b : CH H.Y}

include W

theorem transfer (ab : H.Lands a b) :
    ∃ (X' : Space G.k) (u : X' ⟶ _) (θ' : _),
      IsPullback u θ' (Spec.map V.θ) V.o ∧ BProper θ' ∧
      push θ' (pull u (M.scale • a)) = fundamental _ := by
  obtain ⟨X', u, θ', sq, proper⟩ := V.near
  have fu := (V.open_o.base sq.flip).bsmooth.flat
  have f := abs_flat V.open_o.bsmooth.flat (flat_abs V.mon)
  have := f.rep.source
  have := fu.rep.source
  have pθ : BProper θ' := (ChowModelAPI.proper_good _).mpr proper
  refine ⟨_, _, _, sq, pθ, ?_⟩
  obtain ⟨L, g, hg, av, hit⟩ := V.large
  have fg := hg.bsmooth.flat
  have := fg.rep.source
  apply top_detect fg (bound f) hit
    (push_grade pθ (pull_grade fu ((grade ..).smul_mem _ ab.a_grade))) (fundamental_grade f)
  obtain ⟨k, P, l, p, hk, sq1, sq2⟩ := V.overlap W (hg.comp V.open_o) av
  let m := sq.lift (l ≫ H.j) (p ≫ g) (by rw [sq2.w, Category.assoc])
  have mu : m ≫ u = l ≫ H.j := sq.lift_fst ..
  have sq3 : IsPullback m p θ' g := .of_right (by rw [mu]; exact sq2) (sq.lift_snd ..) sq
  have fj := H.opened.bsmooth.flat
  have fk := hk.bsmooth.flat
  have := fj.rep.source
  have := W.foot_flat.rep.source
  obtain ⟨pf, eq⟩ := W.footprint ab
  rw [pull_fund fg f, pull_push sq3.flip pθ fg,
    ← pull_comp (fg.base sq3.flip) fu, mu,
    pull_comp (fk.base sq1.flip) fj, ← pull_push sq1.flip pf fk, eq,
    pull_fund fk W.foot_flat]

end Vessel
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
