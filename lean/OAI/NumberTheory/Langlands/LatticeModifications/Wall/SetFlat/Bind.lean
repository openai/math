module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Ink.Glue
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Ratio

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat

private lemma plain (x : Inspector S A) : (Actor.fits_one _).actInspector x = x :=
  Inspector.ext (Actor.Fits.act_one ..) (by
    intro B _ f i _ h
    change x.marker f i h * (Actor.close _ (Actor.map _ 1))⁻¹ = _
    rw [map_one,map_one,inv_one,mul_one])

namespace Ink

open Topology
variable {b : SetFlat S} (c : Ink b D r)

private lemma tie (P : Prism R.k) (f g : b.H ⟶ P.R) (j k : R.JAll)
    (m : j • b.inspector.map f = k • b.inspector.map g) (d) :
    r.Y.map f (c.σ (op j • d)) = r.Y.map g (c.σ (op k • d)) := by
  rw [c.overlap P g f (j⁻¹ * k) 1 (Actor.fits_one _) (by
    rw [plain,mul_smul,← m,inv_smul_smul]), ← mul_smul, ← op_mul, mul_inv_cancel_left]
  exact (r.act.act_congr (map_one _) rfl).trans (r.act.act_one _)

private lemma around (j : R.JAll) : ∀ᶠ k in 𝓝 j, ∀ d, c.σ (op j • d) = c.σ (op k • d) := by
  have u : Continuous (fun x : R.JAll × D.Stone => op j • x.2) := by fun_prop
  have v : Continuous (fun x : R.JAll × D.Stone => op x.1 • x.2) := by fun_prop
  have o := ((c.lc.comp_continuous u).prodMk (c.lc.comp_continuous v)) {x | x.1 = x.2}
  obtain ⟨_,_,ho,-,e,a,h⟩ := generalized_tube_lemma (isCompact_singleton (x := j))
    isCompact_univ o (by rintro ⟨k,d⟩ ⟨(rfl : k = j),-⟩; rfl)
  filter_upwards [ho.mem_nhds (e rfl)] with k hk
  exact fun d => @h (k,d) ⟨hk,a trivial⟩

lemma real [FpqcSheaf r.Y] (h : Spots r.Y)
    [PerfectRing A R.p] (x : Inspector S A) : ∃ z, c.Lives x z := by
  apply c.of_pull h
  intro B _ y f e
  apply c.of_open h
  intro p
  obtain ⟨j,t,s⟩ := b.tint y f e p
  obtain ⟨_,⟨a,rfl⟩,k,l⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (t (c.around (j p)))
  refine ⟨a,k,fun d => r.Y.map (f ≫ toAway a) (c.σ (op (j p) • d)),
    (c.lc.comp_continuous (continuous_const_smul _)).comp _,?_⟩
  intro P φ g u m d
  rw [← Space.map_comp,Category.assoc]
  have w := s P (toAway a ≫ φ)
  rw [Inspector.map_comp,m] at w
  refine Eq.trans ?_ (c.tie _ _ _ _ _ w.symm d)
  apply congrArg
  exact l (by rw [primeMap_comp]; exact
    (range_primeMap_toAway a).subset (Set.mem_range_self _)) d

end Ink

lemma bind (b : SetFlat S) [FpqcSheaf r.Y] (h : Spots r.Y)
    (hb : Spots (S.atlas r.level)) : b.Book D r where
  inj := b.pattern_inj h
  range _ := by
    refine ⟨by rintro ⟨q,rfl⟩; exact b.pattern_reads _, fun p => ?_⟩
    obtain ⟨c,e⟩ := Reads.ink b p
    obtain ⟨q,f⟩ := c.scan h hb (fun x => c.real h x)
    exact ⟨q,funext fun d => (f _).trans (e d)⟩

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
