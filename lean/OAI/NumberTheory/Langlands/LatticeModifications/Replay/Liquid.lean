module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Reed
public import OAI.NumberTheory.Langlands.Recording.Layers
import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Trimming prefixes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E}

/-- A torsion cut at −N (orthogonality with strictly high). -/
structure Liquid (b : Reed E) (T : E) (N : ℝ) where
  high : E → Prop
  cut (X : E) : ∃ (H L : E) (i : Mor H X) (q : Mor X L),
    ShortExactA i q ∧ high H ∧ b.lo (-N) L
  orth {X Y : E} : high X → b.lo (-N) Y → ∀ i : Mor X Y, i = 0
  hi {X : E} : high X → b.hi (-N) X
  whole : high T

variable {b : Reed E} {N : ℝ}

structure Drop (b : Reed E) (N : ℝ) (w : Sb T → Sb T) : Prop where
  mono : Monotone w
  all : w ⊤ = ⊤
  within (s) : w s ≤ s
  hi (s) : b.hi (-N) (w s).obj
  lo (s) : b.lo (-N) (((w s).proj.push s).obj)

lemma Liquid.drop (u : Liquid b T N) :
    ∃ w : Sb T → Sb T, Drop b N w := by
  choose H L i p short high lo using fun s : Sb T => u.cut s.obj
  let a (s) := i s ≫ₐ s.incl
  let w (s) := (a s).range
  have e (s) : w s ≤ s := by
    rintro _ ⟨x,rfl⟩
    simp [a]


  have largest (s) {X} (hx : u.high X) (g : Mor X T) (r : g.range ≤ s) :
      g.range ≤ w s := by
    have z := u.orth hx (lo s) (s.lift g r ≫ₐ p s)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,h⟩ := ((short s).exact (s.lift g r x)).mp (by simpa using Mor.congr z x)
    exact ⟨y,by simp [a,h]⟩
  refine ⟨w, ⟨fun s t h => largest t (high s) (a s) ((e s).trans h), ?_, e,
    fun s => b.ok.hi_epi (a s).factor_epic (u.hi (high s)), ?_⟩⟩
  · refine top_unique ?_
    simpa using largest ⊤ u.whole (aid _) le_top
  · intro s
    let z := s.incl ≫ₐ (w s).proj
    have t : z.range = (w s).proj.push s := by simp [z,Mor.range_seq]
    rw [←t]
    have k : z.factor.ker = (p s).ker := by
      rw [z.ker_factor,← (short s).exact.range]
      ext x
      simp only [Mor.mem_ker,z,Mor.seq_apply,Sb.proj_eq_zero]
      constructor
      · rintro ⟨y,h⟩
        exact ⟨y,s.incl_monic (by simpa [a] using h)⟩
      · rintro ⟨y,rfl⟩
        exact ⟨y, by simp [a]⟩
    exact b.ok.lo_monoMap
      (z.factor_epic.iso (short s).epic k).hom_monic (lo s)


/-- Read target V on a cut / previous cut. -/
def Receipt (c d : Sb T) (V : E) : Prop :=
  ∀ ⦃X⦄ (g : Mor X T), g.range ≤ d → ∃ r : Mor X V, r.ker = g.pull c

variable {L : Type} [Finite L] [LinearOrder L]

lemma Receipt.grade {c d : Sb T} {V} (h : Receipt c d V)
    {P : Layers T L} (vp : P.Valid) (l : L)
    (ic : P.span (Set.Iio l) ≤ c) (id : P.span (Set.Iic l) ≤ d) :
    ∃ f : Mor (P.obj l) V, f.ker = P.cut l c := by
  obtain ⟨r,kr⟩ := h (P.inc l) ((P.span_le _ _).mp id l le_rfl)
  obtain ⟨f,e⟩ := (vp.epic l).exists_desc r (by
    rw [←vp.kernel,kr]; exact (P.inc l).pull_mono ic)
  use f
  rw [←e,Mor.ker_seq] at kr
  unfold Layers.cut
  rw [sup_of_le_left ic, ←kr, (vp.epic l).push_pull]

lemma Drop.strip {w : Sb T → Sb T} (dw : Drop b N w)
    {P : Layers T L} (vp : P.Valid) (l : L)
    (c) (ic : P.span (Set.Iio l) = w c) :
    b.lo (-N) (P.cut l c).obj := by
  have v := dw.lo c
  rw [←ic] at v
  let f := (P.cut l c).incl ≫ₐ vp.residue l
  have m := (P.cut l c).incl_monic.seq (vp.residue_monic l)
  let u := (P.span (Set.Iio l)).proj.push c
  have z : f.range ≤ u := by
    unfold f
    rw [Mor.range_seq,Sb.range_incl,vp.push_cut]
    exact Mor.push_mono _ inf_le_left
  have hm : (u.lift f z ≫ₐ u.incl).Monic := by simpa using m
  exact b.ok.lo_monoMap hm.of_seq v

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
