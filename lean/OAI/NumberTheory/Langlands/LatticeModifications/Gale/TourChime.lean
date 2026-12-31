module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Song.TourCourse
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue
import OAI.NumberTheory.Langlands.LatticeModifications.TerminalDegree

/-!
# Local constancy of the period

Use degree at the destination of a card and the fixed degree changes
on all tails.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open AlgebraicGeometry.Langlands

open FieldSetup Fr
open scoped Berk
variable {p : Nat.Primes} {X : Sheet p}

variable {n : ℕ} {E : Type} [Finite E]

private def jumpFee (x : Post p n E) : ℤ :=
  ∑ᶠ e, deg (x.step.diag x.tag.z e)

private lemma jump (x : Post p n E)
    (h : x.step.Modifies x.tag.z x.src x.dst) :
    x.dst.redDegree = x.src.redDegree + jumpFee x := by
  obtain ⟨g, h₁, h₂⟩ := h
  let := Fintype.ofFinite E
  rw [← h₁, ← h₂]
  simp [jumpFee, Coset.redDegree_mk_Fr, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← degree_ofFr, map_mul, Residual.degree_mul, degree_ofFr, degree_ofFr]

private lemma jumps {u v : Lat p n E} {l}
    (h : Post.Trail u l v)
    (m : ∀ x ∈ l, x.step.Modifies x.tag.z x.src x.dst) :
    v.redDegree = u.redDegree + (l.map jumpFee).sum := by
  induction l generalizing u with
  | nil => cases (show u = v from h); simp
  | cons x l ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨a, b⟩ := List.forall_mem_cons.mp m
    rw [ih h b, jump x a]
    simp [add_assoc]

omit [Finite E] in
private lemma fixed {l : X.Pt → List (Post p n E)}
    (h : Tape (Post.Lit X) l) (z w) :
    (l z).map jumpFee = (l w).map jumpFee := by
  obtain ⟨k, hk, h⟩ := h
  rw [hk, hk, List.map_map, List.map_map, List.map_inj_left]
  intro x hx
  simp [jumpFee, (h x hx).step z w, (h x hx).tag z w]

private lemma nearDest {f : X.Pt → Lat p n E} (h : Gleam X f) (a : Berk X.A) :
    ∃ m, ∀ᶠ z in a.cn (K p), (f z).redDegree = m := by
  obtain ⟨g, hg, fg⟩ := h
  obtain ⟨b, hb⟩ := Gauge.terminal_of_merEval hg
  obtain ⟨d, hd, e⟩ := Gauge.continuous_redDegree b
  refine ⟨d a, ?_⟩
  have h1 : Tendsto (Berk.pt) (a.cn (K p)) (nhds a) := tendsto_comap
  filter_upwards [((hd.tendsto a).comp h1).eventually (show ∀ᶠ x in nhds (d a), x = d a by simp [nhds_discrete])] with z hz
  rw [← fg, ← hb, ← e]; exact hz

namespace Song

variable {F : Type} [Field F][NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {W : World} {s : Song l}

private lemma fee_card (x : Card s) (h : x.Legal W) :
    x.dest.redDegree = x.site.plate.degree+
      ((x.tails.spur ++ x.tails.app).map jumpFee).sum := by
  rw [x.site.plate_degree]
  apply jumps h.dest
  intro y hy
  rcases List.mem_append.mp hy with g|g
  · exact (h.tails.spur y g).modifies
  · exact (h.tails.app y g).modifies

open Scope
private lemma stable (x y : s.Site) (hl : x.label = y.label) (he : x.plate.degree = y.plate.degree) :
    (s.path x).Λ = (s.path y).Λ := by
  have e : x.plate.h = y.plate.h := by
    change x.base = y.base
    simp [Quake.Site.base, hl]
  suffices ∀ b, (x.plate.traj s.d b).Λ = (y.plate.traj s.d b).Λ from this _
  intro b
  cases b
  · change x.plate.mainΛ s.d = y.plate.mainΛ s.d
    simp [Plate.mainΛ, Plate.adjust, e, he]
  · rfl

lemma chime (s : Song l) (W : World) : s.Chime W := by
  intro X x H hx a
  obtain ⟨m, hm⟩ := nearDest H.dest a
  by_cases h : ∃ z, (x z).dest.redDegree = m
  · obtain ⟨w, hw⟩ := h
    refine ⟨(s.path (x w).site).Λ, ?_⟩
    filter_upwards [hm] with z hz
    apply stable _ _ (H.label z w)
    have hf := fixed (H.tails.spur.append H.tails.app) z w
    have e := hz.trans hw.symm
    rw [fee_card _ (hx z), fee_card _ (hx w), hf] at e
    exact add_right_cancel e
  · refine ⟨Period.fromAdele 1, ?_⟩
    filter_upwards [hm] with z hz
    exact (h ⟨z, hz⟩).elim

end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
