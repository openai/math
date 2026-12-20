module
public import OAI.NumberTheory.RankCircuits.LT.Base.Deck

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Flight
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (t : Flight K L)


lemma deckB (j : ℕ) (x : B L r) :
    B.map r (t.deck j) x = (B.map r t.job)^[j] x := by
  induction j with
  | zero =>
    rw [deck_zero, Function.iterate_zero_apply]
    exact B.ext fun a => by rw [B.map_apply]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.add_comm, deck_add, deck_one]
    exact B.ext fun a => by rw [B.map_apply, B.map_apply, B.map_apply]; rfl

lemma jobB_d (x : B L r) : (B.map r t.job)^[t.d] x = x := by
  rw [← deckB, deck_d, ← deck_zero t, deckB]; rfl

lemma jobB_i (x : B K r) : B.map r t.job (B.map r t.i x) = B.map r t.i x := by
  ext b
  rw [B.map_apply, B.map_apply, B.map_apply, ← deck_one t, comp_deck_comp]

lemma fixedB (x : B L r) :
    B.map r t.job x = x ↔ ∃ y, B.map r t.i y = x := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; exact jobB_i ..⟩
  choose b hb using fun a => Emb.extend a t.i
  have hx (c : Emb L) : x (b (c.comp t.i)) = x c := by
    obtain ⟨j,_,he⟩ := t.comp_trans (hb (c.comp t.i)).symm
    rw [← he, ← B.map_apply, deckB, Function.IsFixedPt.iterate h]
  refine ⟨B.mk (fun a => x (b a)) ?_, B.ext (fun _ => by rw [B.map_apply, B.mk_apply, hx])⟩
  intro g a
  simpa [Emb.smul_comp, hb, x.equiv] using hx (airLoc r g • b a)

lemma i_NB (x : B L r) :
    B.map r t.i (t.NB r x) = ∏ j ∈ Finset.range t.d, (B.map r t.job)^[j] x := by
  ext b
  rw [B.map_apply, NB, B.normMap_apply, lifts_eq,
    Finset.prod_image (t.comp_deck_inj b), B.prod_apply]
  simp_rw [← deckB, B.map_apply]

lemma NB_i (x : B K r) : t.NB r (B.map r t.i x) = x ^ t.d := by
  apply (B.map_isometry r t.i).injective
  rw [i_NB]
  have h (j : ℕ) : (B.map r t.job)^[j] (B.map r t.i x) = _ :=
    Function.IsFixedPt.iterate (t.jobB_i x) j
  simp_rw [h]
  simp

lemma NB_job (x : B L r) : t.NB r (B.map r t.job x) = t.NB r x := by
  apply (B.map_isometry r t.i).injective
  calc
    _ = B.map r t.job (B.map r t.i (t.NB r x)) := by
      rw [i_NB, i_NB, map_prod]
      simp_rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    _ = _ := t.jobB_i _

lemma trace_exists (x : B L r) :
    ∃ y, B.map r t.i y = ∑ j ∈ Finset.range t.d, (B.map r t.job)^[j] x := by
  apply (t.fixedB _).mp
  rw [map_sum]
  have h := Finset.sum_range_succ' (fun j => (B.map r t.job)^[j] x) t.d
  rw [Finset.sum_range_succ, jobB_d, Function.iterate_zero_apply, add_left_inj] at h
  simpa only [Function.iterate_succ_apply'] using h.symm

lemma trace_eq {x : B L r} {y : B K r}
    (h : B.map r t.i y = ∑ j ∈ Finset.range t.d, (B.map r t.job)^[j] x) :
    B.trace r y = B.trace r x := by
  apply (algebraMap _ (Air r)).injective
  rw [B.trace_eq, B.trace_eq, ← Finset.sum_fiberwise _ (Emb.comp · t.i) x.ap]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨b,rfl⟩ := a.extend t.i
  have : Finset.univ.filter (fun c => c.comp t.i = b.comp t.i) = lifts t.i (b.comp t.i) := by
    ext; simp
  rw [← B.map_apply, h, B.sum_apply, this, lifts_eq, Finset.sum_image (t.comp_deck_inj b)]
  simp_rw [← deckB, B.map_apply]

lemma iterate_apply (j : ℕ) (x : Ade L) (r : Row) :
    ((Ade.map t.job)^[j] x) r = (B.map r t.job)^[j] (x r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Ade.map_apply, ih]

lemma deckA (j : ℕ) (x : Ade L) :
    Ade.map (t.deck j) x = (Ade.map t.job)^[j] x :=
  Ade.ext fun _ => by rw [Ade.map_apply, deckB, iterate_apply]

lemma jobA_d (x : Ade L) : (Ade.map t.job)^[t.d] x = x :=
  Ade.ext fun _ => by rw [iterate_apply, jobB_d]

lemma jobA_i (x : Ade K) : Ade.map t.job (Ade.map t.i x) = Ade.map t.i x :=
  Ade.ext fun _ => by rw [Ade.map_apply, Ade.map_apply, jobB_i]

lemma fixedA (x : Ade L) :
    Ade.map t.job x = x ↔ ∃ y, Ade.map t.i y = x := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; exact jobA_i ..⟩
  choose y hy using fun r => (t.fixedB (x r)).mp (by rw [← Ade.map_apply, h])
  refine ⟨Ade.mk y (x.late.mono fun r hx => ?_), Ade.ext (fun r => by
    rw [Ade.map_apply, Ade.mk_apply, hy])⟩
  rwa [← B.map_int t.i, hy]

lemma i_NA (x : Ade L) :
    Ade.map t.i (t.NA x) = ∏ j ∈ Finset.range t.d, (Ade.map t.job)^[j] x := by
  ext r : 1
  simp only [Ade.map_apply, NA, Ade.normMap_apply, Ade.prod_apply, iterate_apply]
  exact t.i_NB _

lemma NA_i (x : Ade K) : t.NA (Ade.map t.i x) = x ^ t.d := by
  ext r : 1
  simp only [NA, Ade.normMap_apply, Ade.map_apply, Ade.pow_apply]
  exact t.NB_i _

lemma NA_job (x : Ade L) : t.NA (Ade.map t.job x) = t.NA x := by
  ext r : 1
  simp only [NA, Ade.normMap_apply, Ade.map_apply]
  exact t.NB_job _
