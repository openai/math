module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# A beat from moving with real velocity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {v : ι → ℝ} {z : ι → ℂ}

def glide (v : ι → ℝ) (t : I) (z : ι → ℂ) : ι → ℂ :=
  z + rc ((t.val : ℝ) • v)

lemma glide_zero (v : ι → ℝ) (z : ι → ℂ) : glide v 0 z = z := by simp [glide]

lemma glide_tube {t} : glide v t z ∈ L.tube ↔ z ∈ L.tube := by
  simp only [tube, Set.mem_ofPred_eq, glide, map_add, im_rc, add_zero]

lemma glide_ctube {t} : glide v t z ∈ L.ctube ↔ z ∈ L.ctube := by
  simp only [ctube, Set.mem_ofPred_eq, glide, map_add, im_rc, add_zero]

lemma glide_route (p : Route ι κ) (t : I) :
    p (glide v t z) = glide (p.vec v) t (p z) := by
  rw [glide, glide, p.move, p.real, map_smul (f := p.vec)]

variable {V : Venue L} {m : Seal.Mode} {n : ℕ} {S : Streak V.C}

abbrev tide (V : Venue L) (v : ι → ℝ) (t : I) : Prices ι V.C :=
  fun z => V.P.price (glide v t z)

lemma beat_tide (b : V.P.Bench n) (h : V.Seated m) (v) :
    Beat L m (tide V v) where
  clear _ _ hz := h (glide_tube.mpr hz)
  close {z} hz := by
    let γ := fun t : ℝ => z + rc (t • v)
    have a : Continuous γ :=
      continuous_const.add (continuous_rc.comp (continuous_id.smul continuous_const))
    have b' : ContinuousOn (V.P.price ∘ γ) (Set.Icc 0 1) := by
      refine b.cont.comp a.continuousOn (fun t _ => ?_)
      change L.Pos (im (z + rc (t • v)))
      rw [map_add, im_rc, add_zero]; exact hz
    obtain ⟨δ, δp, d⟩ := EMetric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous b') (ENNReal.ofReal (1/2)) (by positivity)
    obtain ⟨q, -, qp, qd⟩ := ENNReal.lt_iff_exists_rat_btwn.mp δp
    have qp' : 0 < ENNReal.ofReal (q : ℝ) := qp
    refine ⟨⟨q, by exact_mod_cast ENNReal.ofReal_pos.mp qp'⟩, fun s hs => ?_⟩
    change s.r.val - s.l.val ≤ q at hs
    have i (t : I) : (t.val : ℝ) ∈ Set.Icc 0 1 :=
      ⟨by exact_mod_cast t.2.1, by exact_mod_cast t.2.2⟩
    have e : edist (s.r.val : ℝ) (s.l.val : ℝ) < δ := by
      rw [edist_dist, Real.dist_eq,
        abs_of_pos (by exact_mod_cast s.pos : (0 : ℝ) < (s.r.val : ℝ) - s.l.val)]
      exact (ENNReal.ofReal_le_ofReal (by exact_mod_cast hs : _ ≤ (q : ℝ))).trans_lt qd
    obtain ⟨d, u, v⟩ := Price.edist_lt_iff.mp (d (i s.r) (i s.l) e)
    exact u.disp.mono ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp v).le

lemma runs_iff : Runs V S v ↔ ∀ t z, z ∈ L.ctube →
    V.P.Quotes V.P (S.obj t).ob z (glide v t z) 1 := by
  constructor
  · intro h t z hz
    simpa only [glide, add_sub_cancel_right] using h t (glide v t z) (glide_ctube.mpr hz)
  · intro h t z hz
    have eq : glide v t (z - rc ((t.val : ℝ) • v)) = z :=
      sub_add_cancel ..
    rw [← eq] at hz
    simpa only [eq] using h t _ (glide_ctube.mp hz)

lemma Runs.access (h : Runs V S v) (b : V.P.Bench n) (t) :
    L.Access V.P.price (tide V v t) (S.obj t) :=
  Or.inl ⟨1, fun _ hz =>
    Chart.Quotes.shows (F := DMap.mk (S.obj t))
      ((Chart.Quotes.mk_iff _).mpr (runs_iff.mp h t _ (L.tube_subset_ctube hz)))
      b b hz (glide_tube.mpr hz)⟩

lemma Beat.comap {D : DGCat.{0}} [Stable D] {q : I → Prices κ D}
    {p : Route ι κ} (h : Beat M m q) (a : p.Enters L M) :
    Beat L m (fun t z => q t (p z)) where
  clear _ _ hz := h.clear _ (a.maps hz)
  close hz := h.close (a.maps hz)

lemma access_on {D E : DGCat.{0}} [Stable D] [Stable E]
    {q : Prices κ D} {q' : Prices κ E} {F : Enh D E}
    (h : M.Access q q' F) (p : (ι → ℂ) → (κ → ℂ)) (a : Set.MapsTo p L.tube M.tube) :
    L.Access (q ∘ p) (q' ∘ p) F := by
  rcases h with ⟨r, f⟩ | h
  · exact Or.inl ⟨r, fun _ hz => f (a hz)⟩
  · exact Or.inr h

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
