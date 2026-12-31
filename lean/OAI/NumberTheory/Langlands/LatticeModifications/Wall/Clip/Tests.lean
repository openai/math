module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Through
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange

/-!
Interfaces for matching through-frames with special points and incidence tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space CategoryTheory

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {s : Parameter H}
  {B B' : R.Alg}

open WittVector

/-- Marker test at depth r -- in particular we require bare return to r. -/
def Through.Passes (w : Through T j t u Z) (I : QIdeal Z) (x : X B) (r : B) : Prop :=
  u.ideal.val x ≤ Ideal.span {r} ∧
    ∀ ⦃C : Tank R⦄ ⦃ψ : WittVector R.p B →+* C⦄ (p : Probe T j t u x r ψ),
      I.val (w.point p) = ⊥

variable {w : Through T j t u Z} {I : QIdeal Z} {x : X B} {r r' : B}
    {C : Tank R} {ψ : WittVector R.p B →+* C}

lemma Probe.extend (p : Probe T j t u x r' ψ)
    (h : u.ideal.val x ≤ Ideal.span {r}) (hr : r' ∣ r) :
    Probe T j t u x r ψ :=
  { p with
    divides := h
    kill := by
      have := map_dvd ψ (map_dvd (teichmuller R.p) hr)
      rwa [p.kill, zero_dvd_iff] at this }

lemma Through.same (w : Through T j t u Z) (p : Probe T j t u x r ψ)
    (p' : Probe T j t u x r' ψ) (h : r' ∣ r) : w.point p = w.point p' := by
  rw [← Z.map_id (w.point p)]
  apply w.naturality (𝟙 _) _ _ _ (X.map_id _) h
  intro v
  change ψ v = ψ (WittVector.map (RingHom.id _) v)
  simp

lemma Through.Passes.of_dvd (h : w.Passes I x r) (hr : r' ∣ r) :
    w.Passes I x r' := by
  refine ⟨h.1.trans ?_, ?_⟩
  · rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  · intro _ _ p'
    rw [← w.same (p'.extend h.1 hr) p' hr]
    apply h.2

/-- Matching the through-frame on a special locus. Intended over the
(reduced) support of u in the special fiber. If the fee and parameter
vanish, as they will on perfect tests on that locus, we can construct p
by `Probe.residue`. -/
def Through.Shows (w : Through T j t u Z) (f : Y ⟶ X)
    (g : Y ⟶ Z.baseChange constantCoeff) : Prop :=
  ∀ ⦃B : R.Alg⦄ (y : Y B)
    (p : Probe T j t u (f.app y) 0 constantCoeff (C := restrictAlg constantCoeff B)),
    w.point p = g.app y

lemma Through.Shows.pre {Y' : Space R.k} {f : Y ⟶ X} {g : Y ⟶ Z.baseChange constantCoeff}
    (h : w.Shows f g) (i : Y' ⟶ Y) : w.Shows (i ≫ f) (i ≫ g) :=
  fun _ y p => h (i.app y) p

lemma Probe.residue [PerfectRing B R.p] (ht : t.val x = 0) (hu : u.ideal.val x = ⊥) :
    Probe T j t u x 0 constantCoeff (C := restrictAlg constantCoeff B) where
  perfect := inferInstance
  divides := by rw [hu]; exact bot_le
  kill := by change constantCoeff (teichmuller R.p (0:B)) = (0:B); simp
  tag := by
    have hp : (R.p : B) = 0 := by
      rw [← map_natCast (algebraMap R.k B), CharP.cast_eq_zero R.k R.p, map_zero]
    change constantCoeff (pegTag T j (t.val x)) = (0:B)
    simp [pegTag, ht, hp]
  coeff v := by
    exact map_coeff _ v 0

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
