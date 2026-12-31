module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shake
public import OAI.NumberTheory.Langlands.LatticeModifications.UnitShift

/-!
# Shake campaign for a single outpost
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Terrain

open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {f : Supply.Face} {A : Badges} {z : I → Badge → ℕ}

def Tremor {l : S.Scope p} (U : UFrame I) (z : I → Badge → ℕ) (f : Supply.Face)
    (T T' : I → Terrain l y) : Prop :=
  ∀ δ : (Badge → ℕ) → ℝ, (∀ q, 0 < δ q) →
    ∀ᶠ i in U.f, Shake f (T i) (T' i) (δ (z i))

section

variable {l : S.Scope p} {T T' : I → Terrain l y} {t : Terrain l y}

lemma Tremor.symm (h : Tremor U z f T T') : Tremor U z f T' T := by
  intro δ pos
  filter_upwards [h δ pos] with i h
  exact ⟨h.venue.symm,fun c hc => (h.side c hc).symm,
    fun c hc => by rw [dist_comm]; exact h.colors c hc⟩

lemma Climate.tremor (h : Climate U f T t) (e : Tremor U z f T T') :
    Climate U f T' t where
  toLegal := h.toLegal
  venue s hs i d := by
    filter_upwards [e _ (fun _ => zero_lt_one), h.venue s hs i d] with _ g a
    rw [← g.venue]
    exact a
  side c hc := by
    filter_upwards [e _ (fun _ => zero_lt_one), h.side c hc] with _ g a
    exact (g.side c hc).symm.trans a

  colors c hc := by
    refine Metric.tendsto_nhds.mpr fun ε p => ?_
    filter_upwards [e.symm _ (fun _ => half_pos p),
      Metric.tendsto_nhds.mp (h.colors c hc) _ (half_pos p)] with i g a
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (g.colors c hc) a).trans_eq (add_halves ε))

end

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}

/-- Small gap between every observation here and some observation there. -/
def Upto (o : Outpost B) {l : S.Scope o.p} (T T' : Terrain l y)
    (w : Sigils) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ x ∈ rects o T w n, ∃ y ∈ rects o T' w n, gap x y ≤ ε * w.mass

def Hush (o : Outpost B) (l : S.Scope o.p) : Prop :=
  ∀ {y} {I : Type} {U : UFrame I} {T T' : I → Terrain l y} {t f A z},
    Climate U f T t → On U f A z → Tremor U z f T T' →
    ∀ n, ∀ ε > 0, ∀ᶠ i in U.f, Upto o (T i) (T' i) (A.withZoom (z i)) n ε

variable {o : Outpost B} {l : S.Scope o.p} {T T' : I → Terrain l y} {t : Terrain l y}

lemma passes_through (v : Climate U f T t) (on : On U f A z) (v' : Climate U f T' t)
    (quiet : ∀ n, ∀ ε > 0, ∀ᶠ i in U.f, Upto o (T i) (T' i) (A.withZoom (z i)) n ε)
    (x) : Tender.Pass (Tender.actual o T') U A z x →
      Tender.Pass (Tender.actual o T) U A z x := by
  intro hx
  have ok := (prize_iff o x).mp ((pass_iff o (v'.valid on) x).mp hx)
  refine (pass_iff o (v.valid on) x).mpr ((prize_iff o x).mpr ⟨?_,?_⟩)
  · intro ε p
    let s := t.sched.harvest A
    have lt := (v'.equal_units B.gears v on.face z).const_mul (s + ε/2)
    filter_upwards [ok.fits _ (half_pos p),
      lt.eventually (gt_mem_nhds (show (s+ε/2)*1 < s+ε by linarith))] with i fi lt
    apply fi.trans
    apply (div_le_iff₀ (unit_pos ..)).mp
    rw [mul_div_assoc]
    exact lt.le
  · intro n ε p
    filter_upwards [ok.hits n _ (half_pos p), quiet n _ (half_pos p)] with i hit cl
    intro y hy
    obtain ⟨w,hw,g⟩ := cl y hy
    exact (gap_triangle y w _).trans
      ((add_le_add g (hit w hw)).trans_eq (by rw [← add_mul, add_halves]))

lemma Hush.shakes (h : Hush o l) : o.Shakes l := by
  intro y I U f T T' t A z v on e x
  have v' := v.tremor e
  exact ⟨passes_through v' on v (h v' on (Tremor.symm e)) x,
    passes_through v on v' (h v on e) x⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Terrain
