module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Zoom
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Splice
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window
public import OAI.NumberTheory.Langlands.EN.UltraAPI
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Melting splices

Transfer of the sum-reading and joint-reading operations to
the cooling zoom. Uses that after heating the quotient past
the full cap width an emitter is exactly split.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Filter

class MeltAPI : Prop where
  pair {G : Geo finiteKit} [Control G] [Split G] [EmCore G] {A C : AL}
    (x : Em G (A.prod C)) {a b} (hab : a ≤ b)
    (lo : Em.c G _ a ≤ x) (hi : x ≤ Em.c G _ b) :
    heat (.fst A.lab C.lab) x.state (b-a) =
      warm (x.quot (.split A C)).state (b-a) ⊗ₑ (x.ker (.split A C)).state

variable {G : Geo finiteKit} {Z : Zoom G} {A C : AL}

lemma both_id [EmCore G] (r s : Em G A) :
    both r s (AddMonoidHom.id A) = r ⊔ s :=
  test_ext fun _ => (sees_both ..).trans sees_sup_iff.symm

lemma pulls_iff_both [EmCore G] (r : Em G A) (s : Em G C) (f : A →+ C) :
    Pulls r s f ↔ r = both s (Em.c G A 0) f :=
  ⟨fun h => test_ext fun _ => ((h _ _).trans and_comm).trans (sees_both ..).symm,
    fun h _ x v => h ▸ (sees_both _ _ _ x v).trans and_comm⟩

lemma series_c0 (Z : Zoom G) (A : AL) :
    Series Z (fun _ => Em.c G A 0) (Em.c Z.geo A 0) := by simpa using series_c Z A 0

namespace Series

variable {p : Em Z.geo A} {q : Em Z.geo C} {r : ℕ → Em G A} {s : ℕ → Em G C}

lemma translate (hr : Series Z r p) (t : ℝ) :
    Series Z (fun i => (r i).translate (Zoom.t i * t)) (p.translate t) := by
  obtain ⟨a,b,hab,h⟩ := hr.uniform
  refine ⟨⟨a+t,b+t,add_le_add_left hab _,h.mono fun i hi => ?_⟩,zoom_warm hr.rep t⟩
  rw [mul_add,mul_add,← Em.translate_c,← Em.translate_c,
    Em.translate_le_translate,Em.translate_le_translate]
  exact hi

variable [EmCore G]

lemma splice_series (hr : Series Z r p) (hs : Series Z s q) (f : C →+ A) :
    Series Z (fun i => splice (r i) (s i) f) (splice p q f) := by
  obtain ⟨a,b,hab,h⟩ := hr.uniform
  obtain ⟨c,d,-,k⟩ := hs.uniform
  refine ⟨⟨min a c,max b d,(min_le_left ..).trans (hab.trans (le_max_left ..)),?_⟩,
    zoom_push (zoom_tens hr.rep hs.rep) (wireGate _ _ (addGate A C f))⟩
  filter_upwards [h,k] with i hi ki
  have e {L : AL} {u v : ℝ} (l : u ≤ v) :
      Em.c G L (Zoom.t i * u) ≤ Em.c G L (Zoom.t i * v) :=
    EmCore.translate_le (0 : Em G L) (mul_le_mul_of_nonneg_left l (Zoom.t_pos i).le)
  rw [← splice_c f,← splice_c f]
  exact ⟨splice_mono f ((e (min_le_left ..)).trans hi.1) ((e (min_le_right ..)).trans ki.1),
    splice_mono f (hi.2.trans (e (le_max_left ..))) (ki.2.trans (e (le_max_right ..)))⟩

variable [EmCore Z.geo]
  [Control G] [Split G] [Control Z.geo] [Split Z.geo] [UltraResults] [MeltAPI]

lemma grades {p : Em Z.geo (A.prod C)} {r : ℕ → Em G (A.prod C)}
    (hr : Series Z r p) :
    Series Z (fun i => (r i).quot (.split A C)) (p.quot (.split A C)) ∧
    Series Z (fun i => (r i).ker (.split A C)) (p.ker (.split A C)) := by
  obtain ⟨a,b,hab,h⟩ := hr.uniform
  have hx : UniformSeries (fun i => (r i).quot (.split A C)) :=
    ⟨a,b,hab,h.mono fun i hi => by
      simpa only [Em.quot_c] using And.intro
        (Em.quot_mono (.split A C) hi.1) (Em.quot_mono (.split A C) hi.2)⟩
  have hy : UniformSeries (fun i => (r i).ker (.split A C)) :=
    ⟨a,b,hab,h.mono fun i hi => by
      simpa only [Em.ker_c] using And.intro
        (Em.ker_mono (.split A C) hi.1) (Em.ker_mono (.split A C) hi.2)⟩
  obtain ⟨x,hx⟩ := hx.exists_series Z
  obtain ⟨y,hy⟩ := hy.exists_series Z
  have hh : Z.ul.Rep (fun i => heat (.fst _ _) (r i).state (Zoom.t i * (b-a)))
      (heat (.fst _ _) p.state (b-a)) := by
    refine GeoUL.RepAt.heat_fstAt (L := Z.ul) (Zoom.U.fixedLens.base A.lab)
      (Zoom.U.fixedLens.base C.lab) hr.rep (tendsto_const_nhds.congr fun i => ?_)
    rw [Zoom.scale_T,mul_div_cancel_left₀ _ (Zoom.t_pos i).ne']
  have e : heat (.fst _ _) p.state (b-a) = warm x.state (b-a) ⊗ₑ y.state := by
    refine zoom_unique hh (GeoUL.RepAt.congr
      (zoom_tens (zoom_warm hx.rep (b-a)) hy.rep) ?_)
    filter_upwards [h] with i hi
    rw [mul_sub]
    exact (MeltAPI.pair _ (mul_le_mul_of_nonneg_left hab (Zoom.t_pos i).le) hi.1 hi.2).symm
  rw [MeltAPI.pair p hab ((series_c Z _ a).le hr (h.mono fun _ => And.left))
    (hr.le (series_c Z _ b) (h.mono fun _ => And.right)), tens_inj,warm_inj] at e
  rw [Em.ext e.1,Em.ext e.2]
  exact ⟨hx,hy⟩

lemma pulls (hr : Series Z r p) (hs : Series Z s q) (f : A →+ C)
    (e : ∀ᶠ i in Zoom.U.f, Pulls (r i) (s i) f) : Pulls p q f := by
  rw [pulls_iff_both]
  exact hr.eq (hs.splice_series (series_c0 Z A) f).grades.2
    (e.mono fun _ h => (pulls_iff_both ..).mp h)

variable {s : ℕ → Em G A} {q : Em Z.geo A}

lemma sup (hr : Series Z r p) (hs : Series Z s q) :
    Series Z (fun i => r i ⊔ s i) (p ⊔ q) := by
  simp_rw [← both_id]
  exact (hr.splice_series hs _).grades.2

lemma inf (hr : Series Z r p) (hs : Series Z s q) :
    Series Z (fun i => r i ⊓ s i) (p ⊓ q) := by
  simp_rw [← listen_id]
  exact (hr.splice_series hs _).grades.1

end Series
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
