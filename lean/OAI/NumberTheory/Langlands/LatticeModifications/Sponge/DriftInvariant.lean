module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Cushion
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Deficit
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Rectangle bound along a drift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {p : Lamps M} [Serre.Available.{0}]
variable {X Y Z : Batch M.N}

private lemma tcongr {a b : Arm p X} (h : ∀ᶠ i in U.f, a i = b i) :
    (plank U p).totalSub _ a = (plank U p).totalSub _ b := by
  by_cases k : (plank U p).ok (glow p X)
  · rw [ULPlan.totalSub_eq _ _ k, ULPlan.totalSub_eq _ _ k,
      ULPlan.sub_congr_ae _ _ h]
  · exact ((plank U p).sub_total_subsingleton _ k).elim ..

omit [Serre.Available] in
private lemma gap_iso {C : Ac} [Abel C] [Measured C] {x y : C} (e : IsoA x y) (a b : Sb x) :
    gap (e.hom.push a) (e.hom.push b) = gap a b := by
  rw [Mor.gap_gc, e.hom_monic.pull_push]

variable {X' Y' Z' : Batch M.N} {s r : ℝ}
variable {q : Pattern M X Y Z}

section Root

variable {q' : Pattern M X' Y Z'} {b : IsoA (meal U p Z) (meal U p Z')}

private lemma edgeX
    (h : ∀ᶠ i in U.f, (p i).Bright)
    (ha : Lined U p q) (ha' : Lined U p q')
    (e : IsX U p q q' b.hom) (K : Sb (meal U p Z)) :
    Cushion q K s r ↔ Cushion q' (b.hom.push K) s r := by
  rcases e with ⟨f, g, hf, hg, sq⟩
  constructor
  · intro c V
    let W : Arm p X := fun i => (f i).pull (V i)
    have dx : ((plank U p).totalMap _ _ f).push ((plank U p).totalSub _ W) =
        (plank U p).totalSub _ V := by
      rw [ULPlan.totalSub_pull _ _ _ ha.fit ha'.fit f V, hf.epic.push_pull]
    have dy : (plank U p).totalSub _ (q.fringe W) =
        b.hom.pull ((plank U p).totalSub _ (q'.fringe V)) := by
      rw [← hg, ← ULPlan.totalSub_pull _ _ _ ha.fitZ ha'.fitZ g]
      apply tcongr
      filter_upwards [h, sq, ha.iso, ha'.iso] with i hi hs h₁ h₂
      exact batten_pull hi hs h₁ h₂ _
    have dy' : b.hom.push ((plank U p).totalSub _ (q.fringe W)) =
        (plank U p).totalSub _ (q'.fringe V) := by
      rw [dy, b.hom_epic.push_pull]
    rw [← dx, ← dy', gap_iso, rk_monic hf.monic]
    exact c W
  · intro c W
    let V : Arm p X' := fun i => (f i).push (W i)
    have dx : (plank U p).totalSub _ V =
        ((plank U p).totalMap _ _ f).push ((plank U p).totalSub _ W) :=
      ULPlan.totalSub_push _ _ _ ha.fit ha'.fit f W
    have dy : (plank U p).totalSub _ (q'.fringe V) =
        b.hom.push ((plank U p).totalSub _ (q.fringe W)) := by
      rw [← hg, ← ULPlan.totalSub_push _ _ _ ha.fitZ ha'.fitZ g]
      apply tcongr
      filter_upwards [h, sq] with i hi hs
      exact batten_push hi hs _
    specialize c V
    rwa [dx, dy, gap_iso, rk_monic hf.monic] at c

lemma ChangesX.cushion (w : ChangesX U p q q' b)
    (h : ∀ᶠ i in U.f, (p i).Bright)
    (K : Sb (meal U p Z)) :
    Cushion q K s r ↔ Cushion q' (b.hom.push K) s r :=
  Iff.of_eq (w.conserves (fun q K => Cushion q K s r)
    (fun _ _ _ a a' e K => propext (edgeX h a a' e K)) K)

end Root

private lemma trange (k : (plank U p).ok (glow p X))
    (f : ∀ i, Mor (glow p X i) (glow p X i)) :
    (plank U p).totalSub _ (fun i => (f i).range) =
      ((plank U p).totalMap _ _ f).range := by
  simpa only [Mor.push_top, ULPlan.totalSub_top] using
    (plank U p).totalSub_push _ _ k k f (fun _ => ⊤)

section Satellite

variable {r₀ : Region M}
variable {q' : Pattern M X Y' Z'} {b : IsoA (meal U p Z) (meal U p Z')}

/-- An X rectangle displayed away from the support of a Y-move. -/
def Away (U : UFrame I) (r₀ : Region M) (V : Arm p X) : Prop :=
  ∀ᶠ i in U.f, ∃ (e : Mor (glow p X i) (glow p X i)), ∃ t,
    e.range = V i ∧ (p i).eye.store.Supports t e ∧ Disjoint t (r₀ i)

lemma ChangesY.fringe (w : ChangesY U p r₀ q q' b)
    (h : ∀ᶠ i in U.f, (p i).Bright)
    {V : Arm p X} (ha : Away U r₀ V) :
    b.hom.push ((plank U p).totalSub _ (q.fringe V)) =
      (plank U p).totalSub _ (q'.fringe V) := by
  induction w with
  | symm _ ih =>
    rw [← ih, ← Mor.seq_push]
    simp
  | trans _ _ i j =>
    rw [← j, ← i, ← Mor.seq_push]
    rfl
  | @edge Y Z Y' Z' q q' b a a' e =>
    obtain ⟨f, g, hg, ev⟩ := e
    have endos : ∀ᶠ i in U.f, ∃ (d : Mor (glow p Z i) (glow p Z i))
        (d' : Mor (glow p Z' i) (glow p Z' i)),
        d.range = q.fringe V i ∧ d'.range = q'.fringe V i ∧ d ≫ₐ g i = g i ≫ₐ d' := by
      filter_upwards [h, ha, ev, a.iso, a'.iso] with i hi ai ei pi pi'
      obtain ⟨e, t, h₁, h₂, h₃⟩ := ai
      unfold Pattern.fringe
      rw [← h₁]
      exact batten_endos hi ei.2 pi pi' e (h₂.commute ei.1 h₃)
    obtain ⟨d, h₁⟩ := U.eventually_exists.mp endos
    obtain ⟨d', hd⟩ := U.eventually_exists.mp h₁
    have c : ((plank U p).totalMap _ _ d) ≫ₐ b.hom =
        b.hom ≫ₐ ((plank U p).totalMap _ _ d') := by
      rw [← hg, ULPlan.totalMap_seq _ _ _ _ _ _ (fun x _ => x),
        ULPlan.totalMap_seq _ _ _ _ _ _ (fun _ y => y)]
      exact ULPlan.totalMap_congr _ (hd.mono fun _ z => z.2.2)
    have r : (plank U p).totalSub _ (fun i => (d i).range) =
        (plank U p).totalSub _ (q.fringe V) := tcongr (hd.mono fun _ z => z.1)
    have r' : (plank U p).totalSub _ (fun i => (d' i).range) =
        (plank U p).totalSub _ (q'.fringe V) := tcongr (hd.mono fun _ z => z.2.1)
    rw [← r, ← r', trange a.fitZ, trange a'.fitZ, ← Mor.range_seq, c,
      b.hom_epic.range_seq]

omit [Serre.Available] in
lemma exists_away (h : ∀ᶠ i in U.f, (p i).Bright)
    (V : Arm p X) : ∃ r, BankZone U r ∧ Away U r V := by
  have : ∀ᶠ i in U.f, ∃ r, (M.bench i).S.Bank r ∧
      ∃ (e : Mor (glow p X i) (glow p X i)), ∃ t,
        e.range = V i ∧ (p i).eye.store.Supports t e ∧ Disjoint t r := by
    filter_upwards [h] with i hi
    obtain ⟨e, he⟩ := hi.rich.range (V i)
    obtain ⟨t, ht, hs⟩ := (p i).eye.store.exists_tiny ((p i).eye.map e)
    exact ⟨⊤ \ t, (M.bench i).S.bank_top.sdiff ht, _, t, he, hs, by simp [disjoint_iff]⟩
  obtain ⟨r, hr⟩ := U.eventually_exists.mp this
  exact ⟨r, hr.mono fun _ z => z.1, hr.mono fun _ z => z.2⟩

end Satellite

variable {q' : Pattern M X' Y' Z'}

/-- Put Y-step first, while the X rectangle is known. No kernel is needed at
the intermediate vertex specified in advance. -/
theorem Cushion.back_drift
    {K : Sb (meal U p Z)} {K' : Sb (meal U p Z')}
    (h : ∀ᶠ i in U.f, (p i).Bright)
    (c : Cushion q' K' s r)
    (drift : ∀ r₀, BankZone U r₀ →
      ∃ Z'', ∃ (q'' : Pattern M X Y' Z''), ∃ b b',
        ChangesY U p r₀ q q'' b ∧ ChangesX U p q'' q' b' ∧
        (b.trans b').hom.push K = K') :
    Cushion q K s r := by
  intro V
  obtain ⟨r₀, hr₀, hV⟩ := exists_away h V
  obtain ⟨Z'', q'', b, b', hy, hx, e⟩ := drift _ hr₀
  have cmid : Cushion q'' (b.hom.push K) s r := by
    rw [hx.cushion h, ← Mor.seq_push]
    exact (show (b.hom ≫ₐ b'.hom).push K = _ from e) ▸ c
  specialize cmid V
  rwa [← hy.fringe h hV, gap_iso] at cmid

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
