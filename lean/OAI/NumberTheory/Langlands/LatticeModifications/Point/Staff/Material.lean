module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Blend
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Royal
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard.Fresco
import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan

/-!
# The horizontal price per unit chunk of a study
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

abbrev Q := s.t.venue.quake s.j

lemma memSlot : s.j ∈ s.f.slots := s.slots ▸ Finset.mem_singleton_self _

lemma legal : (Q s).Legal := s.fits.legal.legal _ (memSlot s)

lemma standard : (Q s).Standard := s.fits.legal.standard _ (memSlot s)

abbrev g : Rise l Unit := .single s.shape (legal s).neutral

abbrev z : (g s).Tags := fun _ => (Q s).tag

abbrev G {d : Dress} (h : s.Wears d) : (g s).Guard s.y d.hull.slots where
  index := {
    toFun _ := h.slot
    invFun _ := ()
    left_inv _ := rfl
    right_inv i := Subtype.ext (Finset.mem_singleton.mp (h.hull ▸ i.property)).symm
  }
  eq _ := rfl

abbrev M := Marks.left s.shape

abbrev dyes : Garland s.shape {false} s.f :=
  ⟨fun _ => ⟨false, Finset.mem_singleton_self _⟩, fun c => s.t.colors c⟩

lemma neck (c : s.f) : c.val.1 = s.j := by
  have : c.val.1 ∈ s.f.slots := Finset.mem_image_of_mem _ c.prop

  exact Finset.mem_singleton.mp (s.slots ▸ this)

lemma nonempty_face : Nonempty (↥s.f) := by
  obtain ⟨c,hc,-⟩ := Finset.mem_image.mp (memSlot s)
  exact ⟨⟨c,hc⟩⟩

lemma good : (dyes s).Good p where
  onto i :=
    ⟨Classical.choice (nonempty_face s),
     Subtype.ext (Finset.mem_singleton.mp i.prop).symm⟩
  ordered c := by
    have := s.climate.chamber c c.prop
    rw [s.side c (neck s c), neck s c] at this
    exact this
  cap_ok := l.cap_ok

abbrev x := (dyes s).full (fun _ => 1)

lemma xpos k : 0 < x s k := by
  unfold x Garland.full
  positivity

def target : S.clock.Panel → ℝ :=
  ∑ c : s.f, S.clock.span (S.clock.len (s.t.colors c))

lemma prism : (g s).Prism () false (target s) := by
  have := nonempty_face s
  apply Finset.sum_induction_nonempty _ _ (fun _ _ => Rise.Prism.add) Finset.univ_nonempty
  intro c _
  have h := (good s).ordered c
  exact (s.shape.arr false).inBand_wallWidth p.prop.pos h.1 h.2

def scarlet : (g s).Palette := (g s).ribbon false () (target s)

/-- Read the palette as painted study wardrobe. -/
lemma scarlet_eq :
    (g s).split (fun _ => s.t.sched.paint s.f (fun _ => 1)) = scarlet s := by
  funext d ⟨_,j⟩
  change ((g s).pane d (s.t.sched.paint s.f _)) j = _
  rw [Schedule.paint, ClockData.tint_apply, map_sum]
  simp only [scarlet, Rise.ribbon_apply, and_true]
  simp only [one_smul, Rise.pane_ink,
    show ∀ c : s.f, s.t.side c = false from fun c => s.side c (neck s c)]
  cases d
  · simp only [↓reduceIte]; rfl
  · simp

section
variable {d : Dress}

lemma same_hull (h : s.Wears d) : d.hull.atSlot s.j = d.hull := by
  ext b
  rw [Badges.mem_atSlot, and_iff_left_iff_imp]
  intro hb
  exact Finset.mem_singleton.mp (h.hull ▸ show b.slot ∈ d.hull.slots from Finset.mem_image_of_mem _ hb)

lemma fresco_eq (h : s.Wears d) {P : Reserve} {m : ℝ}
    (hp : s.t.sched.dab s.r.x P d.hull =
      m • s.t.sched.paint d.f (fun _ => d.W)) :
    (g s).split ((G s h).fresco s.r.s0 s.r.x P d.hull) = (m * d.W) • scarlet s := by
  rw [← scarlet_eq, ← map_smul]
  congr 1
  funext i
  change s.t.sched.dab s.r.x P (d.hull.atSlot s.j) =
    (m * d.W) • s.t.sched.paint s.f (fun _ => 1)
  rw [same_hull s h, hp, ← h.face, ← map_smul, ← map_smul]
  congr 1
  funext c
  simp

lemma full_eq (h : s.Wears d) :
    (g s).split ((G s h).fresco s.r.s0 s.r.x ⊤ d.hull) =
      (((d.n : ℝ) + 1) * d.W) • scarlet s :=
  fresco_eq s h ((h.dab_top _).trans (d.dab_top _))

lemma reserve_eq (h : s.Wears d) :
    (g s).split ((G s h).fresco s.r.s0 s.r.x d.reserve d.hull) =
      ((d.n : ℝ) * d.W) • scarlet s :=
  fresco_eq s h ((h.dab_reserve _).trans (d.dab_reserve _))

end

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
