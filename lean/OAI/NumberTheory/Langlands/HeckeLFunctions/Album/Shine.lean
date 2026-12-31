module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Lens
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-!
# Hypercohomology comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open Harmonic CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k]
variable {G : Ground} {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}


namespace Band

variable (B : A.Band)

abbrev ring (P) := RingH.signed (A.D P).J (B.V P)
abbrev diagonal (P) := (B.a P).diagonal (A.D P).J

def shift (f : P ⟶ Q) : ((B.V Q).pull (A.shift f).functor).Hom (B.V P) where
  app X := B.pull (.across f X)
  natural := (B.chord.shift f).natural

/-- Pullback to the smaller power. -/
def move (f : P ⟶ Q) : (B.ring Q).Hom (B.ring P) :=
  (RingH.post (B.shift f)).comp (RingH.pull (A.shift f).lifts)


lemma shift_pres (f : P ⟶ Q) :
    ((B.a Q).pull (A.shift f).functor).Pres (B.a P).toInternal (B.shift f).cycle :=
  fun X => B.pres (.across f X)

lemma shift_fits (f : P ⟶ Q) :
    Chord.Fits (V := fun P => (B.V P).coeff) B.chord f (B.shift f).cycle :=
  fun _ _ => rfl

lemma move_id (x) : B.move (𝟙 P) x = x :=
  (B.shift_fits _).id x

lemma move_comp (f : P ⟶ Q) (g : Q ⟶ R) (x) :
    B.move (f ≫ g) x = B.move f (B.move g x) :=
  (B.shift_fits f).comp (B.shift_fits g) (B.shift_fits _) x

lemma move_diag (f : P ⟶ Q) {x} (hx : x ∈ B.diagonal Q) :
    B.move f x ∈ B.diagonal P :=
  (B.shift_pres f).diag (Internal.Diag.pull _ hx)

end Band

variable [G.DivPull] [HaveOmega k]

namespace Lens

variable (L : A.Lens) (N : Cutoff)

abbrev ring (P) := L.band.ring P
abbrev diagonal (P) := L.band.diagonal P
abbrev travel (f : P ⟶ Q) := L.band.move f

/-- Comparison of rings on a power. -/
def shine (P) : (A.hall N P).Hom (L.ring P) :=
  RingH.post ((L.compare N).app P)

lemma shine_diag {x} (hx : x ∈ (A.score N P).diagonal (A.D P).J) :
    L.shine N P x ∈ L.diagonal P :=
  ((L.compare N).pres P).diag hx

set_option backward.isDefEq.respectTransparency.types false in
lemma shine_move (f : P ⟶ Q) (x) :
    L.shine N P (A.moveH N f x) = L.travel f (L.shine N Q x) := by
  change _ = RingH.post (L.band.shift f)
    (RingH.pull (A.shift f).lifts (RingH.post ((L.compare N).app Q) x))
  rw [A.moveH_eq,shine,RingH.pull_post,RingH.post_post,RingH.post_post]
  congr 2
  ext X y
  exact ((L.compare N).natural (.across f X) y).symm

lemma shine_drop {M} (h : M ≤ N) (x) :
    L.shine M P (H.dropH (A.trial P) h x) = L.shine N P x := by
  erw [shine,dropH,RingH.post_post,shine]
  congr 2
  ext X y
  exact L.drop N h y

/-- Entry also on relative groups. Its refined target (grade two) is given by
`(L.slot P).echo.piece`, with `echo.homog_piece` and `echo.incl_piece`. -/
def ember {S : Sys ℂ (A.D P).Test} :
    ExtOne (A.D P).J S (A.raw P).complex.A →ₗ[ℂ]
      Hyper.H (A.D P).J S (L.band.V P).coeff :=
  ExtOne.into (L.slot P).cycle

/-- cart:localtarget, relative. -/
theorem ember_injective {S : Sys ℂ (A.D P).Test} :
    Function.Injective (L.ember (S := S)) :=
  (L.slot P).echo.into_injective

lemma shine_entry (x : HOne (A.D P).J (A.trial P).complex.A) :
    L.shine N P (ExtOne.into (A.score N P).entry x) =
      L.ember (ExtOne.post (A.bareC P).kern.cycle x) := by
  change Hyper.H.post ((L.compare N).app P).cycle (Hyper.H.post _ _) =
    Hyper.H.post (L.slot P).cycle (Hyper.H.post (A.bareC P).kern.cycle _)
  erw [Hyper.H.post_post,Hyper.H.post_post]
  exact LinearMap.congr_fun (Hyper.H.post_congr rfl (fun _ => L.compare_entry N)) _

/-- Chern class in the local theory, directly from unreduced coefficients. -/
def c₁ (P) : P.DvsC G.Pt →ₗ[ℂ] RingH (A.D P).J (L.band.V P) :=
  RingH.ofH.toLinearMap ∘ₗ L.ember ∘ₗ (A.raw_good P).complex.boundary ∘ₗ H.chLabel G.Pt P

lemma diag_c₁ (x) : L.c₁ P x ∈ L.diagonal P ∧ (L.ring P).Homog 2 (L.c₁ P x) :=
  (L.slot P).echo.diagonal _

lemma abs_ember_soft {U : Off (A.D P).Test} (p : A.quietC U) :
    RingH.ofH (Hyper.H.pre U.abs (L.ember (A.softC U p))) = L.c₁ P p.val := by
  change RingH.ofH (Hyper.H.pre U.abs (Hyper.H.post (L.slot P).cycle _)) = _
  rw [Hyper.H.pre_post]
  exact congrArg (fun x => RingH.ofH (L.ember x)) (A.abs_softC U p)

open CompactlySupported

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} (p : A.Powers d₀)

set_option backward.isDefEq.respectTransparency.types false in
lemma shine_c₁ (h) :
    L.shine N P (H.c₁ (T := A.trial P) N (p.sound P).good h) = L.c₁ P h := by
  rw [Harmonic.c₁, LinearMap.comp_apply, Palette.mark_apply]
  exact (L.shine_entry N _).trans (congrArg L.ember (p.bareC_boundary (H.chLabel G.Pt P h)))

include p

lemma ker_two {x} (hx : x ∈ (A.score N P).diagonal (A.D P).J)
    (h₂ : (A.hall N P).Homog 2 x)
    (hz : L.shine N P x = 0) : x = 0 := by
  obtain ⟨y,hy,e⟩ := ((H.palette G.Pt P N).diagonal_two
    (A.trial P).complex (H.augB N P.n)
    (Trial.Good.complex (T := A.trial P) (p.sound P).good) x).mp ⟨hx,h₂⟩
  let v : HOne (A.D P).J (A.trial P).complex.A := ⟨y,hy⟩
  have hv : ExtOne.into (A.score N P).entry v = x := e
  have eq : v = 0 := by
    apply p.bareC_injective P
    apply L.ember_injective
    rw [map_zero,map_zero,← L.shine_entry N,hv]
    exact hz
  exact hv.symm.trans (by rw [eq,map_zero]; rfl)

theorem inj_two {x y}
    (hx : x ∈ (A.score N P).diagonal (A.D P).J)
    (hy : y ∈ (A.score N P).diagonal (A.D P).J)
    (h₂ : (A.hall N P).Homog 2 x) (h₂' : (A.hall N P).Homog 2 y) :
    L.shine N P x = L.shine N P y → x = y := fun hz =>
  sub_eq_zero.mp (L.ker_two N p (sub_mem hx hy) (((A.hall N P).piece 2).sub_mem h₂ h₂')
    (by rw [map_sub,hz,sub_self]))


omit p

lemma ker_test {i} {x} (hx : (H.B N P.n).gr.Homog i x)
    (hz : L.shine N P ((A.score N P).base (A.D P).J x) = 0) (X) :
    Loc (A.D P).J (X := X) fun Y _ =>
      (L.ray N Y).aug.L x = 0 ∧ ((L.lamp.b P).fiber Y).b ((L.ray N Y).base x) = 0 := by
  obtain ⟨f,hf,e⟩ := (A.score N P).sections.rep (A.D P).J hx
  have hc : Hyper.H.cls (A.D P).J (((L.compare N).app P).cycle.comp f) = 0 := by
    erw [Palette.base_eq] at hz
    erw [← Hyper.H.post_cls]
    exact (congrArg (L.shine N P) hf).trans hz
  refine ((L.lamp.b P).cls_loc hc X).mono ?_
  intro Y u
  have w : (((L.compare N).app P).cycle.comp f).app Y (.up 1) = (L.ray N Y).base x :=
    (congrArg ((L.compare N).app P |>.app Y) (e Y)).trans ((L.ray N Y).map_base x)
  rw [w]
  exact id

lemma ker_zero {x} (hx : (H.B N P.n).gr.Homog 0 x)
    (w : Whole (A.D P).J)
    (hz : L.shine N P ((A.score N P).base (A.D P).J x) = 0) :
    x = 0 := by
  by_contra ne
  obtain ⟨X,hX⟩ := w.witness
  refine hX ((L.ker_test N hx hz X).mono ?_)
  intro Y _ e
  have eq := (L.ray N Y).aug.const x
  rw [e.1,zero_smul,hx.proj_self] at eq
  exact ne eq.symm

include p

omit [G.DivPull] in
lemma form_loc {v}
    (h : Loc (A.D P).J (X := A.X P) fun Y _ => (A.leaf P).formsAt Y v = 0) :
    v = 0 := by
  apply (p.sound P).forms
  rw [map_zero]
  have s : Presheaf.IsSheaf (A.D P).J (A.U P).family.O :=
    (A.U P).family.displayMap.isSheaf (isSheaf_omega k)
  refine Locally.eqm s (locally_iff_loc.mpr (h.mono ?_))
  intro Y u e
  rw [map_zero]
  exact (((A.leaf P).forms v).natural u).trans e

lemma ker_one {x} (hx : (H.B N P.n).gr.Homog 1 x)
    (hz : L.shine N P ((A.score N P).base (A.D P).J x) = 0) :
    x = 0 := by
  suffices H.legB N P.n x = 0 by rw [← H.forms_leg N hx,this,map_zero]
  refine form_loc p ((L.ker_test N hx hz (A.X P)).mono ?_)
  rintro Y _ ⟨_,e⟩
  rw [(L.ray N Y).form hx, Flash.b_form] at e
  exact L.see N Y ⟨x,hx⟩ e

omit p [G.DivPull] [HaveOmega k] in
lemma top_diag {i x} (hx : x ∈ (A.score N P).top (A.D P).J i) :
    x ∈ (A.score N P).diagonal (A.D P).J ∧ (A.hall N P).Homog i x := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact (A.score N P).upper.top_diag hy

lemma ker_top {i} (w : Whole (A.D P).J) (hi : i ≤ 2)
    {x} (hx : x ∈ (A.score N P).top (A.D P).J i) (hz : L.shine N P x = 0) :
    x = 0 := by
  by_cases h : i = 2
  · subst i
    exact L.ker_two N p (top_diag N hx).1 (top_diag N hx).2 hz
  obtain ⟨y,hy,rfl⟩ := ((H.palette G.Pt P N).top_iff w i x).mp hx
  suffices y = 0 by rw [this,map_zero]
  rcases lt_or_ge i 0 with h' | h'
  · exact hy.zero (by rw [CGrade.mem_degrees]; omega)
  rcases show i = 0 ∨ i = 1 by omega with h''|h'' <;> subst i
  · exact L.ker_zero N hy w hz
  · exact L.ker_one N p hy hz

/-- cart:localtarget, through grade two on W (in grade two see also
`inj_two` on all diagonal classes, including divisor classes). -/
theorem inj_top {i} (w : Whole (A.D P).J) (hi : i ≤ 2) :
    Set.InjOn (L.shine N P) ((A.score N P).top (A.D P).J i) :=
  fun _ hx _ hy e => sub_eq_zero.mp (L.ker_top N p w hi
    (Submodule.sub_mem _ hx hy) (by rw [map_sub,e,sub_self]))

end Lens
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
