module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Scout
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Shuttle
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Latch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SampleBase

/-!
# Sample across a low ridge

Reach high with a matched flight. Challenge at the original Swell;
all taps and exits literally slice on the rows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {w : Qty} {n : ℕ}

variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable (π : (W.bind V).Reindex U)

private abbrev rowNote {φ : Flight (x.machine m) n} (t : Note φ) (j : J) :
    Note (rowFlight π φ j) :=
  fun k => t.val (slice π j k)

private lemma row_withdraw {φ : Flight (x.machine m) n} {t : Note φ}
    (h : Withdraws U t) :
    ∀ᶠ j in W.f, Withdraws (V j) (rowNote π t j) := by
  obtain ⟨g,h,k⟩ := h
  filter_upwards [slice_eventually π h,slice_eventually π k] with j a b
  exact ⟨fun k => g.val (slice π j k),a,b⟩

lemma row_scout
    (hx : Primed U p s F m)
    (hy : ∀ᶠ j in W.f, Primed (V j) (rowButtons π p j) s F (rowRecords π m j))
    {A} (sp : RoleSpare U A) (h : F.Sunray w) :
    ∃ φ : Flight (x.machine m) (w.height s + 1),
      ray x U F m w φ ∧ Early (m.station U G) φ ∧ apartFrom (m.station U G) A φ.all ∧
      ∀ᶠ j in W.f, ray (rowYears π x j) (V j) F (rowRecords π m j) w (rowFlight π φ j) := by
  obtain ⟨b,P,mb,ok,_,v,e,f⟩ :=
    scout_seeds G hx h (fun _ g _ => g) ManyRoles.univ sp
  refine ⟨_,v,e,f.apart,?_⟩
  filter_upwards [hy,mb.sample π,slice_eventually π ok.ok] with j y mb hp
  exact (scout_ok y hx.age.choose_spec.nonempty h le_rfl
    (P := fun k => P (slice π j k)) mb ⟨fun _ => ok.words _,hp⟩).1

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

structure Floats (x : Years K S) (G : Face) (m : S.Records) (wide : Qty → Prop)
    (r : Recipe U (x.lamp m) Z) : Prop where
  worth : ∃ vol, Worthy (m.station U G) (x.lamp m) vol
  sends : Sends (m.station U G) wide r
  rule : Rule (m.station U G) (x.viewer m) wide wide (Tickets x G m r wide) r

variable {r : Recipe U (x.lamp m) Z} {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z}

theorem sample_ray {wide pitch : Qty → Prop}
    {lo hi : Qty → (J → Qty) → Prop}
    (ne : G.Nonempty)
    (fl : Floats x G m wide r)
    (rows : ∀ᶠ j in W.f, Floats (rowYears π x j) G (rowRecords π m j) wide (r' j))
    (tickets : Shuttles π x G m r r' wide pitch)
    (move : ∀ q qs, lo q qs → ∃ w, pitch w ∧ G.supports w ∧ wide q ∧ wide (q+w) ∧
      (∀ᶠ j in W.f, G.White (qs j) ∧ wide (qs j) ∧ wide (qs j+w)) ∧ hi (q+w) (fun j => qs j + w))
    (upper : SampleCross π x G m hi r r') :
    SampleCross π x G m lo r r' := by
  intro q qs a y d c l ha ap z
  obtain ⟨_,worth⟩ := fl.worth
  have ok := worth.fits ha
  by_cases hc : c = 0
  · apply Settles.vanish ok
    simpa only [hc,zero_mul] using! worth.price ha
  obtain ⟨w,p,h,hq,hqw,hqs,op⟩ := move q qs l
  obtain ⟨_,φ,v,e,f,vs⟩ := tickets w p _ ha.marked.regular.spare
  have u := v.1
  have fit := Soon.fits e ne ha hc f
  obtain ⟨t,wd⟩ := exists_note u
  have eq : ∀ᶠ j in W.f,
      latch ((rowYears π x j).viewer (rowRecords π m j)) (r' j) (qs j) w
          (rowNote π t j) (rowBatch π x m a j) z =
        (r' j).k (qs j) (rowBatch π x m a j) z := by
    obtain ⟨_,_,sw⟩ := sampleSwell π ha
    filter_upwards [rows, hqs, ap, vs, row_withdraw π wd, sw,
      slice_eventually π fit.apart, slice_eventually π fit.before] with j l hqs ap v wd sw a b
    exact latch_eq l.worth.choose_spec l.sends l.rule hqs.2.1
      (sw hqs.1 ap) v.1 v hqs.2.2 ⟨a,b⟩ wd _
  have root := latch_eq (v:=x.viewer m) worth fl.sends fl.rule hq ha u v hqw fit wd z
  erw [← root]
  refine Settles.congr ?_ eq
  unfold latch screen
  apply Settles.infs _ ok
  intro d _
  have a' := swell_exit u ha fit d
  have k := upper op a' (ap.mono fun _ hp => hp.add (.const h)) z
  exact Settles.pull ((tap (x.viewer m) t a d).map (x.lamp m)) k ok (worth.fits a')

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
