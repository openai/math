module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Fibre
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Renew
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Dawn
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal

/-!
# Bare dry routes: issues and mirror matching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

/-- Plan for a bare ray: stretched k on unmarked stock. -/
@[instance_reducible]
def scout (s : ℕ → ℕ) (F : Face) (w : Qty) : Skiff :=
  ⟨⟨w.height s + 1,w,none⟩, F, true⟩


variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {w : Qty}

abbrev bareSky (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  dry (m.station U F) (x.viewer m)

abbrev yearPolicy (p : x.Buttons) (m : S.Records) : Policy (x.machine m) :=
  fun i => p i (m i)

lemma scout_supplies (hx : Primed U p s G m) (f : F.Nonempty) (h : F.Sunray w) :
    (scout s F w).Supplies U m.kit (yearPolicy p m) := by
  obtain ⟨d,a⟩ := hx.age
  refine ⟨f,h.supports,h.nonneg,a.decks.wellStocked.inflating,?_⟩
  filter_upwards [a.stocks, a.sound] with i st snd b A c
  exact ⟨st.stock _ snd _ c.legal (c.steps rfl), st.rank _ snd _ c.legal⟩

lemma scout_ok (hx : Primed U p s G m) (f : F.Nonempty) (h : F.Sunray w) (sFG : F ⊆ G) :
    (scout s F w).Receives U m.kit (yearPolicy p m)
      (fun φ => (bareSky x U G m).Works w 0 φ ∧ IsSteps U φ) := by
  intro b P mb ok
  have u := scout_supplies hx f h
  have j := u.materials (m.station U F) rfl mb ok
  have l := u.lane (m.station U F) rfl mb
  refine ⟨(j.larger sFG).dry hx.age.choose_spec.sun (h.mono sFG)
    (r := fun _ => Set.univ) { l with fits := l.fits.mono fun _ t => t.enlarge sFG }
    (u.grows mb rfl) ok.ok, ?_⟩
  filter_upwards [j.plan] with i a t c
  obtain ⟨_,_,c⟩ := Finset.mem_biUnion.mp c
  obtain ⟨k,_,c⟩ := Finset.mem_biUnion.mp c
  exact (a.chip k).steps rfl _ c

lemma scout_seeds (L : Face) (hx : Primed U p s F m) (h : F.Sunray w) {R}
    (goal : ∀ φ, (bareSky x U F m).Works w 0 φ → IsSteps U φ → R φ) :
    (scout s F w).Seeds (m.station U L) (yearPolicy p m) R := by
  obtain ⟨d,a⟩ := hx.age
  refine (scout_supplies hx a.nonempty h).seeds ⟨_,a.decks.daybreak⟩
    (by change 0 < 5; decide) ?_
  intro b P mb ok
  obtain ⟨x,y⟩ := scout_ok hx a.nonempty h le_rfl mb ok
  exact goal _ x y

abbrev ray (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :
    Permit (x.machine m) :=
  fun w _ => (bareSky x U F m).Works w 0

lemma ray_white (hx : Primed U p s F m) (h : F.White w) : F.Sunray w := by
  refine ⟨h.supports,h.nonneg,?_⟩
  rintro rfl
  obtain ⟨a,ha⟩ := hx.age.choose_spec.nonempty
  obtain ⟨k,h⟩ := h.positive a.1 (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  exact (lt_irrefl (0 : ℚ)) h

theorem issues (hx : Primed U p s F m) {hi : Qty → Prop}
    (h : F.White w) (wide : hi w)
    (mono : ∀ {x w}, hi x → F.supports w → 0 ≤ w → hi (x+w)) :
    Issues (m.station U F) hi (ray x U F m) := by
  refine ⟨hx.age.choose_spec.nonempty,mono,fun A ha => ?_⟩
  obtain ⟨_,_,_,_,_,⟨v,t⟩,e,f⟩ :=
    scout_seeds F hx (ray_white hx h) (fun _ => And.intro) ManyRoles.univ ha
  exact ⟨_,_,_,v.2.1,v,wide,e.before,t,f.apart⟩


variable {J : Type} {T : Theme J} {y : Years K T}
variable {V : UFrame J} {n : T.Records} {q : y.Buttons}
variable [Serre.Available.{0}]
variable {L D : Face} {B : Bight (x.harbor U L m) (y.harbor V D n)}

theorem Mirror.paired_dry (mir : Mirror B (yearPolicy p m) (yearPolicy q n))
    (hx : Primed U p s F m) (hy : Primed V q s G n)
    (sub : F ⊆ L) (sFG : F ⊆ G) (h : F.Sunray w) :
    Paired (n := w.height s + 1) B (ray x U F m w) (ray y V G n w) := by
  refine mir.paired (scout s F w) (fun _ g => expand g.2.1 sub)
    (scout_seeds L hx h (fun _ g _ => g)) ?_
  intro b P mb ok
  exact (scout_ok hy hx.age.choose_spec.nonempty h sFG mb ok).1

theorem Mirror.escorts_dry (mir : Mirror B (yearPolicy p m) (yearPolicy q n))
    (hx : Primed U p s F m) (hy : Primed V q s F n) (sub : F ⊆ L) :
    B.Escorts (bareSky x U F m) (bareSky y V F n) := by
  refine escorts_of_pairs _ _ (fun _ _ => id) ?_
  rintro w g ⟨h,rfl⟩
  exact ⟨_, mir.paired_dry hx hy sub le_rfl h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
