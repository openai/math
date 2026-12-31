module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Toolbelt
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Hotel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Temper
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Excursion

/-!
# Excursions through the hotel

At a single source epoch a cruise supplies enough heated missions to
invoke the actual cache after flattening. Transfer the estimates to
source currency by the exchange lemma. Bookkeeping here includes
the compact volume parameter and uniform dial for all such cruises
with a common rate budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Vacuum Filter Emission Costume Kiln
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {P : Plate l E s} {q : Fuel}
  {I : Type} {U : UFrame I}

def envelope (h : Face) (B : ℝ) : ℝ := (max B 1)^h.slots.card + 1

section
open Finset
variable {h : Face} {B : ℝ}

/-- We budget only the slots in `h`. -/
lemma envelope_pos : 0 < envelope h B := by unfold envelope; positivity

lemma allowances (k : ℕ → ℝ)
    (l : ∀ j, k j ∈ Set.Icc (max B 1)⁻¹ (max B 1)) (Z) (s : Z ⊆ h.slots) :
    ∏ j ∈ Z, k j ∈ Set.Ioo (envelope h B)⁻¹ (envelope h B) := by
  have p : 0 < max B 1 := by positivity
  have t : (max B 1)^Z.card < envelope h B :=
    (pow_le_pow_right₀ (le_max_right ..) (card_le_card s)).trans_lt
      (lt_add_of_pos_right _ one_pos)
  constructor
  · refine ((inv_lt_inv₀ envelope_pos (by positivity)).mpr t).trans_le ?_
    rw [← inv_pow, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => (l _).1)
  · refine lt_of_le_of_lt ?_ t
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => ((inv_pos.mpr p).trans_le (l _).1).le) (fun _ _ => (l _).2)

abbrev Premium (B : ℝ) := ℕ → Set.Icc (max B 1)⁻¹ (max B 1)

def premiumOne (B : ℝ) : Premium B :=
  fun _ => ⟨1,inv_le_one_of_one_le₀ (le_max_right ..), le_max_right ..⟩

lemma within (b : 0 < B) (k : ℕ → ℝ) (l : ∀ j ∈ h.slots, k j ∈ Set.Icc B⁻¹ B) :
    ∃ p : Premium B, ∀ j ∈ h.slots, p j = k j :=
  ⟨fun j => if hj : j ∈ h.slots then
    ⟨k j, (inv_anti₀ b (le_max_left ..) |>.trans (l j hj).1),
      (l j hj).2.trans (le_max_left ..)⟩ else premiumOne B j,
    fun _ j => by simp [j]⟩

def cacheBook (V : Album) (B : ℝ) : Album where
  Θ := V.Θ × Premium B
  vol t := net (fun j => t.2 j) (V.vol t.1)
  center := (V.center,premiumOne B)
  continuous j := by
    refine Continuous.div ?_ ?_ ?_
    · exact (V.continuous j).comp (continuous_fst.fst.prodMk continuous_snd)
    · fun_prop
    · intro t
      exact ((show 0 < (max B 1)⁻¹ by positivity).trans_le (t.1.2 j).property.1).ne'

end

private lemma race_reindex {J : Type} {V : UFrame J} {T : Tray} {t : I → Tray}
    (z : T.Race U t) (r : V.Reindex U) :
    T.Race V (fun i => t (r i)) := by
  refine ⟨r.tendsto.eventually z.sync,z.flight.reindex r,?_⟩
  exact fun {x y} a b => ⟨fun l => ((z.lags a b).mp l).reindex r, fun l =>
    (Tray.lags_total a b (by rintro rfl; exact l.asymm l)).resolve_right fun m =>
      l.asymm (((z.lags b a).mp m).reindex r)⟩

/-- Context at a source deck epoch. -/
structure LaneRace {T : Theme I} (U : UFrame I) (m : T.Records)
    (h : Face) (R : Tray) (tray : I → Tray) : Prop where
  ci : U.CI
  race : R.Race U tray
  face : R.badges.face ⊆ h
  sound : ∀ᶠ i in U.f, (m i).Sound
  tray_eq : ∀ᶠ i in U.f, m.tray i = tray i

variable {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records} {f h g : Face} {r : I → Schedule S.clock}
  {c : Cruise P x v m y} {t : Terrain l y} {B : ℝ} {R : Tray} {tray : I → Tray}

lemma LaneRace.mask (z : LaneRace U m h R tray) :
    ∀ᶠ i in U.f, (m.tray i).badges = R.badges :=
  (z.tray_eq.and z.race.sync).mono fun _ ⟨e,s⟩ => by rw [e,s.badges]

namespace Cruise.Excursion

variable (z : LaneRace U m h R tray) (k : h ⊆ f)
  (j : c.Excursion q U R.badges f h r B t)
include z k j

lemma guest : Guest P (c.flat U) f c.target t c.width c.record R (fun w => tray w.1) := by
  have := z.ci
  have eq := (U.bindFst c.W).tendsto.eventually z.tray_eq
  refine ⟨?_,j.wide,eq⟩
  refine ⟨inferInstance,j.climate,j.fits,j.target,⟨_,one_pos,j.wide⟩,
    race_reindex z.race (U.bindFst c.W),z.face.trans k,?_,fun _ _ => rfl,?_⟩
  · filter_upwards [j.sound,eq] with w v e
    refine ⟨?_,le_rfl⟩
    change ({ c.record w with tray := tray ((U.bindFst c.W) w) }).Sound
    rw [← e]
    exact v
  · intro n
    filter_upwards [j.checks n,eq] with w c e S s
    change m.tray w.1 = tray w.1 at e
    exact c S (by rw [e]; exact s)

end Cruise.Excursion

/-- Paid-up return passage. -/
structure Return (c : Cruise P x v m y) (U : UFrame I) (R : Tray)
    (g : Face) (d : ℕ) (r : I → RateCard) (D : Dial) (u : Volume) : Prop where
  prices : R.Prices U r
  toast : Toast P (c.flat U) c.width c.record R g d (fun w => r w.1) D u
  small (A : Badges) : A ⊆ R.badges → A.Nonempty →
    Tendsto (fun w => c.distErr A w / c.width w / (r w.1).unit A) (c.flat U).f (𝓝 0)

theorem Hosts.back [SprintKit] {D : Dial} {V : Album} {L}
    (hosts : Hosts P q f g L D V) (pos : 0 < q.d)
    (z : LaneRace U m h R tray) (k : h ⊆ f)
    (j : c.Excursion q U R.badges f h r B t) (tl : t ∈ L) (b : 0 < B) :
    ∃ θ, Return c U R g q.d (fares q r tray)
      (temper D (B:=envelope h B) envelope_pos) ((cacheBook V B).vol θ) := by
  have e := j.guest z k
  obtain ⟨θ,w⟩ := hosts e tl
  obtain ⟨a,l,k⟩ := j.rate
  obtain ⟨p,hp⟩ := within b a k
  let actual := fares q c.targetSched (fun w => tray w.1)
  have ex : Exchange (c.flat U) R actual (fun w => fares q r tray w.1)
      (fun i => p i) (envelope h B) := by
    refine ⟨(e.day.sprint pos).1,fun i _ =>
        lt_of_lt_of_le (by positivity) (p i).property.1,?_,?_⟩
    · intro x hx
      have g := z.face (Finset.mem_image_of_mem _ hx)
      rw [hp x.slot (Finset.mem_image_of_mem _ g)]
      apply (l.lim _ g).congr
      intro w
      dsimp only [fares,actual,Fuel.rates]
      rw [mul_div_mul_left _ _ (q.swift_pos _).ne']
      rfl
    · intro Z s
      refine allowances _ (fun i => (p i).property) Z (s.trans ?_)
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image_of_mem _ (z.face (Finset.mem_image_of_mem _ hx))
  refine ⟨(θ,p),?_,⟨ex.heat w.steam,?_⟩,?_⟩
  · intro x hx y hy u v
    rw [← (U.bindFst c.W).map_eq, tendsto_map'_iff]
    exact ex.paid _ hx _ hy u v
  · intro n T A Y hd dt m ε mp ep
    filter_upwards [w.ashes T A Y hd dt m (ε/envelope h B) mp (div_pos ep envelope_pos),
      ex.costs (hd.sub ⊥)] with i w cost x f k
    refine (w x f k).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' envelope_pos).mpr cost.1) ep.le
  · intro A s ne
    have l := (j.small A s ne).div (ex.unit s) (ex.total_pos s).ne'
    rw [zero_div] at l
    apply l.congr'
    filter_upwards [(U.bindFst c.W).tendsto.eventually z.tray_eq] with w e
    change m.tray w.1 = tray w.1 at e
    simp only [Pi.div_apply,e]
    exact div_div_div_cancel_right₀ ((actual w).unit_pos A).ne' _ _

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
