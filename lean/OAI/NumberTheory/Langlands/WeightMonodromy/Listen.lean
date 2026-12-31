module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vox
public import OAI.NumberTheory.Langlands.WeightMonodromy.MeterAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI

/-!
# Virtual readings in MT

We can hear a Vox on any MT value, since the value has finite
range and the voxel is natural on f.g. groups.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN MT AddGroup

namespace Echo

/-- Local package of reading and saturation laws. -/
class Console (B : Bank) : Prop where
  caliper : Caliper B.geo
  meter : MeterAPI B
  ok : B.OK
  finite : FiniteAPI B.geo
  tap : TapAPI B
  /-- Complete a reading over a given first value, when a length check
  ensures we have heard the full restriction on that value. -/
  complete {R S} [AddCommGroup R] [AddCommGroup S]
    (P : Echo B.geo (R × S)) (Q : Echo B.geo R)
    (le : Q.pull (.fst ..) ≤ P)
    (len : P.len ≤ Q.len + (P.pull (.inr ..)).len)
    {m : Model B} {u} (heard : m.Ear Q u) :
    ∃ v : Ω → S, m.Ear P (fun w => (u w, v w))

namespace Console
attribute [scoped instance] caliper meter ok finite tap
end Console
end Echo

variable {B : Bank} {R S A D : Type}
variable [AddCommGroup R] [AddCommGroup S]
variable [AddCommGroup A] [FG A] [AddCommGroup D] [FG D]
variable {m : Model B}

namespace MT.Model

/-- Convenience. -/
abbrev FloorTap {X : Type} (m : Model B) (u : Ω → X) : Prop :=
  m.Tap (fun _ => 0) u

lemma TypeOn.floor_tap {X : Type} {s} {u : Ω → X} (h : m.TypeOn s u) :
    m.FloorTap u := by
  simpa [patch] using h 0 le_rfl

/-- Listen to a Vox. -/
def Hears (m : Model B) (P : Vox B.geo R) (u : Ω → R) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : FG A) (i : A →+ R) (w : Ω → A),
    i ∘ w = u ∧ m.Ear (P.run i) w

variable {u v : Ω → R} {P Q : Vox B.geo R}

/-- A f.g. source for u; lift obtained by postprocessing alone. -/
lemma source_eq (h : Cyl u) (g g' : R →+ S) (e : g ∘ u = g' ∘ u) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : FG A) (i : A →+ R) (f : R → A),
      i ∘ f ∘ u = u ∧ g.comp i = g'.comp i := by
  classical
  let S := AddSubgroup.closure (Set.range u)
  have : Finite (Set.range u) := h.finite_range
  have : FG S := inferInstance
  let f (r) : S := if h : r ∈ S then ⟨r,h⟩ else 0
  refine ⟨_,_,this,S.subtype,f, funext fun w => by
    simp [f, show u w ∈ S from AddSubgroup.subset_closure ⟨w,rfl⟩], ?_⟩
  have h' : S ≤ (g-g').ker :=
    (AddSubgroup.closure_le _).mpr (by rintro _ ⟨w,rfl⟩; exact sub_eq_zero.mpr (congrFun e w))
  ext x
  exact sub_eq_zero.mp (h' x.property)

lemma source (h : Cyl u) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : FG A) (i : A →+ R) (f : R → A),
      i ∘ f ∘ u = u :=
  let ⟨_,_,fg,_,_,e,_⟩ := source_eq h (.id _) _ rfl
  ⟨_,_,fg,_,_,e⟩

lemma feed (h : m.FloorTap u) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : FG A) (i : A →+ R) (w : Ω → A),
      m.FloorTap w ∧ i ∘ w = u :=
  let ⟨_,_,fg,_,f,e⟩ := source h.cyl
  ⟨_,_,fg,_,_,h.map f,e⟩

lemma Hears.low (h : m.Hears P u) : m.FloorTap u :=
  let ⟨_,_,_,i,_,e,k⟩ := h; e ▸ k.low.map i

open scoped Echo.Console
variable [Echo.Console B]

open AddMonoidHom

lemma hears_run {w : Ω → A} (hw : m.FloorTap w) (i : A →+ R) :
    m.Hears P (i ∘ w) ↔ m.Ear (P.run i) w := by
  refine ⟨?_, fun h => ⟨_,_,_,_,_,rfl,h⟩⟩
  rintro ⟨D,_,_,j,v,e,k⟩
  have t := hw.pair k.low (.const _)
  obtain ⟨F,_,_,l,f,hl,eq⟩ :=
    source_eq t.cyl (j.comp (snd ..)) (i.comp (fst ..)) e
  have low := t.map f
  have eq' : j.comp ((snd _ _).comp l) = i.comp ((fst _ _).comp l) := eq
  have hv := (ear_pull (W := P.run j) (a := (snd _ _).comp l) low)
  have hw' := (ear_pull (W := P.run i) (a := (fst _ _).comp l) low)
  rw [← P.comp, eq', P.comp] at hv
  have he := hv.symm.trans hw'
  change m.Ear (P.run j) (Prod.snd ∘ (l ∘ f ∘ _)) ↔ m.Ear _ (Prod.fst ∘ (l ∘ f ∘ _)) at he
  rw [hl] at he
  exact he.mp k

lemma Hears.mono (h : m.Hears P u) (le : Q ≤ P) : m.Hears Q u := by
  obtain ⟨_,_,_,i,_,e,k⟩ := h
  exact ⟨_,_,_,_,_,e,k.mono (le i)⟩

lemma hears_bot : m.Hears ⊥ u ↔ m.FloorTap u := by
  refine ⟨Hears.low, fun h => ?_⟩
  obtain ⟨_,_,_,i,_,k,rfl⟩ := feed h
  exact (hears_run k i).mpr (ear_bot.mpr k)

lemma Hears.sup (h : m.Hears P u) (k : m.Hears Q u) : m.Hears (P ⊔ Q) u := by
  obtain ⟨_,_,_,i,_,t,rfl⟩ := feed h.low
  rw [hears_run t] at h k ⊢
  exact h.sup k

lemma hears_finset_sup {ι : Type*} (s : Finset ι) (P : ι → Vox B.geo R) (h : m.FloorTap u) :
    m.Hears (s.sup P) u ↔ ∀ i ∈ s, m.Hears (P i) u := by
  obtain ⟨_,_,_,_,_,k,rfl⟩ := feed h
  simp only [hears_run k, Vox.run_finset_sup, ear_finset_sup _ _ k]

lemma hears_pull (hu : m.FloorTap u) {P : Vox B.geo S} (i : R →+ S) :
    m.Hears (P.pull i) u ↔ m.Hears P (i ∘ u) := by
  obtain ⟨_,_,_,j,_,k,rfl⟩ := feed hu
  exact (hears_run k j).trans (hears_run k (i.comp j)).symm

lemma Hears.sub (h : m.Hears P u) (k : m.Hears P v) : m.Hears P (u-v) := by
  have t := h.low.pair k.low (.const _)
  have l := ((hears_pull t (fst ..)).mpr h).sup ((hears_pull t (snd ..)).mpr k)
  exact (hears_pull t _).mp (l.mono (P.pull_sub ..))

lemma Hears.add (h : m.Hears P u) (k : m.Hears P v) : m.Hears P (u+v) := by
  have t := h.low.pair k.low (.const _)
  have l := ((hears_pull t (fst ..)).mpr h).sup ((hears_pull t (snd ..)).mpr k)
  exact (hears_pull t _).mp (l.mono (P.pull_add ..))

lemma hears_zero (m : Model B) (P : Vox B.geo R) : m.Hears P 0 :=
  ⟨ℤ, inferInstance, inferInstance, 0, _, rfl, ear_const m _ 0⟩

end MT.Model

/-- Localized at cut s to height h. -/
def Vox.Lit (B : Bank) (P : Vox B.geo R) (s : Cut) (t : ℝ) :=
  Vox.Every fun i => Echo.Lit B (P.run i) s t

open scoped Echo.Console
variable [Echo.Console B]

open Analysis.Langlands.Square

lemma Vox.Lit.down {P Q : Vox B.geo R} {s t}
    (l : Lit B P s t) (le : Q ≤ P) : Lit B Q s t :=
  fun _ _ _ i => (l i).down (le i)

namespace MT.Model

variable {u : Ω → R} {P Q : Vox B.geo R} {s : Cut} {t : ℝ}

lemma hears_patch (h : m.Tap (patch s t) u) (l : Vox.Lit B P s t) : m.Hears P u := by
  obtain ⟨_,_,fg,i,f,e⟩ := source h.cyl
  have q := l i
  have low := h.mono (reg_patch q.meas _) (reg_const 0)
    (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => q.nonneg) x)
  rw [← e]
  exact ⟨_,_,fg,_,_,rfl,ear_of_patch (low.map f) (h.map f) q⟩

lemma TypeOn.hears (h : m.TypeOn s u) (l : Vox.Lit B P sᶜ t) : m.Hears P u := by
  exact hears_patch (h t (l (0 : ℤ →+ R)).nonneg) l

lemma hears_type (hu : m.FloorTap u) (l : Vox.Lit B P s t) (hs : Region s) :
    ∃ v, m.TypeOn s v ∧ m.Hears P (u-v) := by
  obtain ⟨A,_,_,i,w,k,rfl⟩ := feed hu
  let d := (P.run i).display
  have h := k.read (labOf d.carrier) d.map
  rw [Bank.shade_const] at h
  obtain ⟨x,hx,kx⟩ := TapAPI.split hs.meas h
  choose f hf using (P.run i).display_rep.surj
  let z := f ∘ x
  have hz : m.TypeOn s z := (Clear.typeOn hx hs).map f
  have hsub := (k.pair hz.floor_tap (.const _)).map (fun a => a.1 - a.2)
  have q := l i
  have hear : m.Ear (Echo.lamp B d.map s t) (w-z) := by
    apply (ear_lamp hsub).mpr
    simpa only [z, Pi.sub_apply, Function.comp_apply, map_sub, d, hf] using kx t q.nonneg
  have r := (hears_run (P := P) (w := w-z) hsub i).mpr
    (hear.mono (q.le_lamp (P.run i).display_rep.fits))
  refine ⟨_, hz.map i, ?_⟩
  simp only [Function.comp_def, Pi.sub_apply, map_sub] at r
  exact r

open AddMonoidHom

/-- Glue two values up to readings, if the Vox are disjoint
at a capturing probe. -/
lemma hears_glue {v : Ω → R} (hu : m.FloorTap u) (hv : m.FloorTap v)
    {j : A →+ R} (seen : (P ⊔ Q).Seen j)
    (disj : Disjoint (P.run j) (Q.run j)) :
    ∃ z, m.FloorTap z ∧ m.Hears P (z - u) ∧ m.Hears Q (z - v) := by
  obtain ⟨X,_,_,i,w,t,e⟩ := feed (hu.pair hv (.const _))
  let f := -((fst _ _).comp i)
  let g := -((snd _ _).comp i)
  let T := P.run (f.coprod j) ⊔ Q.run (g.coprod j)
  have len : T.len ≤ Echo.len (G := B.geo) (R := X) ⊥ + (T.pull (inr ..)).len := by
    dsimp only [T]
    rw [Echo.pull_sup, P.right, Q.right, Echo.len_bot, zero_add]
    apply (Echo.len_sup_le ..).trans
    apply (add_le_add (seen.down le_sup_left _) (seen.down le_sup_right _)).trans
    unfold Vox.size
    rw [← Echo.valuation, disj.eq_bot, Echo.len_bot, add_zero]
  obtain ⟨z,h⟩ := Echo.Console.complete T ⊥ (by rw [Echo.pull_bot]; exact bot_le)
    len (ear_bot.mpr t)
  refine ⟨j ∘ z, h.low.map (j ∘ Prod.snd), ?_, ?_⟩
  · have r := (hears_run (P := P) h.low (f.coprod j)).mpr (h.mono le_sup_left)
    convert r using 1
    ext a
    simp [f, show i (w a) = _ from congrFun e a, sub_eq_add_neg, add_comm]
  · have r := (hears_run (P := Q) h.low (g.coprod j)).mpr (h.mono le_sup_right)
    convert r using 1
    ext a
    simp [g, show i (w a) = _ from congrFun e a, sub_eq_add_neg, add_comm]

end MT.Model
end OAI.NumberTheory.Langlands.WeightMonodromy
