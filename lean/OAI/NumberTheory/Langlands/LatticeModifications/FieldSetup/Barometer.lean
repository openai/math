module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Timing
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.YearWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ring
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Geometry for weather
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple

open Filter Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {J I : Type}

variable (M : S.Maple J) (r : l.Rigging J I) (i : I)

structure Barometer (f : Face) (u : Col → S.clock.Color)
    (t : Terrain l (fun _ => r.nest.shape)) : Prop where
  reads : r.Reads M i
  chamber (c) (h : c ∈ f) :
    Ordered p r.nest.shape (t.side c) (t.colors c)
  shift (c) (h : c ∈ f) :
    t.colors c = S.clock.shift ((M.ink 1).shear (r.stop i (t.side c))) (u c)
  low (c) (h : c ∈ f) : (M.ink 1).Trimmed (u c)

variable {M r i} {f : Face} {u : Col → S.clock.Color}
    {t : Terrain l (fun _ => r.nest.shape)}

lemma Barometer.times (b : M.Barometer r i f u t) (c : Col) (h : c ∈ f) :
    (M.ink 1).Times (r.stop i (t.side c)) (u c) (t.colors c) :=
  ⟨b.reads.step,b.shift c h,subset_closure (b.chamber c h)⟩

variable (M)

lemma shear_fold (r : l.Rigging J I) (i : I) (s : Bool)
    (h : r.x i = 1) (f : Fold S.Leg) (e : r.k i = f.turn) :
    (M.ink 1).shear (r.stop i s) = -f.lag p := by
  funext a
  simp [Ledger.shear, Ledger.time, Ledger.assign, Fold.lag, h, e]
  cases (M.ink 1).packet a <;> simp

variable {M}
variable [HaveKinematics]

lemma Barometer.still (b : M.Barometer r i f u t) :
    M.Still f (fun c => S.dial (u c)) :=
  fun c h v => (b.times c h).staticDial (b.low c h) v

lemma Barometer.weather (b : M.Barometer r i f u t)
    {K : Type} {q : Filter K}
    {T : K → Terrain l (fun _ => r.nest.shape)} {θ : K → J → Cyc.K p}
    (same : ∀ c ∈ f, ∀ᶠ j in q, (T j).side c = t.side c ∧ (T j).colors c = t.colors c)
    (contact : ∀ c ∈ f, ∀ᶠ j in q, r.Contact M i (t.side c) (θ j) ((T j).venue.tag c.1)) :
    M.Weather f (fun c => S.dial (u c)) r i q T θ where
  reads := b.reads
  at_col c h := by
    refine ⟨_,_,(b.times c h).atDial,?_⟩
    filter_upwards [same c h,contact c h] with i a z
    exact ⟨a.1,a.2,z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {J : Type} (L : S.Ledger J) {u : S.clock.Color}


lemma trimmed_of_shift (r : S.Leg → ℝ)
    (h : ∀ a, L.packet a = none → r a = 0)
    (pos : ∀ a, 0 < S.clock.shift r u a) :
    L.Trimmed u := by
  intro a ha
  specialize pos (S.clock.first (.inl a))
  change 0 < u _ + r a at pos
  rw [h a ha,add_zero] at pos
  exact le_trans (by norm_num [shutter]) pos.le
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
