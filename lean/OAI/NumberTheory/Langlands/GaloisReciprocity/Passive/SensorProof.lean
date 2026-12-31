module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Cantrip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalEmit

/-! # Proof of the sensor API -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open Lab EN Digit ArithmeticIntersections.Meters

section
variable [Digit.API] {G : Geo finiteKit} [EmCore G]
  [∀ D, BTMetric (Em G D)] {p : Nat.Primes}
  {S : PhysicalModel p G} {ℓ m : ℕ} {T : ℝ}

private theorem ownOK (hs : S.Valid 1) (hm : 0 < m) (hT : 0 < T) :
    FamilyOK p p m T (sensor S p m T) := by
  unfold sensor
  simp only [↓reduceIte]
  have dig {D} (h : Killed p D) : S.read D (denShell p T m D) = anchor G D.lab T := by
    have h' := h.mono (dvd_pow_self p.val hm.ne')
    let : PPower p.val D := ⟨_,h'⟩
    exact (read_congr hs D (valid_den _ hT h') (den_digit _ hT h)).trans
      ((hs.laws D).anchor T)
  constructor
  · intro D h
    let : PPower p.val D := ⟨_,h⟩
    have v := valid_den m hT h
    exact ((hs.emulates D).caps v _ _).mpr ⟨by positivity, (den_betweenOn _ hm hT h).window v⟩
  · exact @dig
  · intro D h
    rw [dig h]
    exact (caps_anchor ..).mono hT.le le_rfl
  · intro D h
    let : PPower p.val D := ⟨_,h⟩
    exact ((hs.emulates D).em (valid_den m hT h)).emits
  · intro D E h k
    let : PPower p.val D := ⟨_,h⟩
    let : PPower p.val E := ⟨_,k⟩
    exact (congrArg (S.read (D.prod E)) (direct_den ..)).trans
      (hs.direct D E (valid_den m hT h) (valid_den m hT k))
  · intro D E e h
    let : PPower p.val D := ⟨_,h⟩
    exact (hs.project D E e (valid_den m hT h)).symm.trans
      (congrArg (S.read E) (project_den _ _ _ _ e.surjective))
  · intro K D E f h
    let : PPower p.val D := ⟨_,h⟩
    have k := h.of_injective f.i.addHom f.injective
    exact (hs.grades f (valid_den m hT h)).1.trans
      (congrArg (S.read K) (restrict_den _ hT k h _ f.injective))
  · intro K D E f h
    let : PPower p.val D := ⟨_,h⟩
    exact (hs.grades f (valid_den m hT h)).2.trans
      (congrArg (S.read E) (project_den _ _ _ _ f.surjective))
  · simp

private theorem ok (hs : S.Valid 1) (hm : 0 < m) (hT : 0 < T) :
    FamilyOK p ℓ m T (sensor S ℓ m T) := by
  by_cases he : p.val = ℓ
  · subst ℓ
    exact ownOK hs hm hT
  unfold sensor
  simp only [ite_eq_right he]
  have hle : T ≤ m * T := le_mul_of_one_le_left hT.le (by exact_mod_cast hm)
  exact
    { caps := fun _ => (caps_anchor ..).mono hT.le hle
      digit := fun _ => rfl
      cap := fun _ => (caps_anchor ..).mono hT.le le_rfl
      emits := fun _ => emits_anchor _ _ le_rfl
      prod := fun _ _ => anchor_prod ..
      iso := fun _ _ => push_anchor ..
      ker := fun f _ => congrArg Em.state (Em.ker_c (G := G) f T)
      quot := fun f _ => congrArg Em.state (Em.quot_c (G := G) f T)
      away := fun _ _ => rfl }

end

theorem sensorAPI [Digit.API] [EmCoreTheorem]
    (metric : ∀ (G : Geo finiteKit) [Control G] [Split G] (D), BTMetric (Em G D)) :
    SensorAPI := by
  constructor
  · intro p _ m T hT D h
    exact valid_den m hT h
  · intro p G _ _ S hs ℓ m T hm hT
    let : ∀ D, BTMetric (Em G D) := metric G
    exact ok hs hm hT
  · intro p ι _ D E A M m w c k H N T t₀ hT ht₀ hsafe C Y hY hi F hD hE
    classical
    let := Fintype.ofFinite ι
    obtain ⟨b,hb,hw⟩ := cantrip F hT ht₀ hsafe C Y hY hi hD hE
    refine ⟨_, fun t ht => ?_, hw⟩
    let : PPower p.val D := ⟨_,hD⟩
    let : PPower p.val E := ⟨_,hE⟩
    exact ⟨fun _ => valid_swing _ hT hD ht, fun {_ _} hr ho {f} hf hh =>
      moves_swing (b := b ∘ f) T F hT hD ht (fun i => (hb i).wRegOn hr ho hf hh)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
