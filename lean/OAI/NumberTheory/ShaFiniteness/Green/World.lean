module
public import OAI.NumberTheory.ShaFiniteness.Green.Embeddings
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.ShaFiniteness.Green.Number
public import OAI.NumberTheory.RankCircuits.EC.Extend

/-!
# Domain of summation and descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable {K L : Amb} {α : Type*}

@[simp] lemma v_wact (w : World) (g : AutC) (x) : (wact w g).v x = w.v (g x) := by
  cases w <;> rfl

lemma wact_mul (w : World) (g h : AutC) :
    wact w (g*h) = wact (wact w g) h := by cases w <;> rfl

@[simp] lemma wact_one (w : World) : wact w 1 = w := by cases w <;> rfl

lemma place_surjective (K : Amb) [NumberField K] : Function.Surjective (place K) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  rintro (v|⟨p,v⟩)
  · obtain ⟨e,he⟩ := extend_pair K.val.toRingHom v
    exact ⟨.inf e, congrArg Place.arch (RingHom.ext he)⟩
  · obtain ⟨e,he⟩ := extend_pair_Cp K.val.toRingHom v
    exact ⟨.fin e, congrArg (fun u => Place.fin ⟨p,u⟩) (RingHom.ext he)⟩

lemma place_abs (w : World) (x : K) :
    (place K w).abs x = w.v x := by cases w <;> rfl

lemma restrict_place (h : K ≤ L) (w : World) :
    restrictPlace (IntermediateField.inclusion h).toRingHom (place L w) = place K w := by
  cases w <;> rfl

lemma place_wact (w : World) (g : AutC) :
    place K (wact w g) = restrictPlace (K.equivMap g.toRingHom.toRatAlgHom).toRingHom
      (place (K.map g.toRingHom.toRatAlgHom) w) := by
  cases w <;> rfl

lemma place_eq_iff {w w'} :
    place K w = place K w' ↔ ∃ g, Fixes g K ∧ w = wact w' g := by
  constructor
  · cases w <;> cases w' <;> simp only [place,Place.arch.injEq,Place.fin.injEq]
    · rename_i e e'
      intro h
      refine ⟨e.trans e'.symm, fun x hx => ?_, by simp [wact]; ext x; simp⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun h ⟨x,hx⟩)
    · rintro ⟨⟩
    · rintro ⟨⟩
    · rename_i p e q e'
      simp only [Sigma.mk.injEq]
      rintro ⟨rfl,h⟩
      refine ⟨e.trans e'.symm, fun x hx => ?_, by simp [wact]; ext x; simp⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun (eq_of_heq h) ⟨x,hx⟩)
  · rintro ⟨g,hg,rfl⟩
    cases w' with
    | inf e => exact congrArg Place.arch (RingHom.ext fun x => congrArg e (hg _ x.property))
    | @fin p e =>
      exact congrArg (fun v => Place.fin ⟨p,v⟩) (RingHom.ext fun x => congrArg e (hg _ x.property))

lemma over_iff {f : World → α} :
    Over K f ↔ ∀ w g, Fixes g K → f (wact w g) = f w := by
  refine ⟨fun h w g hg => h (place_eq_iff.mpr ⟨g,hg,rfl⟩), fun h w w' hww' => ?_⟩
  obtain ⟨g,hg,rfl⟩ := place_eq_iff.mp hww'
  exact h _ _ hg

lemma over_place (f : Place K → α) : Over K (fun w => f (place K w)) :=
  fun _ _ h => congrArg f h

lemma Over.mono {f : World → α} (hf : Over K f) (h : K ≤ L) : Over L f :=
  over_iff.mpr fun w g hg => over_iff.mp hf w g (hg.mono h)

/-- Predicate transport between cofinite places and cofinite primes. -/
lemma cofinite_place_iff [NumberField K] {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, P (place K (.fin e)) := by
  rw [cofinite_place, cofinite_finPlace]
  apply eventually_congr (Eventually.of_forall _)
  intro p
  refine ⟨fun h e => h _, fun h v => ?_⟩
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨e,he⟩ := extend_pair_Cp K.val.toRingHom v
  have hv : e.toRingHom.comp K.val.toRingHom = v := RingHom.ext he
  rw [← hv]
  exact h e

def liftWorld [NumberField K] (v : Place K) : World :=
  (place_surjective K v).choose

@[simp] lemma place_liftWorld [NumberField K] (v : Place K) :
    place K (liftWorld v) = v := (place_surjective K v).choose_spec

lemma Over.lift_place [NumberField K] {f : World → α} (hf : Over K f) (w) :
    f (liftWorld (place K w)) = f w := hf (place_liftWorld _)

namespace WFinite

lemma place [NumberField K] {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    WFinite (fun w => f (place K w)) :=
  ⟨⟨K,inferInstance,over_place f⟩, cofinite_place_iff.mp hf⟩

variable {f g : World → ℝ}

lemma lift_cofinite (hf : WFinite f) [NumberField K] (hK : Over K f) :
    ∀ᶠ v : Place K in cofinite, f (liftWorld v) = 0 := by
  rw [cofinite_place_iff]
  simp_rw [hK.lift_place]
  exact hf.fin

lemma wact (hf : WFinite f) (e : AutC) : WFinite (fun w => f (wact w e)) := by
  obtain ⟨K,_,hK⟩ := hf.field
  refine ⟨⟨K.map e.toRingHom.toRatAlgHom,inferInstance,fun w w' h => hK ?_⟩,
    hf.fin.mono fun _ h _ => h _⟩
  rw [place_wact,place_wact,h]

lemma congr (hf : WFinite f) (h : ∀ w, f w = g w) : WFinite g := funext h ▸ hf

lemma zero : WFinite (fun _ => 0) :=
  ⟨⟨⊥,inferInstance,fun _ _ _ => rfl⟩, Eventually.of_forall fun _ _ => rfl⟩

lemma field₂ (hf : WFinite f) (hg : WFinite g) :
    ∃ K : Amb, NumberField K ∧ Over K f ∧ Over K g := by
  obtain ⟨K,_,hK⟩ := hf.field
  obtain ⟨L,_,hL⟩ := hg.field
  exact ⟨K ⊔ L,inferInstance,hK.mono le_sup_left,hL.mono le_sup_right⟩

lemma map₂ (hf : WFinite f) (hg : WFinite g) (op : ℝ → ℝ → ℝ) (h : op 0 0 = 0) :
    WFinite (fun w => op (f w) (g w)) := by
  obtain ⟨K,_,hf',hg'⟩ := hf.field₂ hg
  refine ⟨⟨K,inferInstance,fun _ _ h => congrArg₂ op (hf' h) (hg' h)⟩,?_⟩
  filter_upwards [hf.fin,hg.fin] with p hf hg e
  rw [hf,hg,h]

lemma add (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w + g w) :=
  hf.map₂ hg (· + ·) (by simp)

lemma sub (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w - g w) :=
  hf.map₂ hg (· - ·) (by simp)

lemma max (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w ⊔ g w) :=
  hf.map₂ hg (· ⊔ ·) (by simp)

lemma min (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w ⊓ g w) :=
  hf.map₂ hg (· ⊓ ·) (by simp)

lemma mul (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w * g w) :=
  hf.map₂ hg (· * ·) (by simp)

lemma neg (hf : WFinite f) : WFinite (fun w => -f w) :=
  hf.map₂ hf (fun x _ => -x) (by simp)

lemma const_mul (hf : WFinite f) (a : ℝ) : WFinite (fun w => a * f w) :=
  hf.map₂ hf (fun x _ => a*x) (by simp)

lemma mul_const (hf : WFinite f) (a : ℝ) : WFinite (fun w => f w * a) :=
  hf.map₂ hf (fun x _ => x*a) (by simp)

lemma sum {ι : Type*} {f : ι → World → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, WFinite (f i)) :
    WFinite (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    exact hf.1.add (ih hf.2)

end WFinite

end OAI.NumberTheory.ShaFiniteness
