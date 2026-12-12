module

public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Basic
import OAI.NumberTheory.Transcendence.Deep.TrayEff.Compile

/-!
# Effective universal tray

The representation on the universal tray (see Basic) uses evaluation.
We have:

* effective operations, by functoriality;
* semidecision of the atomic predicates, as we can evaluate in an
  effective weakly universal model;
* enumeration, closing generator sets under the partial operations
  (now that we can semidecide the domains).

Discharges `EffectiveU`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Effective

open Tray UnivTray

namespace EffectiveU

/-! ## Enumeration -/

namespace Enum

@[local effect] lemma enum_range :
    Can (ALL (α β : Type) [ERep α] [ERep β], enumerate α ⟶ₑ
      INPUT f : α → β, enumerate (Set.range f)) := by
  eff_intro' α β f
  eff_enum fun x : α => ⟨f x, x, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩
  · eff
  · eff

@[local effect] lemma enum_singleton :
    Can (ALL (α : Type) [ERep α], INPUT a : α, enumerate ({a} : Set α)) := by
  eff_intro' α a
  rw [show ({a} : Set α) = Set.range (fun _ : Unit => a) by simp]
  eff

@[local effect] lemma enum_union :
    Can (ALL (α : Type) [ERep α] (s t : Set α),
      enumerate s ⟶ₑ enumerate t ⟶ₑ enumerate (↥(s ∪ t))) := by
  eff_intro' α s t
  eff_enum Sum.elim (fun x : s => ⟨x.val, Or.inl x.property⟩)
    (fun x : t => ⟨x.val, Or.inr x.property⟩)
  · rintro ⟨x, h|h⟩
    · exact ⟨.inl ⟨x, h⟩, rfl⟩
    · exact ⟨.inr ⟨x, h⟩, rfl⟩
  · eff
  · eff

lemma enum_cover :
    Can (ALL (α : Type) [ERep α] (s : ℕ → Set α)
        (_ : ∀ x, ∃ n, x ∈ s n),
      (INPUT n, enumerate (s n)) ⟶ₑ enumerate α) := by
  eff_intro' α s h
  eff_enum fun x : Σ n, s n => x.2.val
  · intro x; obtain ⟨n, hn⟩ := h x; exact ⟨⟨n, x, hn⟩, rfl⟩
  · eff
  · eff

section
variable {T : Tray.{0}}

abbrev ZeroAt (r : Set T) := {x : T.deg0 // (x : T) ∈ r}
abbrev JAt (r : Set T) := {x : ZeroAt r // x.val.val ∈ T.F 1}
abbrev asJ {r : Set T} (x : JAt r) : T.J := ⟨x.val.val, x.property⟩

def gamma (n : ℕ) (δ : T.J) : T := T.pd n δ.val

def liftUnit (a b : T.deg0) (h : a * b = 1) : T.log.M :=
  T.isLog.unit ⟨a, b, h, mul_comm _ _ |>.trans h⟩

open Set

/-- Apply one operation. -/
def stepR (r : Set T) (s : Set T.log.M) : Set T :=
  ({0} ∪ {1}) ∪
  ((range (fun x : r × r => x.1.val + x.2.val) ∪ range (fun x : r => -x.val) ∪
    range (fun x : r × r => x.1.val * x.2.val)) ∪
   (range (fun x : r => T.sign x.val) ∪ range (fun x : r => T.d x.val))) ∪
  ((range (fun x : ℕ × JAt r => gamma x.1 (asJ x.2)) ∪
    range (fun x : JAt r => (T.invOneAdd (asJ x)).val)) ∪
   (range (fun m : s => (T.log.α m.val).val) ∪ range (fun m : s => T.dlog m.val)) ∪
   range (fun p : {x : s × s // T.redM x.1.val = T.redM x.2.val} => (T.ratio p.property).val.val))

def stepM (r : Set T) (s : Set T.log.M) : Set T.log.M :=
  {1} ∪ range (fun x : s × s => x.1.val * x.2.val) ∪
  range (fun x : {y : ZeroAt r × ZeroAt r // y.1.val * y.2.val = 1} =>
    liftUnit _ _ x.property)

end

local macro "ET " T:ident ", " t:term : term =>
  `(ALL ($T:ident : Tray.{0}) [ERep $T] [ERep ($T).log.M],
    trayOps $T ⟶ₑ tests $T ⟶ₑ $t)

@[local effect] lemma enumZero :
    Can (ET T, ALL r : Set T, enumerate r ⟶ₑ enumerate (ZeroAt r)) := by
  eff_intro' T r
  eff_enum fun x : {y : r // y.val ∈ T.deg 0} =>
    ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  · intro x; exact ⟨⟨⟨x.val.val, x.property⟩, x.val.property⟩, rfl⟩
  · eff
  · eff

@[local effect] lemma can_gamma :
    Can (ET T, getE (gamma (T := T))) := by
  eff_intro' T +h +_ n x
  eff_apply h eff_snd eff_snd eff_fst n x.val x.property <;> eff

@[local effect] lemma can_liftUnit :
    Can (ET T, INPUT a b : T.deg0, ALL h, getE (liftUnit a b h)) := by
  eff_intro' T +g +_ a b h
  eff_apply g eff_snd eff_snd eff_snd eff_snd eff_fst ⟨a, b, h, (mul_comm _ _).trans h⟩
  · eff_change getE a; eff
  · eff_change getE b; eff

@[local effect] lemma enumStep :
    Can (ET T, ALL (r : Set T) (s : Set T.log.M),
      enumerate r ⟶ₑ enumerate s ⟶ₑ
      (enumerate (stepR r s) ∧ₑ enumerate (stepM r s))) := by
  unfold stepR stepM asJ
  eff

section

variable {T : Tray.{0}} (r : Set T) (s : Set T.log.M)

def stages : ℕ → Set T × Set T.log.M
  | 0 => (r, s)
  | n+1 =>
    let a := (stages n).1
    let b := (stages n).2
    (a ∪ stepR a b, b ∪ stepM a b)

lemma mono : Monotone (stages r s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stages]
  exact ⟨Set.subset_union_left, Set.subset_union_left⟩

def allR : Set T := {x | ∃ n, x ∈ (stages r s n).1}

def allM : Set T.log.M := {x | ∃ n, x ∈ (stages r s n).2}

variable {r s}

lemma pairR {x y} (hx : x ∈ allR r s) (hy : y ∈ allR r s) :
    ∃ n, x ∈ (stages r s n).1 ∧ y ∈ (stages r s n).1 := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨max i j, (mono _ _ (le_max_left ..)).1 hi, (mono _ _ (le_max_right ..)).1 hj⟩

lemma pairM {x y} (hx : x ∈ allM r s) (hy : y ∈ allM r s) :
    ∃ n, x ∈ (stages r s n).2 ∧ y ∈ (stages r s n).2 := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨max i j, (mono _ _ (le_max_left ..)).2 hi, (mono _ _ (le_max_right ..)).2 hj⟩

lemma addR (n : ℕ) {x} (h : x ∈ stepR (stages r s n).1 (stages r s n).2) :
    x ∈ allR r s := ⟨n+1, by rw [stages]; exact Or.inr h⟩

lemma addM (n : ℕ) {x} (h : x ∈ stepM (stages r s n).1 (stages r s n).2) :
    x ∈ allM r s := ⟨n+1, by rw [stages]; exact Or.inr h⟩

lemma closed : T.Closed (allR r s) (allM r s) where
  zero := by apply addR 0; left; left; left; rfl
  one := by apply addR 0; left; left; right; rfl
  add hx hy := by
    obtain ⟨n, hx, hy⟩ := pairR hx hy
    apply addR n; left; right; left; left; left
    exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), rfl⟩
  neg := by
    rintro _ ⟨n, h⟩
    apply addR n; left; right; left; left; right
    exact ⟨⟨_, h⟩, rfl⟩
  mul hx hy := by
    obtain ⟨n, hx, hy⟩ := pairR hx hy
    apply addR n; left; right; left; right
    exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), rfl⟩
  sign := by
    rintro _ ⟨n, h⟩
    apply addR n; left; right; right; left
    exact ⟨⟨_, h⟩, rfl⟩
  d := by
    rintro _ ⟨n, h⟩
    apply addR n; left; right; right; right
    exact ⟨⟨_, h⟩, rfl⟩
  dpow := by
    rintro k x hx ⟨n, h⟩
    apply addR n; right; left; left; left
    exact ⟨(k, ⟨⟨x, h⟩, hx⟩), rfl⟩
  inv := by
    rintro δ ⟨n, h⟩
    apply addR n; right; left; left; right
    exact ⟨⟨⟨δ.val, h⟩, δ.property⟩, rfl⟩
  oneM := by apply addM 0; left; left; rfl
  mulM hx hy := by
    obtain ⟨n, hx, hy⟩ := pairM hx hy
    apply addM n; left; right
    exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), rfl⟩
  alpha := by
    rintro _ ⟨n, h⟩
    apply addR n; right; left; right; left
    exact ⟨⟨_, h⟩, rfl⟩
  dlog := by
    rintro _ ⟨n, h⟩
    apply addR n; right; left; right; right
    exact ⟨⟨_, h⟩, rfl⟩
  unit {u} hx hy := by
    obtain ⟨n, hx, hy⟩ := pairR hx hy
    apply addM n; right
    exact ⟨⟨(⟨u.val, hx⟩, ⟨u.inv, hy⟩), u.val_inv⟩, rfl⟩
  ratio h hx hy := by
    obtain ⟨n, hx, hy⟩ := pairM hx hy
    apply addR n; right; right
    exact ⟨⟨(⟨_, hx⟩, ⟨_, hy⟩), h⟩, rfl⟩

lemma cover (h : T.Generates r s) :
    (∀ x, x ∈ allR r s) ∧ (∀ x, x ∈ allM r s) :=
  h closed (fun _ hx => ⟨0, hx⟩) (fun _ hx => ⟨0, hx⟩)

end

lemma via_gen :
    Can (ET T, ALL r s, ALL _ : T.Generates r s,
      enumerate r ⟶ₑ enumerate s ⟶ₑ
      (enumerate T ∧ₑ enumerate T.log.M)) := by
  eff_intro' T r s h
  eff_have : INPUT n, enumerate (stages r s n).1 ∧ₑ enumerate (stages r s n).2
  · eff_apply can_nat_induction
    · rw [stages]; eff
    · eff_intro n _
      rw [stages]; eff
  eff_split
  · eff_apply enum_cover _ (fun n => (stages r s n).1) (cover h).1
    eff
  · eff_apply enum_cover _ (fun n => (stages r s n).2) (cover h).2
    eff

lemma generates {R : Type} [CommRing R] {P : PLRing.{0,0}} {f : (basic R).res.Hom P}
    {T : Tray.{0}} (d : UData f T) (h : d.Generates) :
    T.Generates (Set.range (uScal d.base) ∪ Set.range (fun a => (d.x a : T)))
      (Set.range d.m) := by
  intro r s hc hr hs
  refine h hc hr (Set.union_subset (Set.range_subset_iff.mpr fun m => ?_) hs)
  let u := (basic_unit R m).unit
  have k : d.base.map m = T.isLog.unit (Units.map d.base.f0 u) :=
    T.isLog.eq_unit (d.base.comm m)
  rw [k]
  exact hc.unit (hr (Or.inl ⟨_, rfl⟩)) (hr (Or.inl ⟨_, rfl⟩))

lemma via_data :
    Can (ALL (R : Type) [CommRing R] [ERep R] (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (L : ℕ∞) (f : (basic R).res.Hom P) (T : Tray.{0}) [ERep T] [ERep T.log.M]
        (d : UData f T) (_ : d.Generates),
      uData L f ⟶ₑ payload d ⟶ₑ (enumerate T ∧ₑ enumerate T.log.M)) := by
  eff_intro' R P L f T d h
  eff_apply via_gen T _ _ (generates d h)
  all_goals eff

end Enum

/-! ## Operations -/

local macro "UPAR " R:ident ppSpace P:ident ppSpace L:ident ppSpace f:ident
    ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R]
      ($P:ident : PLRing.{0,0}) [ERep ($P).A] [ERep ($P).M]
      ($L:ident : ℕ∞) ($f:ident : (basic $R).res.Hom $P), $t)

@[local effect] lemma can_lift :
    Can (UPAR R P L f, ALL (T : Tray.{0}) [ERep T] [ERep T.log.M]
        (d : UData f T) (h : T.At L),
      evalOps d ⟶ₑ
      ((getE ⇑(U.lift d h).f ∧ₑ getE ⇑(U.lift d h).map) ∧ₑ
       (getE ⇑(U.lift d h).f0 ∧ₑ getE ⇑(U.lift d h).j))) := by
  eff_intro' R P L f T d h
  eff_split <;> eff_split <;> eff_intro (x, k)
  all_goals
    eff_apply k T d h
    eff

lemma ring_u :
    Can (UPAR R P L f, ringOps ((basic R).U L f)) := by
  eff_intro' R P L f
  eff_split
  · eff_split
    · eff_split
      · eff_intro' T d h; rw [map_zero]; eff
      · eff_intro' x y T d h; rw [map_add]; eff
    · eff_split
      · eff_intro' T d h; rw [map_one]; eff
      · eff_intro' x y T d h; rw [map_mul]; eff
  · eff_intro' x T d h; rw [map_neg]; eff

lemma eval_u :
    Can (UPAR R P L f, evalOps (U.data L f)) := by
  eff_intro' R P L f
  eff_split
  · eff_split
    · eff_split
      · eff_apply ring_u
      eff_split
      · eff_intro' x T d h
        rw [(U.lift d h).map_sign]
        eff
      · eff_intro' x T d h
        rw [(U.lift d h).map_d]
        eff
    eff_split
    · eff_split
      · eff_split
        · eff_intro' T d h; rw [map_one]; eff
        · eff_intro' x y T d h; rw [map_mul]; eff
      eff_split
      · eff_intro' m T d h
        eff_change getE ((U.lift d h).f0 (((basic R).U L f).log.α m))
        rw [← (U.lift d h).comm]
        eff
      · eff_intro' m T d h; rw [(U.lift d h).map_dlog]; eff
    eff_split
    · eff_intro' n x hx T d h
      eff_change getE ((U.lift d h).f0 (((basic R).U L f).pd n x))
      rw [(U.lift d h).map_dpow n hx]
      have k := ((U.lift d h).j ⟨x, hx⟩).property
      change (U.lift d h).f0 x ∈ T.J at k
      eff
    eff_split
    · eff_intro' x T d h
      eff_change getE ((U.lift d h).f0 (((basic R).U L f).invOneAdd x))
      rw [(U.lift d h).map_invOneAdd]
      eff
    eff_split
    · eff_intro' u T d h
      rw [(U.lift d h).map_unit]
      eff_have k : unitTask T
      · eff
      eff_apply k
      · eff_change getE ((U.lift d h).f0 u.val); eff
      · eff_change getE ((U.lift d h).f0 u.inv); eff
    · eff_intro' m n e T d h
      eff_change getE ((U.lift d h).j (((basic R).U L f).ratio e))
      rw [(U.lift d h).map_ratio]
      eff
  · eff_split
    · eff_intro' r T d h
      eff_change getE ((U.lift d h).f ((U.base L f).f r))
      rw [U.lift_base_f]
      eff_change getE (uScal d.base r)
      eff
    eff_split
    · eff_intro' a T d h
      eff_change getE ((U.lift d h).f0 (U.x L f a))
      rw [U.lift_x]
      eff
    · eff_intro' m T d h
      eff_change getE ((U.lift d h).map (U.m L f m))
      rw [U.lift_m]
      eff

/-! ## Tests -/

lemma tests_split :
    Can (ALL (S T : Tray) [ERep S] [ERep S.log.M] [ERep T] [ERep T.log.M]
        (φ : S.Hom T) (_ : ∃ ψ : T.Hom S, ψ.comp φ = .id S),
      tests T ⟶ₑ getE ⇑φ.f ⟶ₑ getE ⇑φ.map ⟶ₑ tests S) := by
  eff_intro' S T φ h
  obtain ⟨ψ, e⟩ := h
  have u : Function.LeftInverse ψ.f φ.f := Hom.congr_f e
  have t : Function.LeftInverse ψ.map φ.map := Hom.congr_map e
  eff_split
  · eff_split
    · eff_intro x y
      rw [← u.injective.eq_iff]; eff
    · eff_intro x y
      rw [← t.injective.eq_iff]; eff
  eff_split
  · eff_intro i x
    rw [show x ∈ S.deg i ↔ φ.f x ∈ T.deg i from
      ⟨φ.map_mem, fun k => u x ▸ ψ.map_mem k⟩]
    eff
  eff_split
  · eff_intro i x
    rw [show x ∈ S.F i ↔ φ.f x ∈ T.F i from
      ⟨φ.map_F, fun k => u x ▸ ψ.map_F k⟩]
    eff
  · eff_intro m n
    rw [show S.redM m = S.redM n ↔ T.redM (φ.map m) = T.redM (φ.map n) from
      ⟨φ.map_red_eq, fun k => by rw [← t m, ← t n]; exact ψ.map_red_eq k⟩]
    eff

lemma tests_u :
    Can (UPAR R P L f, uData L f ⟶ₑ tests ((basic R).U L f)) := by
  eff_intro' R P L f
  eff_obtain T d a m h := weak R P L f false
  · eff
  · eff
  eff_apply tests_split _ _ (U.lift d h.level)
  · obtain ⟨ψ, e⟩ := h.maps _ (U.data L f) (U.level L f) (by simp)
    exact ⟨ψ, by rw [U.comp_lift _ _ _ (U.level L f), e, U.lift_self]⟩
  all_goals eff

/-! ## Assembly -/

public theorem assemblyStep : EffectiveU where
  univ := by
    eff_intro' R P L f
    eff_have := eval_u R P L f
    eff_have := tests_u R P L f
    · eff
    eff_have := Enum.via_data R P L f _ (U.data L f) (U.generates L f)
    · eff
    · eff
    eff_change trayFrameData ((basic R).U L f) ∧ₑ
      getE (uScal (U.data L f).base) ∧ₑ getE (U.data L f).x
    eff

end EffectiveU
end OAI.NumberTheory.Transcendence.Effective
