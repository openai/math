module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Amplification
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.PricePreservation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Lattice
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Books on Stacks, and refocusing

`Stack` inherits the ShiftedLattice Book and its pricing, compatibly with W,
gates, tensor.

Also, `Stock.focus` exhibits the canonical identification when some
finite tray becomes part of the active register. In other words,
one may fix *any* finite choice of auxiliaries and treat that larger
register as the active register, without restricting generality for
points of the completed union, their W-disks, calls etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ShiftedLattice

variable {R D : Type 1} [GateSystem R] {A B : R}
  {X : R → Type*} [Wires X] {I J K : D → Type 1}

section Trade

variable [∀ A, Lattice (X A)] [∀ A, Book (X A)] [LatticeAction X]

lemma bills_run (g : A ⇝ B) : Bills (run (X := X) g) :=
  .mkZero (LatticeAction.vol_run g) (LatticeAction.run_sup g) (LatticeAction.run_inf g) (LatticeAction.run_shift g)

lemma bills_pack (y : X B) : Bills (fun x : X A => x ⊠ y) (vol y) :=
  ⟨fun _ => LatticeAction.vol_pack .., fun _ _ => LatticeAction.sup_pack ..,
   fun _ _ => LatticeAction.inf_pack .., fun _ _ => LatticeAction.shift_pack ..⟩

lemma bills_pack_left (x : X A) : Bills (fun y : X B => x ⊠ y) (vol x) := by
  simpa only [run_swap] using (bills_run swapG).after (bills_pack (A := B) x)

namespace Stock

class Free (S : Stock X D) : Prop where
  price (d : D) : vol (S.pad d) = 0

variable (S : Stock X D) [S.Free]

lemma patch_price (t : Layout S.reg I A) : vol (t.patch S.pad) = 0 := by
  induction t with
  | nil => exact LatticeAction.vol_vac
  | one => exact Free.price _
  | pair _ _ ih jh => rw [Layout.patch, LatticeAction.vol_pack, ih, jh, add_zero]

variable [Coherent R] [∀ A, MetricSpace (X A)] [IsometricGates X]

lemma trades : (S.flight I A).Trades := by
  intro s t h
  let r := Tray.ramp h
  rw [← S.patch_price r.more]
  exact (bills_run (assocG ⨟ idG ⨷ r.gate)).after (bills_pack ..)

variable [∀ A, Priced (X A)]

instance : Lattice (S.Stack I A) := ((S.port I A).books S.trades).choose

instance : Book (S.Stack I A) := ((S.port I A).books S.trades).choose_spec.choose

instance : Priced (S.Stack I A) := ((S.port I A).books S.trades).choose_spec.choose_spec.1

lemma bills_put (t : Tray S.reg I) : Bills (S.put (A := A) t) :=
  ((S.port I A).books S.trades).choose_spec.choose_spec.2 t

lemma bills_base : Bills (S.base (A := A) I) := by
  change Bills (fun x => S.put .nil (x ⊠ vac)) 0
  simpa only [LatticeAction.vol_vac] using
    (S.bills_put (A := A) (I := I) .nil).after (bills_pack vac)

lemma bills_move (f : Rename I J) : Bills (S.move (A := A) f) := by
  refine (S.port I A).bills S.bills_put (S.continuous_move f) ?_
  intro t
  rw [show (fun x => S.move f (S.port I A t x)) = S.put (t.map f) from
    funext (S.move_put f t)]
  exact S.bills_put _

lemma bills_gate (g : A ⇝ B) : Bills (S.gate (I := I) g) := by
  refine (S.port I A).bills S.bills_put (S.continuous_gate g) ?_
  intro t
  rw [show (fun x => S.gate g (S.port I A t x)) = fun x => S.put t (run (g ⨷ idG) x) from
    funext (S.gate_put g t)]
  exact (S.bills_put _).after (bills_run _)

variable {f : Rename I K} {g : Rename J K}

lemma bills_tensor (h : Separate f g) (y : S.Stack J B) :
    Bills (fun x : S.Stack I A => S.tensor h x y) (vol y) := by
  refine (S.port J B).induction (Bills.closed
    (fun x => (S.iso_tensor_left h x).continuous) continuous_vol) ?_ y
  intro t y
  refine (S.port I A).bills S.bills_put (S.iso_tensor_right h _).continuous ?_
  intro s
  change Bills (fun x => S.tensor h (S.put s x) (S.put t y)) (vol (S.put t y))
  simp only [S.tensor_put, (S.bills_put _).price_zero]
  exact (S.bills_put _).after ((bills_run _).after (bills_pack y))

lemma bills_tensor_left (h : Separate f g) (x : S.Stack I A) :
    Bills (S.tensor (B := B) h x) (vol x) := by
  refine (S.port I A).induction (Bills.closed
    (fun y => (S.iso_tensor_right h y).continuous) continuous_vol) ?_ x
  intro s x
  refine (S.port J B).bills S.bills_put (S.iso_tensor_left h _).continuous ?_
  intro t
  change Bills (fun y => S.tensor h (S.put s x) (S.put t y)) (vol (S.put s x))
  simp only [S.tensor_put, (S.bills_put _).price_zero]
  exact (S.bills_put _).after ((bills_run _).after (bills_pack_left x))

instance [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] [∀ A, WOrder (X A)] :
    WOrder (S.Stack I A) :=
  (S.port I A).wOrder S.w_put S.bills_put

end Stock
end Trade

namespace Tray

variable {r : D → R} (t : Tray r I)

/-- The complement of a finite tray in the supply. -/
abbrev Rest (d : D) : Type 1 := {i : I d // Sigma.mk d i ∉ t.slots}

abbrev dropIn : Rename t.Rest I := fun _ => .subtype _

lemma apart_rest (u : Tray r t.Rest) : t.Apart (u.map t.dropIn) := by
  rw [Apart, slots_map, Multiset.disjoint_left]
  intro x hx hx'
  obtain ⟨⟨d,i⟩, -, rfl⟩ := Multiset.mem_map.mp hx'
  exact i.property hx

abbrev plus (u : Tray r t.Rest) : Tray r I :=
  t.pair _ (t.apart_rest u)

lemma plus_monotone : Monotone t.plus :=
  fun _ _ h => add_le_add (le_refl t.slots) (le_def.mp (map_le t.dropIn h))

lemma plus_cofinal (s : Tray r I) : ∃ u, s ≤ t.plus u := by
  have aux (b : Multiset (Sigma I)) : ∃ u, b ⊆ (t.plus u).slots := by
    induction b using Multiset.induction with
    | empty => exact ⟨nil, Multiset.zero_subset _⟩
    | cons x b ih =>
      obtain ⟨u,hu⟩ := ih
      by_cases h : x ∈ t.slots
      · exact ⟨u, Multiset.cons_subset.mpr ⟨Multiset.mem_add.mpr (.inl h), hu⟩⟩
      let v := one (r := r) (I := t.Rest) (d := x.1) ⟨x.2,h⟩
      obtain ⟨w,wu,wv⟩ := exists_ge_ge u v
      have hx : x ∈ (t.plus v).slots := by
        rw [plus, slots_pair, slots_map, slots_one, Multiset.map_singleton]
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
      exact ⟨w, Multiset.cons_subset.mpr
        ⟨Multiset.subset_of_le (le_def.mp (t.plus_monotone wv)) hx,
         fun _ h' => Multiset.subset_of_le (le_def.mp (t.plus_monotone wu)) (hu h')⟩⟩
  obtain ⟨u, hu⟩ := aux s.slots
  exact ⟨u, (Multiset.le_iff_subset s.nodup_slots).mpr hu⟩

lemma infinite_rest (d) [Infinite (I d)] : Infinite (t.Rest d) := by
  have fin : (Sigma.mk d ⁻¹' {x | x ∈ t.slots}).Finite :=
    t.slots.finite_toSet.preimage (by intro _ _ _ _ h; simpa using h)
  exact Set.infinite_coe_iff.mpr fin.infinite_compl

end Tray

namespace Stock

variable [Coherent R] [∀ A, MetricSpace (X A)] [IsometricGates X]
  (S : Stock X D) (t : Tray S.reg I)

def tossStage (u : Tray S.reg t.Rest)
    (x : X ((A ◇ t.reg) ◇ u.reg)) : S.Stack I A :=
  S.put (t.plus u) (run assocG x)

lemma toss_compat : (S.flight t.Rest (A ◇ t.reg)).Compat (S.tossStage t) := by
  intro u v h x
  obtain ⟨p⟩ := Tray.ramp_exists h
  change S.put (t.plus v) (run assocG (Tray.pad S.pad (s := u) (t := v) h x)) =
    S.put (t.plus u) (run assocG x)
  have turn := (Layout.Turn.assoc ..).seq ((Layout.Turn.refl t.box).par
    (p.turn.map t.dropIn))
  rw [← S.put_pad (t.plus_monotone h), p.pad_eq S.pad, Tray.pad_eq _ _ _ turn, Layout.patch_map]
  congr 1
  circuit

def toss : S.Stack t.Rest (A ◇ t.reg) → S.Stack I A :=
  (S.port t.Rest _).lift (S.tossStage t)

lemma tossStage_iso (u : Tray S.reg t.Rest) : Isometry (S.tossStage (A := A) t u) :=
  (S.put_iso _).comp (isometry_run _)

lemma toss_put (u : Tray S.reg t.Rest) (x : X ((A ◇ t.reg) ◇ u.reg)) :
    S.toss t (S.put u x) = S.put (t.plus u) (run assocG x) :=
  (S.port t.Rest _).lift_land_iso (S.toss_compat t) (S.tossStage_iso t) _ _

lemma toss_iso : Isometry (S.toss (A := A) t) :=
  (S.port t.Rest _).lift_iso (S.toss_compat t) (S.tossStage_iso t)

lemma toss_surjective : Function.Surjective (S.toss (A := A) t) := by
  intro x
  change x ∈ Set.range _
  refine (S.port I A).induction (S.toss_iso t).isClosedEmbedding.isClosed_range ?_ x
  intro s y
  obtain ⟨u,h⟩ := t.plus_cofinal s
  refine ⟨S.put u (run (invG assocG) (Tray.pad S.pad h y)), ?_⟩
  rw [S.toss_put, run_inv', S.put_pad]

/-- Canonical identification after regarding some slots as active. -/
def focus : S.Stack t.Rest (A ◇ t.reg) ≃ᵢ S.Stack I A where
  toEquiv := Equiv.ofBijective _ ⟨(S.toss_iso t).injective, S.toss_surjective t⟩
  isometry_toFun := S.toss_iso t

lemma focus_put (u : Tray S.reg t.Rest) (x : X ((A ◇ t.reg) ◇ u.reg)) :
    S.focus t (S.put u x) = S.put (t.plus u) (run assocG x) := S.toss_put t u x

lemma focus_base (x : X (A ◇ t.reg)) :
    S.focus t (S.base t.Rest x) = S.put t x := by
  rw [base, S.focus_put, ← S.put_pad (Tray.left_le_pair (t.apart_rest .nil)) x, Tray.pad_pair]
  rfl

lemma bills_focus [∀ A, Lattice (X A)] [∀ A, Book (X A)] [LatticeAction X] [∀ A, Priced (X A)]
    [S.Free] : Bills (S.focus (A := A) t) := by
  refine (S.port t.Rest _).bills S.bills_put (S.focus t).continuous ?_
  intro u
  change Bills (fun x => S.focus t (S.put u x))
  simp only [focus_put]
  exact (S.bills_put _).after (bills_run _)

lemma w_focus [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] :
    WMap (S.focus (A := A) t) := by
  refine (S.port t.Rest _).wMap S.w_put (S.focus t).continuous ?_
  intro u
  change WMap (fun x => S.focus t (S.put u x))
  simp only [focus_put]
  exact (S.w_put _).comp (PreservesInterpolation.wMap_run _)

lemma tensor_put_base {f : Rename I K} {g : Rename J K} (h : Separate f g)
    (x : X (A ◇ t.reg)) (y : X B) :
    S.tensor h (S.put t x) (S.base J y) =
      S.put (t.map f) (run (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) (x ⊠ y)) := by
  rw [base, S.tensor_put, ← S.put_pad (Tray.left_le_pair (h.apart t .nil)), Tray.pad_pair]
  congr 1
  change run weaveG (x ⊠ y ⊠ vac) =
    run assocG (run (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) (x ⊠ y) ⊠ vac)
  unfold weaveG wakeG
  circuit

end Stock

abbrev EmptySupply (D : Type 1) (_ : D) := PEmpty.{2}

def Rename.vacant : Rename (EmptySupply D) I := fun _ => .ofIsEmpty

lemma vacate : Separate (.refl I) (.vacant) := fun _ _ j => PEmpty.elim j

namespace Stock

variable [Coherent R] [∀ A, MetricSpace (X A)] [IsometricGates X] (S : Stock X D)

def adjoin (x : S.Stack I A) (y : X B) : S.Stack I (A ◇ B) :=
  S.tensor vacate x (S.base _ y)

lemma adjoin_base (x : X A) (y : X B) :
    S.adjoin (S.base I x) y = S.base I (x ⊠ y) := S.tensor_base vacate x y

lemma adjoin_put (t : Tray S.reg I) (x : X (A ◇ t.reg)) (y : X B) :
    S.adjoin (S.put t x) y =
      S.put t (run (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) (x ⊠ y)) := by
  rw [adjoin, S.tensor_put_base, ← S.move_put, S.move_refl]

lemma adjoin_iso (y : X B) : Isometry (fun x : S.Stack I A => S.adjoin x y) :=
  S.iso_tensor_right vacate _

lemma bills_adjoin [∀ A, Lattice (X A)] [∀ A, Book (X A)] [LatticeAction X] [∀ A, Priced (X A)]
    [S.Free] (y : X B) :
    Bills (fun x : S.Stack I A => S.adjoin x y) (vol y) := by
  rw [← (S.bills_base (I := EmptySupply D)).price_zero y]
  exact S.bills_tensor vacate _

lemma w_adjoin [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] (y : X B) :
    WMap (fun x : S.Stack I A => S.adjoin x y) :=
  wFixed (S.w_tensor vacate) _

end Stock
end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
