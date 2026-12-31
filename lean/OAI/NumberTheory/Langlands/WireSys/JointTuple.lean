module

public import OAI.NumberTheory.Langlands.AmplificationAndReversal

/-!
# Tuple interpretation of triangle tests

On any finite list of wires (colored for connectors), local triangle
tests suffice for the placed edges to have a joint reading. We exhibit
it via an anchor position of maximal color, with the edge `i,j` read as
`g i * (g j)⁻¹`. For a splitting the `g i` may instead read the splitting
labels themselves.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac
open Ctx Meter

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {G : Type*} [MeasurableSpace G] [Group G]

variable {A : Type} {Z : Ctx A}

abbrev pairAt {i j : Z.pos} (h : i ≠ j) :=
  (Ctx.Emb.leaf Z i).join (Ctx.Emb.leaf Z j) (fun _ _ => h)

section Readings

variable [LinearOrder A] (L : A → C)
  (p : ∀ a b, a ≤ b → S.Label (L a ⊗ₒ L b) G)

open Classical in
def onPair (i j : Z.pos) (h : Z.lab i ≤ Z.lab j) : S.Label (Z.eval L) G :=
  if hij : i ≠ j then (p _ _ h).place (pairAt hij) L else 1

variable [MeasurableMul₂ G] [MeasurableInv G]
variable (ht : ∀ a b c (h : a ≤ b) (k : b ≤ c),
  S.Triangle _ _ _ (p a b h) (p b c k) (p a c (h.trans k)))
variable (hx : ∀ a, 0 < S.mass (L a))
include ht hx

private theorem rev {a b : A} (h : a ≤ b) (k : b ≤ a) :
    (p a b h).place (Iso.braid (leaf a) (leaf b)).emb L = (p b a k)⁻¹ := by
  have e := h.antisymm k
  subst b
  rw [place_braid]
  exact IsCocycle.reversal ⟨hx a, ht a a a h h⟩

theorem onPair_triangle (i j k : Z.pos) (h : Z.lab i ≤ Z.lab j) (g : Z.lab j ≤ Z.lab k) :
    (onPair L p i j h).HasMul (onPair L p j k g) (onPair L p i k (h.trans g)) := by
  by_cases hij : i = j
  · subst j
    rw [onPair, dite_eq_right (not_not.mpr rfl)]
    exact one_hasMul _
  by_cases hjk : j = k
  · subst k
    rw [show onPair L p j j g = 1 by rw [onPair, dite_eq_right (not_not.mpr rfl)]]
    exact hasMul_one _
  rw [onPair, dite_eq_left hij, onPair, dite_eq_left hjk]
  by_cases hik : i = k
  · subst k
    rw [onPair, dite_eq_right (not_not.mpr rfl)]
    have e : (Iso.braid ..).emb.trans (pairAt hjk) = pairAt hij :=
      Ctx.Emb.ext (by rintro (_ | _) <;> rfl)
    rw [← e, ← place_place, rev L p ht hx h g, place, push_inv]
    exact inv_hasMul _
  rw [onPair, dite_eq_left hik]
  let t := (Ctx.Emb.leaf Z i).join (pairAt hjk) (by
    rintro _ (_ | _)
    · exact hij
    · exact hik)
  have m := ht _ _ _ h g
  let x := leaf (Z.lab i)
  let y := leaf (Z.lab j)
  let z := leaf (Z.lab k)

  have e : (Ctx.Emb.pair (.refl x) (.inl y z)).trans t = pairAt hij :=
    Ctx.Emb.ext (by rintro (_ | _) <;> rfl)
  have f : (Ctx.Emb.inr x (y.pair z)).trans t = pairAt hjk :=
    Ctx.Emb.ext (by rintro (_ | _) <;> rfl)
  have d : (Ctx.Emb.pair (.refl x) (.inr y z)).trans t = pairAt hik :=
    Ctx.Emb.ext (by rintro (_ | _) <;> rfl)
  rw [← e, ← f, ← d, ← place_place, ← place_place, ← place_place, place_12, place_inr, place_13]
  exact HasMul.push m _

omit ht hx [MeasurableMul₂ G] [MeasurableInv G] in
/-- On any list of positions, a joint reading of all edges, realized as
ratios of anchor coordinates (not necessarily unary labels). We list
only forward mixed edges; reverse mixed edges are read by inversion. -/
def ReadsPairs : Prop :=
  ∀ Z : Ctx A, ∃ m : S.Label (Z.eval L) (Z.pos → G),
  ∀ (i j : Z.pos) (h : Z.lab i ≤ Z.lab j) (hij : i ≠ j),
    m.Read ((p _ _ h).place (pairAt hij) L) (fun g => g i * (g j)⁻¹)

theorem readsPairs [StandardBorelSpace G] [S.Complete] : ReadsPairs L p := by
  intro Z
  rcases isEmpty_or_nonempty Z.pos with hem|hne
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max Z.lab
  let v (i : Z.pos) := onPair L p i k (hk i)
  have c (i j : Z.pos) : (v i).Commute (v j) := by
    rcases le_total (Z.lab i) (Z.lab j) with h|h
    · exact (onPair_triangle L p ht hx i j k h (hk j)).right.commute.symm
    · exact (onPair_triangle L p ht hx j i k h (hk i)).right.commute
  refine ⟨Meter.pi v c, ?_⟩
  intro i j h hij
  have hmul := onPair_triangle L p ht hx i j k h (hk j)
  rw [onPair, dite_eq_left hij] at hmul
  exact hmul.inv_right.read (pi_read v c i) (pi_read v c j).inv

omit ht hx [MeasurableInv G] in
theorem ReadsPairs.triangle (hr : ReadsPairs L p)
    (a b c : A) (h : a ≤ b) (g : b ≤ c) :
    S.Triangle _ _ _ (p a b h) (p b c g) (p a c (h.trans g)) := by
  let x := leaf a
  let y := leaf b
  let z := leaf c
  let Z := x.pair (y.pair z)
  let i : Z.pos := .inl ()
  let j : Z.pos := .inr (.inl ())
  let k : Z.pos := .inr (.inr ())
  obtain ⟨m, hm⟩ := hr Z
  have t := (hm i j h (by intro e; unfold i j at e; cases e)).hasMul
    (hm j k g (by intro e; unfold j k at e; cases e))
    (hm i k (h.trans g) (by intro e; unfold i k at e; cases e))
    (Filter.Eventually.of_forall fun w => by group)
  have u (hij : i ≠ j) : pairAt hij = Ctx.Emb.pair (.refl x) (.inl y z) :=
    Ctx.Emb.ext (by rintro (_ | _) <;> rfl)
  have v (hjk : j ≠ k) : pairAt hjk = Ctx.Emb.inr x (y.pair z) :=
    Ctx.Emb.ext (by rintro (_ | _) <;> rfl)
  have w (hik : i ≠ k) : pairAt hik = Ctx.Emb.pair (.refl x) (.inr y z) :=
    Ctx.Emb.ext (by rintro (_ | _) <;> rfl)
  rw [u, v, w, place_12, place_inr, place_13] at t
  exact t

end Readings


variable [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G] [S.Complete]
  {X Y : C} {p : S.Label (X ⊗ₒ X) G}

theorem isCocycle_iff_readsPairs (h : 0 < S.mass X) :
    S.IsCocycle X p ↔ ReadsPairs (fun _ : Unit => X) (fun _ _ _ => p) :=
  ⟨fun hp => readsPairs _ _ (fun _ _ _ _ _ => hp.triangle) (fun _ => h),
    fun hr => ⟨h, ReadsPairs.triangle _ _ hr () () () le_rfl le_rfl⟩⟩

section
variable (p) (q : S.Label (Y ⊗ₒ Y) G) (r : S.Label (X ⊗ₒ Y) G)

def connectorFamily : ∀ a b : Bool, a ≤ b →
    S.Label (cond a Y X ⊗ₒ cond b Y X) G
  | false, false, _ => p
  | false, true, _ => r
  | true, false, h => absurd h (by decide)
  | true, true, _ => q

theorem connects_iff_readsPairs (hp : S.IsCocycle X p) (hq : S.IsCocycle Y q) :
    S.Connects X Y p q r ↔ ReadsPairs (fun i => cond i Y X) (connectorFamily p q r) := by
  constructor
  · intro hc
    refine readsPairs _ _ ?_ (by rintro (_ | _); exact hp.pos; exact hq.pos)
    rintro (_ | _) (_ | _) (_ | _) h g <;> try contradiction
    · exact hp.triangle
    · exact hc.left
    · exact hc.right
    · exact hq.triangle
  · intro hr
    have h : false ≤ true := by decide
    exact ⟨ReadsPairs.triangle _ _ hr false false true le_rfl h,
      ReadsPairs.triangle _ _ hr false true true h le_rfl⟩
end

theorem Splits.readings [S.Independent]
    {u : S.Label X G} (h : S.Splits X p u)
    (Z : Ctx Unit) :
    let L := fun _ : Unit => X
    ∃ m : S.Label (Z.eval L) (Z.pos → G),
      (∀ i, m.Read (u.place (.leaf Z i) L) (fun g => g i)) ∧
      ∀ (i j : Z.pos) (hij : i ≠ j), m.Read (p.place (pairAt hij) L) (fun g => g i * (g j)⁻¹) := by
  intro L
  let v (i : Z.pos) : S.Label (Z.eval L) G := u.place (.leaf Z i) L
  have c (i j) : (v i).Commute (v j) := by
    by_cases e : i = j
    · subst j; exact (v i).joint_self.commute
    · exact commute_place _ _ _ (fun _ _ => e)
  refine ⟨Meter.pi v c, pi_read v c, ?_⟩
  intro i j hij
  have t : (v i).HasMul (v j)⁻¹ (p.place (pairAt hij) L) := by
    rw [show p = u.edge from h]
    have w := (u.hasMul_cross u).push (S.rankPlace (pairAt hij) L)
    rw [push_inv] at w
    change ((u.cyl X).place (pairAt hij) L).HasMul
      ((u.lcyl X).place (pairAt hij) L)⁻¹ _ at w
    erw [place_join_left, place_join_right] at w
    exact w
  exact t.read (pi_read v c i) (pi_read v c j).inv

end OAI.NumberTheory.Langlands.WireSys
