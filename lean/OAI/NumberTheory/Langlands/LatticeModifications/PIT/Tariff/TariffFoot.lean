module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spinner
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Bearings and marks

Bookkeeping for inserting addenda into open marks. In particular,
a fitted addendum admits passing from root to root under receipts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

namespace Tariff
variable {A B C : I → Tokens} {x y : Qty} {m : I → Marker}
    {r t : ∀ i, Slip M i}

/-- An addendum. -/
structure Extra (s : Station I) (y : Qty) (B : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F B
  use : s.Open B
  app : Approaches s.U s.F (fun i => (B i).width) y

/-- A marked word. -/
structure Site (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop
    extends Mark s x A m where
  use : s.Open A

abbrev base (r : ∀ i, Slip M i) := fun i => (r i).root

abbrev addenda (A B : I → Tokens) := fun i => A i ∪ B i

theorem base_sub (e : Auth s A r) : ∀ᶠ i in s.U.f, base r i ⊆ A i :=
  e.mono fun _ h => h.principal.subset

theorem base_plain (e : Auth s A r) : ∀ᶠ i in s.U.f, (base r i).Plain :=
  e.mono fun _ h => h.principal.plain

theorem Extra.root (h : Extra s y B) (e : Auth s B t) :
    Extra s y (base t) :=
  ⟨h.allowed.mono (base_sub e),h.use.mono (base_sub e),
    h.app.congr (e.mono fun _ h => h.principal.width.symm)⟩

theorem Site.root (h : Site s x A m) (d : s.Adjusted) (e : Auth s A r) :
    Site s x (base r) m :=
  ⟨(e.root d h.toMark h.use.spare).1.toMark,h.use.mono (base_sub e)⟩

theorem Site.ord (h : Site s x A m) (d : s.Adjusted) (e : Auth s A r) :
    OrdMark s x (base r) m :=
  (e.root d h.toMark h.use.spare).1

theorem Site.more (h : Site s x A m) (d : s.Adjusted) (k : Extra s y B)
    (w : s.F.White (x+y)) (f : Fits s A m B) :
    Site s (x+y) (addenda A B) m := by
  have u := h.use.union k.use
  exact ⟨h.toMark.more f k.allowed k.app w (d.trim _ u.spare),u⟩

theorem fits_left (f : Fits s A m B) (e : ∀ᶠ i in s.U.f, C i ⊆ A i) :
    Fits s C m B :=
  ⟨(f.disj.and e).mono fun _ h => h.1.mono_left h.2, f.before⟩

theorem fits_right (f : Fits s A m B) (e : ∀ᶠ i in s.U.f, C i ⊆ B i) :
    Fits s A m C :=
  ⟨(f.disj.and e).mono fun _ h => h.1.mono_right h.2,
    (f.before.and e).mono fun _ h t m => h.1 t (h.2 m)⟩

theorem Site.nonneg (h : Site s x A m) : ∀ᶠ i in s.U.f, 0 ≤ (A i).width :=
  h.width.le.mono fun _ g => h.white.nonneg.trans g

theorem Site.auth (h : Site s x A m) (w : Wealth M) : ∃ r : ∀ i, Slip M i, Auth s A r := by
  let (i : I) : Nonempty (Slip M i) := ⟨⟨∅,∅,0⟩⟩
  suffices h : ∀ᶠ i in s.U.f, ∃ r : Slip M i, r.Valid (A i) from s.U.eventually_exists.mp h
  filter_upwards [h.nonneg] with i u
  obtain ⟨e,v,_⟩ := slip_bank (w i) (M.bench i).S.bank_top u
  exact ⟨e,v⟩

abbrev note (P : Plate p) (A : I → Tokens) (r : ∀ i, Slip M i) :=
  fun i => P.signed i (A i) (r i)

abbrev plainPaper (M : Machine I) (A : I → Tokens) :=
  fun i => Slip.penny M i (A i)

theorem plainAuth (M : Machine I) (g : ∀ᶠ i in s.U.f, (A i).Plain) :
    Auth s A (plainPaper M A) :=
  g.mono fun _ v => Slip.penny_valid v

theorem note_plain (P : Plate p) (A : I → Tokens) :
    note P A (plainPaper M A) = fun i => P.cut i (A i) := by
  funext i
  unfold note plainPaper Plate.signed
  erw [Slip.penny_map,Bench.Eye.map_aid,Mor.aid_push]
  rfl

variable {P Q : Plate p}

theorem quote_le (a : Site s x A m) (d : s.Adjusted)
    (h : OrdLE s x P Q) (e : Auth s A r) :
    Ble s p m (note P A r) (note Q A r) :=
  (h _ m (a.ord d e)).along_push _

theorem fee_push (a : Site s x A m) (b : Site s y B m)
    (h : Tight s x y P Q) (l : ∀ i, (p i).Full)
    (g : Coins M C) (c : ∀ᶠ i in s.U.f, deg (A i) + deg (C i) = deg (B i))
    (e : Auth s A r) (d : Auth s B t) :
    Ble s p m
      (fun i => ((p i).eye.map (put M i (A i) (C i) (B i) (g i))).push (note P A r i))
      (note Q B t) :=
  h.put l a.toMark b.toMark a.use.spare b.use.spare c g e d

theorem quote_switch (a : Site s x A m)
    (h : Tight s x x P P) (l : ∀ i, (p i).Full)
    (e : Auth s A r) (d : Auth s A t) :
    Ble s p m (note P A r) (note P A t) := by
  simpa only [put_penny,Bench.Eye.map_aid,Mor.aid_push] using
    fee_push a a h l M.penny (.of_forall fun _ => by rw [deg_empty,add_zero]) e d

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
