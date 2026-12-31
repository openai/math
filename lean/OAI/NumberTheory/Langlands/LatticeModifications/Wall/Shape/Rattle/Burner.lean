module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Spoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteCargo

/-!
# Burning the hot centers

Geometry via the two-wing kite. For a single pair of adjacent panels
need head-class positivity and precise control by wings;
we retain the actual blowup model.
Simultaneous hot slots handled by joint refinement, no need for
two-wing description in that case.

This file reduces the fuel contract to the kite contract, plus auxiliary
input on looseness (specified by `Draft`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Exchange

variable {R : Roster} {S : Shape R}

namespace Shape.Rattle.Hot

variable {r : S.Rattle} (z : r.Hot)

variable {A : Ordnance S} {o : r.Spark A}

lemma hub_eq (w : o.Valid) :
    z.hub o = (z.wheel (l := 1) (by decide) (z.depth w)).ideal := by
  ext C x : 1
  rw [wheel_val]
  rfl

/-- When the ideal is purely scalar (empty list of probes),
map-isomorphism suffices for the blowup. -/
lemma hub_isBlowup [IsEmpty z.Strand] (o : r.Spark A)
    {M : Model (Layer.plain S 1) A.T} (v : M.Valid) [IsIso M.map] :
    IsBlowup (z.hub o) M.map where
  target := v.layer.charted
  domain := v.charted
  fg := by
    intro C x
    rw [hub_scalar]
    exact Submodule.fg_span_singleton _
  principal := by
    intro C _ x
    rw [QIdeal.val_pull,hub_scalar]
    exact ⟨_,rfl⟩
  dense := v.dense.mono (z.hub_good o M.map)
  universal f _ _ _ :=
    ⟨f ≫ inv M.map, by simp, fun g h => (IsIso.eq_comp_inv ..).mpr h⟩

lemma roast [KiteAPI R] (w : o.Valid) (iv : Invariant)
    (aff : ∀ l, IsAffine (Layer.plain S l).space) :
    ∃ (M : Model (Layer.plain S 1) A.T) (c : Cloak M (z.depth w)),
      M.Polarized ∧ IsBlowup (z.hub o) M.map ∧
      c.e.ideal = (z.hub o).pull M.map := by
  cases isEmpty_or_nonempty z.Strand with
  | inl _ =>
    obtain ⟨M,pol,iso,c,h⟩ := KiteAPI.scalar A.T (l:=1) (by decide) (z.depth w)
    refine ⟨M,c,pol,z.hub_isBlowup o pol.toValid,?_⟩
    ext C x : 1
    rw [QIdeal.val_pull,hub_scalar]
    have e := c.mul x
    rw [h x,Ideal.mul_top] at e
    exact e
  | inr _ =>
    obtain ⟨c⟩ := KiteAPI.cargo (z.kite_strong (l:=1) (by decide) w iv aff)
    exact ⟨_,c.cloak,c.polarized,by rw [z.hub_eq w]; exact c.blowup,
      by rw [z.hub_eq w]; exact c.ideal⟩

end Shape.Rattle.Hot

namespace Shape.Rattle

variable {r : S.Rattle} {A : Ordnance S} {o : r.Spark A}

/-- A loose blowup Model supported on the special fibre. -/
structure Brazier (M : Model (Layer.plain S 1) A.T)
    (I : QIdeal (Layer.plain S 1).space) : Prop where
  polarized : M.Polarized
  loose : M.Loose A.N
  vertical : (Layer.plain S 1).generic ⊆ I.good
  blowup : IsBlowup I M.map

/-- Shared air of joins; packing looseness and joint-looseness. -/
structure Draft (w : o.Valid) : Prop where
  invariant : Invariant
  affine (l) : IsAffine (Layer.plain S l).space
  base :
    let M := A.trivial (Layer.plain S 1)
    M.Polarized ∧ M.Loose A.N
  lift (z : r.Hot) {M : Model (Layer.plain S 1) A.T} : M.Polarized →
    IsBlowup (z.hub o) M.map → M.Loose A.N
  joint {M N : Model (Layer.plain S 1) A.T} {I J : QIdeal (Layer.plain S 1).space} :
    Brazier (A := A) M I → Brazier (A := A) N J →
    ∃ (L : Model (Layer.plain S 1) A.T), Brazier (A := A) L (I * J) ∧
      (∃ a, L.act.Equivariant M.act a ∧ a ≫ M.map = L.map) ∧
      (∃ b, L.act.Equivariant N.act b ∧ b ≫ N.map = L.map)

namespace Draft

variable {w : o.Valid} (d : Draft w)
include d

lemma one : Brazier (A := A) (A.trivial (Layer.plain S 1)) 1 where
  polarized := d.base.1
  loose := d.base.2
  vertical := by simp [QIdeal.one_eq_top]
  blowup := .id d.base.1.layer.charted QIdeal.fg_top QIdeal.principal_top
    (by simp [QIdeal.one_eq_top])

variable [KiteAPI R]

lemma single (z : r.Hot) :
    ∃ M, Brazier (A := A) M (z.hub o) ∧ z.Burns o M := by
  obtain ⟨M,c,p,b,e⟩ := z.roast w d.invariant d.affine
  refine ⟨M,⟨p,d.lift z p b,?_,b⟩,⟨c.e,c.b,fun x => c.mul x⟩,e⟩
  simpa [show ptMap (𝟙 (Layer.plain S 1).space) = id from funext ptMap_id] using
    z.hub_good o (𝟙 _)

lemma row (s : Finset r.Hot) :
    ∃ M, Brazier (A := A) M (∏ z ∈ s, z.hub o) ∧ ∀ z ∈ s, z.Burns o M := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨_,d.one,by simp⟩
  | insert z s h ih =>
    rw [Finset.prod_insert h]
    obtain ⟨_,p,g⟩ := d.single z
    obtain ⟨_,q,g'⟩ := ih
    obtain ⟨L,t,⟨_,a,e⟩,⟨_,b,h⟩⟩ := d.joint p q
    refine ⟨L,t,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact g.pull a e
    · exact (g' y hy).pull b h

theorem fuel : ∃ f : Fuel o, f.Sound ∧ IsBlowup (∏ z : r.Hot, z.hub o) f.M.map := by
  cases isEmpty_or_nonempty r.Hot with
  | inl _ =>
    refine ⟨⟨_,fun z => isEmptyElim z⟩,
      ⟨w,d.base.1,d.base.2,fun _ => rfl, fun z => isEmptyElim z, fun z => isEmptyElim z⟩,?_⟩
    rw [Fintype.prod_empty]
    exact d.one.blowup
  | inr hot =>
    obtain ⟨z⟩ := hot
    have not_cold (cold : ∀ i, (r.tip i).info = none) : False := by
      have e := cold z.i
      rw [z.h] at e
      contradiction
    by_cases s : Subsingleton r.Hot
    · classical
      have : Unique r.Hot := ⟨⟨z⟩,fun _ => s.elim ..⟩
      obtain ⟨M,c,p,b,e⟩ := z.roast w d.invariant d.affine
      have h (y : r.Hot) :
          IsBlowup (y.hub o) M.map ∧
          ∃ u : Cloak M (y.depth w), u.e.ideal = (y.hub o).pull M.map := by
        cases s.elim z y
        exact ⟨b,c,e⟩
      choose u hu using fun y => (h y).2
      refine ⟨⟨M,fun y => ⟨(u y).e,(u y).b,fun x => (u y).mul x⟩⟩, ⟨w,p,d.lift z p b,
        fun a => (not_cold a).elim,hu, fun y _ => ⟨(h y).1,u y,rfl,rfl⟩⟩,?_⟩
      rw [Fintype.prod_unique]
      exact (h _).1
    · obtain ⟨M,p,g⟩ := d.row Finset.univ
      choose c e using fun y => g y (Finset.mem_univ _)
      exact ⟨⟨M,c⟩,⟨w,p.polarized,p.loose,fun a => (not_cold a).elim,e,
        fun _ solo => (s (Hot.subsingleton solo)).elim⟩,p.blowup⟩

end Draft
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
