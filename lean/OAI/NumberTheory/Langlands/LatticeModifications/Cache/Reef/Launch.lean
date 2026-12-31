module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-!
# Launching through the invoice

If leases anchor the sources via an isomorphism, turn clearness of
the invoice back into a buoyed solution on the actual sources.
Varying through any literal shots enlightening morphisms of those
sources, get hauls for those morphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG Filter Supply PIT Emission Stand BUP

-- Cheaper through definitional seams in the venue and graph categories.
set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

section moor

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C}
variable {p q : I → Prop}
    {X X' Y Y' : K.cat.Obj}
    {x x' : ∀ i, p i → (C i).Obj} {y y' : ∀ i, q i → (C i).Obj}
    (a : K.Moor p x X) (b : K.Moor q y Y)
    (e : X' ≅ X) (w : ∀ i h, x' i h ≅ x i h)
    (d : Y' ≅ Y) (z : ∀ i h, y' i h ≅ y i h)

def back : K.Moor p x' X' where
  large := a.large
  keel := a.keel
  wet i h := a.wet i h ≪≫ (w i h).symm
  dry := a.dry ≪≫ e.symm

private theorem there :
    ∃ t : (back a e w).Haul a e.hom,
      ∀ i h, t.sees i h h = (w i h).hom := by
  unfold back
  refine ⟨⟨𝟙 _, ?_⟩, ?_⟩
  · dsimp
    simp
  · intro i h
    unfold Moor.Haul.sees
    dsimp
    simp

private theorem returning :
    ∃ t : a.Haul (back a e w) e.inv,
      ∀ i h, t.sees i h h = (w i h).inv := by
  unfold back
  refine ⟨⟨𝟙 _, ?_⟩, ?_⟩
  · dsimp
    simp
  · intro i h
    unfold Moor.Haul.sees
    dsimp
    simp

variable {a b}

private theorem bend {f : X ⟶ Y} (t : a.Haul b f) {g : X' ⟶ Y'}
    (h : g ≫ d.hom = e.hom ≫ f) :
    ∃ s : (back a e w).Haul (back b d z) g,
      ∀ i u v, s.sees i u v ≫ (z i v).hom =
        (w i u).hom ≫ t.sees i u v := by
  obtain ⟨t₁,h₁⟩ := there a e w
  obtain ⟨t₂,h₂⟩ := returning b d z
  refine ⟨labelHaul ((t₁.seq t).seq t₂) (by rw [← h]; simp), fun i u v => ?_⟩
  rw [sees_label,Moor.Haul.sees_seq _ _ _ _ v,
    Moor.Haul.sees_seq _ _ _ _ u, h₁,h₂]
  simp

end moor

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type}
variable {F : Face}

/-- The source morphism has this literal anchor. -/
def Signal
    (v w : (x.garden U F m).grove.graph.Obj)
    (c : Invoice M ((posGen x U F m).obj v))
    (d : Invoice M ((posGen x U F m).obj w))
    (f : c.row.src ⟶ d.row.src) (s : Shoot (x.machine m) v.val w.val) : Prop :=
  ∃ e : (x.garden U F m).grove.graph.edge v w,
    e.shoot = s ∧ f ≫ d.iso.hom = c.iso.hom ≫ (posGen x U F m).map e

namespace Mirror

variable {π : (W.bind Z).Reindex U} {q : Tracer x π m} {d : Ink x π m}
    (mr₀ : Mirror F q d)

section

variable {v : (cgraph x π F m).Obj}
    (c : Invoice M ((gen x U F m).obj ((flap x π F m).obj v)))
    (cs : Retaking M v)

def launch : (sea x π F m).Moor cs.ok (fun i h => (cs.row i h).row.src)
    ((dive x π F m).h.obj c.row.src) :=
  back (mr₀.port cs) ((dive x π F m).h.mapIso c.iso)
    (fun i h => (cs.row i h).iso)

theorem launch_floats (h : mr₀.Clears c cs) :
    Buoyed (c.row.map (dive x π F m).h) (fun i h => (cs.row i h).row)
      (mr₀.launch c cs) := by
  obtain ⟨t,ht⟩ := there (mr₀.port cs) ((dive x π F m).h.mapIso c.iso)
    (fun i h => (cs.row i h).iso)
  exact h.pull (Row.mapIso c.paid.symm _) (fun i h => (cs.row i h).paid.symm)
    t (.of_forall ht)

end

variable (v w : (x.clips π F m).Clip)

abbrev stop : (cgraph x π F m).Obj := (v,0)
abbrev city := ((x.clips π F m).erase.obj v)
abbrev town (cs : Retaking M (stop v)) i h :=
  ((x.clips π F m).clip i).obj v (cs.lift i h)

variable
  (cv : Invoice M ((gen x U F m).obj ((flap x π F m).obj (stop v))))
  (cw : Invoice M ((gen x U F m).obj ((flap x π F m).obj (stop w))))
  (vs : Retaking M (stop v))
  (ws : Retaking M (stop w))
  {f : cv.row.src ⟶ cw.row.src}
  {s : Shoot (x.machine m) v.grain w.grain}

omit [Serre.Available] in
private theorem sign {C : Type} [SmallCategory C] {X X' Y Y' : C} {f g : X ⟶ Y} {l r : X' ⟶ Y'}
    {i : X ≅ X'} {j : Y ≅ Y'}
    (h : f ≫ j.hom = i.hom ≫ l) (k : g ≫ j.hom = i.hom ≫ r) (t : l = r) : f = g :=
  (cancel_mono j.hom).mp (by rw [h,k,t])

theorem signal_haul (k : Signal (city v) (city w) cv cw f s) :
    ∃ t : (mr₀.launch cv vs).Haul (mr₀.launch cw ws) ((dive x π F m).h.map f),
      ∀ᶠ i in W.f, ∀ a b g,
        Signal (x := yr x π i) (town v vs i a) (town w ws i b)
          (vs.row i a) (ws.row i b) g (s.retake (π.piece i) (v.width i) (w.width i)) →
        t.sees i a b = g := by
  obtain ⟨e,rfl,h⟩ := k
  let e₀ : (x.clips π F m).grove.graph.edge v w := e
  let E : (cgraph x π F m).edge (stop v) (stop w) :=
    .horizontal (H := relief F.plainHead.eff) e₀ (0 : Idle)
  let r := mr₀.river.haul E
  let t : (mr₀.port vs).Haul (mr₀.port ws)
      ((dive x π F m).h.map ((posGen x U F m).map e)) :=
    ⟨r.rod,r.eq⟩
  let D := (dive x π F m).h
  have hh : D.map f ≫ D.map cw.iso.hom = D.map cv.iso.hom ≫ D.map ((posGen x U F m).map e) :=
    D.map_comp _ _ |>.symm |>.trans (congrArg _ h) |>.trans (D.map_comp _ _)
  obtain ⟨t',ht⟩ := bend (D.mapIso cv.iso) (fun i h => (vs.row i h).iso)
    (D.mapIso cw.iso) (fun i h => (ws.row i h).iso) t hh
  refine ⟨t', ?_⟩
  filter_upwards [mr₀.river.total.has E] with i u a b g z
  obtain ⟨e',he',hg⟩ := z
  let j := (x.clips π F m).clip i
  have ee : e' = j.map e₀ u (vs.lift i a) (ws.lift i b) := by
    cases e'
    cases he'
    rfl
  cases ee
  exact sign (ht i a b) hg
    (mr₀.river.sees E i u (vs.lift i a) (ws.lift i b))

end Mirror
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
