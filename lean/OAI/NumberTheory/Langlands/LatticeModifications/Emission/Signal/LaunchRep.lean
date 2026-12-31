module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-!
# Launching a fraction signal on representations

To pass from a target rep to a rep on the source through a signal, replace
each edge by a fraction. Compare on positive sensing domains. If equations
and isomorphisms can be detected there, the denominators are indeed invertible,
the resulting rep can itself be sensed by source data, and all choices agree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

open CategoryTheory Filter DG

variable {G H : Graph} {C D T : Type*}
  [Category* C] [Category* D] [Category* T]

variable {S : Signal G H}
variable {X : Roll G T D} {Y : Roll H T D}
  (y : S.Yoke X Y)

/-- Common domain (as a predicate). -/
abbrev Both (S : Signal G H) (X : Roll G T D) (Y : Roll H T D)
    (i : G.Obj) (t : T) : Prop := X.live i t ∧ Y.live (S.v i) t

/-- Common domain, on the source roll. -/
abbrev overlap (S : Signal G H) (X : Roll G T D) (Y : Roll H T D) :=
  X.trim (fun i => Y.live (S.v i))

variable {V : C ⥤ T ⥤ D} {r : H.Rep C}
  (a : Y.Frame (r.post V))

def leg (i) (t : T) (h : Y.live i t) : (V.obj (r.obj i)).obj t ≅ Y.obj i t :=
  (a.vertex i).iso t h

@[reassoc] private theorem leg_map (i) {t u : T} (f : t ⟶ u)
    (h k) :
    (V.obj (r.obj i)).map f ≫ (leg a i u k).hom =
      (leg a i t h).hom ≫ Y.map i f :=
  (a.vertex i).naturality f h k

@[reassoc] private theorem leg_edge {i j} (e : H.edge i j) (t : T)
    (h k) :
    (V.map (r.map e)).app t ≫ (leg a j t k).hom =
      (leg a i t h).hom ≫ Y.stroke e t :=
  a.naturality e t h k

@[reassoc] private theorem leg_pin {i j} (e : G.edge i j) (p : S.paths e) (t : T)
    (h : Y.live (S.v i) t) :
    (V.map (S.peg r e p)).app t ≫ (leg a _ t h).hom =
      (leg a _ t h).hom ≫ S.pin Y e p t := by
  unfold peg pin
  cases S.den e p with
  | none => simp
  | some d => exact leg_edge a d t h h

def Yoke.leg (i) (t : T) (h : S.Both X Y i t) :
    (V.obj (r.obj (S.v i))).obj t ≅ X.obj i t :=
  Signal.leg a _ t h.2 ≪≫ (y.iso i t h.1 h.2).symm

private theorem leg_test (i) {t u : T} (f : t ⟶ u)
    (h k) :
    (V.obj (r.obj (S.v i))).map f ≫ (y.leg a i u k).hom =
      (y.leg a i t h).hom ≫ X.map i f := by
  simp only [Yoke.leg, Iso.trans_hom, Iso.symm_hom]
  rw [leg_map_assoc a _ _ h.2, ← cancel_mono (y.iso i u k.1 k.2).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    y.natural i f h.1 h.2, Iso.inv_hom_id_assoc]

section
variable {i j : G.Obj} (e : G.edge i j) (p : S.paths e)
  (t : T) (h : S.Both X Y i t) (k : S.Both X Y j t)

include y a h k in
private theorem peg_live :
    IsIso ((V.map (S.peg r e p)).app t) := by
  have := y.isIso e p t h.1 h.2 k.1 k.2
  rw [← Category.comp_id ((V.map _).app t), ← (leg a _ t h.2).hom_inv_id,
    leg_pin_assoc]
  infer_instance

private theorem peg_numerator :
    (V.map (S.peg r e p)).app t ≫ (y.leg a i t h).hom ≫ X.stroke e t =
      (V.map (r.map (S.num e p))).app t ≫ (y.leg a j t k).hom := by
  simp only [Yoke.leg, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [leg_pin_assoc, leg_edge_assoc a _ t h.2, ← cancel_mono (y.iso j t k.1 k.2).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    y.commute]

end

include y a in
/-- Recognition by positive tails. Explicitly retains the sense in which
the new frame agrees with the old frame. -/
theorem launch_rep (hs : S.Full) (l : Filter T)
    (high : ∀ i, ∀ᶠ t in l, S.Both X Y i t)
    (eq : ∀ i j (f g : r.obj i ⟶ r.obj j),
      (∀ᶠ t in l, (V.map f).app t = (V.map g).app t) → f = g)
    (iso : ∀ i (f : r.obj i ⟶ r.obj i),
      (∀ᶠ t in l, IsIso ((V.map f).app t)) → IsIso f) :
    ∃ (q : G.Rep C) (c : S.Carry q r) (b : (S.overlap X Y).Frame (q.post V)),
      ∀ i t h, ((b.vertex i).iso t h).hom =
        (V.map (c.iso i).hom).app t ≫ (y.leg a i t h).hom := by
  have pegIso {i j} (e : G.edge i j) (p : S.paths e) : IsIso (S.peg r e p) :=
    iso _ _ (((high i).and (high j)).mono fun t h => peg_live y a e p t h.1 h.2)
  let p {i j} (e : G.edge i j) := (hs e).some
  let f {i j} (e : G.edge i j) :=
    @inv _ _ _ _ (S.peg r e (p e)) (pegIso e _) ≫ r.map (S.num e (p e))
  have edge {i j} (e : G.edge i j) (t : T) (h k) :
      (V.map (f e)).app t ≫ (y.leg a j t k).hom =
        (y.leg a i t h).hom ≫ X.stroke e t := by
    have := pegIso e (p e)
    rw [← cancel_epi ((V.map (S.peg r e (p e))).app t),
      peg_numerator y a e (p e) t h k,
      ← Category.assoc, ← NatTrans.comp_app, ← V.map_comp]
    rw [show f e = inv (S.peg r e (p e)) ≫ _ from rfl, IsIso.hom_inv_id_assoc]
  have carry {i j} (e : G.edge i j) (u : S.paths e) : S.peg r e u ≫ f e = r.map (S.num e u) := by
    apply eq
    filter_upwards [high i,high j] with t h k
    rw [← cancel_mono (y.leg a j t k).hom, V.map_comp, NatTrans.comp_app, Category.assoc,
      edge e t h k, peg_numerator y a e u t h k]
  let q : G.Rep C := ⟨fun i => r.obj (S.v i),@f⟩
  let c : S.Carry q r :=
    { iso := fun _ => Iso.refl _
      isIso := pegIso
      commute := by
        intro i j e u
        simpa [q] using carry e u }
  let b : (S.overlap X Y).Frame (q.post V) := {
    vertex := fun i => ⟨y.leg a i,fun f h k => leg_test y a i f h k⟩
    naturality := edge }
  refine ⟨q,c,b,?_⟩
  intro i t h
  change _ = (V.map (𝟙 (r.obj _))).app t ≫ _
  erw [V.map_id, NatTrans.id_app, Category.id_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
