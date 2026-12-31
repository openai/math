module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Issue
public import OAI.NumberTheory.Langlands.DG.Graph.Dap

/-!
# Passing sale hints across partial graph maps
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

open CategoryTheory DG Filter

variable {G H : Graph} {C : Type*} [Category* C]

def pegs (g : G.Dap H) {v} (d : Option (G.edge v v)) :=
  d.elim True g.has

def pegMap (g : G.Dap H) {v} (d : Option (G.edge v v)) (a : pegs g d) (h) :
    Option (H.edge (g.obj v h) (g.obj v h)) :=
  match d with
  | none => none
  | some e => some (g.map e a h h)

private def arrow (x : G.Rep C) {v} (d : Option (G.edge v v)) : x.obj v ⟶ x.obj v :=
  d.elim (𝟙 _) x.map

private lemma step
    {x : G.Rep C} {y : H.Rep C} {g : G.Dap H} (f : g.Gloss x y)
    {v w} (hv hw)
    {v' w'} (i : g.obj v hv = v') (j : g.obj w hw = w')
    {d : Option (G.edge v v)} {d' : Option (H.edge v' v')}
    {n : G.edge v w} {n' : H.edge v' w'} (a b)
    (hd : HEq (pegMap g d a hv) d')
    (hn : HEq (g.map n b hv hw) n') :
    let u := (f.iso v hv ≪≫ eqToIso (congrArg y.obj i)).hom
    let t := (f.iso w hw ≪≫ eqToIso (congrArg y.obj j)).hom
    arrow x d ≫ u = u ≫ arrow y d' ∧ x.map n ≫ t = u ≫ y.map n' := by
  subst v' w'
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hn
  simp
  refine ⟨?_,f.nat n b hv hw⟩
  cases d with
  | some d => exact f.nat d a hv hv
  | none => simp [arrow,pegMap]

private lemma transfer {X Y X' Y' Z W Z' W' : C}
    (ex : X ≅ X') (ey : Y ≅ Y') (ez : Z ≅ Z') (ew : W ≅ W')
    {d : Z ⟶ Z} {n : Z ⟶ W} {f : X ⟶ Y}
    {d' : Z' ⟶ Z'} {n' : Z' ⟶ W'} {f' : X' ⟶ Y'}
    (hd : d ≫ ez.hom = ez.hom ≫ d')
    (hn : n ≫ ew.hom = ez.hom ≫ n')
    (hf : f ≫ ey.hom = ex.hom ≫ f')
    {i : X' ≅ Z'} {j : Y' ≅ W'}
    (k : IsIso d') (h : d' ≫ i.inv ≫ f' ≫ j.hom = n') :
    IsIso d ∧ d ≫ (ex ≪≫ i ≪≫ ez.symm).inv ≫ f ≫ (ey ≪≫ j ≪≫ ew.symm).hom = n := by
  constructor
  · rw [← Category.comp_id d, ← ez.hom_inv_id, ← Category.assoc, hd]
    infer_instance
  rw [← cancel_mono ew.hom]
  simp [reassoc_of% hf, reassoc_of% hd, hn, h]

def preGloss {x x' : G.Rep C} {y : H.Rep C} {f : G.Dap H}
    (h : f.Gloss x y) (i : x' ≅ x) : f.Gloss x' y where
  iso v a := Graph.Rep.isoAt i v ≪≫ h.iso v a
  nat e k a b := by simp only [Iso.trans_hom, isoAt_hom_nat_assoc, Category.assoc, h.nat e k a b]

variable {I : Type} {G' H' : I → Graph} {U : UFrame I} {o : I → Prop}

/-- A signal repeating on sample graphs. -/
structure Rehint (U : UFrame I) (o : I → Prop) (S : Signal G H)
    (f : ∀ i, G.Dap (G' i)) (g : ∀ i, H.Dap (H' i))
    (T : ∀ i, o i → Signal (G' i) (H' i)) : Prop where
  good : ∀ᶠ i in U.f, o i
  left : Graph.Dap.Total U.f f
  right : Graph.Dap.Total U.f g
  obj (i z v h k) : (g i).obj (S.v v) k = (T i z).v ((f i).obj v h)
  arrow {v w} (e : G.edge v w) (p : S.paths e) :
    ∀ᶠ i in U.f, ∀ z a b c u v r s,
      ∃ q : (T i z).paths ((f i).map e a u v),
        HEq (pegMap (g i) (S.den e p) b r) ((T i z).den _ q) ∧
        HEq ((g i).map (S.num e p) c r s) ((T i z).num _ q)

variable {f : ∀ i, G.Dap (G' i)} {g : ∀ i, H.Dap (H' i)}
variable {S : Signal G H} {T : ∀ i, o i → Signal (G' i) (H' i)}
variable {D : I → DGCat.{0}} [∀ i, Stable (D i)] {K : BUP U D}

theorem Rehint.carry (h : Rehint U o S f g T)
    {x : ∀ i, G.Rep (D i).Obj} {y : ∀ i, H.Rep (D i).Obj}
    {u : ∀ i, (G' i).Rep (D i).Obj} {v : ∀ i, (H' i).Rep (D i).Obj}
    {X : G.Rep K.cat.Obj} {Y : H.Rep K.cat.Obj}
    (valid : K.Valid) (thin : K.Thin)
    (ix : K.Issues x X) (iy : K.Issues y Y)
    (ca : ∀ i z, (T i z).Carry (u i) (v i))
    (gl : ∀ i, (f i).Gloss (x i) (u i))
    (gr : ∀ i, (g i).Gloss (y i) (v i)) :
    Nonempty (S.Carry X Y) := by
  apply publish valid thin ix iy
  intro _ _ j k
  let l i := preGloss (gl i) (j i)
  let r i := preGloss (gr i) (k i)
  refine ⟨⟨fun a i => o i ∧ (f i).ok a ∧ (g i).ok (S.v a),
    fun a => h.good.and ((h.left.ok _).and (h.right.ok _)), fun a i b =>
      (l i).iso a b.2.1 ≪≫ (ca i b.1).iso _ ≪≫
        ((r i).iso _ b.2.2 ≪≫ eqToIso (congrArg (v i).obj (h.obj i b.1 _ b.2.1 _))).symm,
    ?_⟩⟩
  intro a b e p
  have : ∀ᶠ i in U.f, pegs (g i) (S.den e p) := by
    cases S.den e p
    · exact .of_forall (fun _ => trivial)
    · exact h.right.has _
  filter_upwards [this,h.left.has e,h.right.has (S.num e p),h.arrow e p]
    with i d m n ar ga gb
  obtain ⟨q,hq,hq'⟩ := ar ga.1 m d n ga.2.1 gb.2.1 ga.2.2 gb.2.2
  obtain ⟨hd,hn⟩ := step (r i) _ _ (h.obj i ga.1 _ ga.2.1 _) (h.obj i ga.1 _ gb.2.1 _) _ _ hq hq'
  exact transfer _ _ _ _ hd hn ((l i).nat e m _ _) ((ca i _).isIso _ q)
    ((ca i _).commute _ q)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
