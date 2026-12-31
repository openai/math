module

public import OAI.NumberTheory.Langlands.ShuttleEdge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Placement
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.CocycleBasic
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Wreath argument (P2 §19)

Duplicate a wire, lunchbox the independently placed coordinates by a
finite tag, and induce an edge on a wreath product. The resulting edge
is over the **invariants** (thus treatable by scalar splitting).
All that is needed: the original edge lives in the acted-on system,
and the translates split in ambient wires. No coherence assumption
on splittings.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open Shuttle Set Meter
open scoped Ac
variable {C : Ac} [Tensor C] {S T : WireSys C} [S.Independent] [S.Complete]

private lemma edgepair {X : C} {G : Type*} [Group G] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G] (y : S.Label X G) :
    ∃ p : S.Label (X ⊗ₒ X) (G × G),
      (∀ s, p.fst.cell s = S.ten.cyl X (y.cell s)) ∧
      (∀ s, p.snd.cell s = S.ten.lcyl X (y.cell s)) ∧
      (∀ s, MeasurableSet s →
        p.cell ((fun z => z.1 * z.2⁻¹) ⁻¹' s) = y.edge.cell s) := by
  have c : (y.cyl X).Commute (y.lcyl X) := by
    let h := y.commute_onLeft_onRight y (S.pair X X)
    intro s hs t ht
    exact h s hs t ht
  obtain ⟨p,l,r⟩ := c.joint
  refine ⟨p, by intro; rw [l]; rfl, by intro; rw [r]; rfl, ?_⟩
  let f (z : G × G) := (z.1,z.2⁻¹)
  have mf : Measurable f := measurable_fst.prodMk measurable_snd.inv
  have a : (p.map f mf).fst = y.cyl X := by
    rw [← l]
    refine Meter.ext fun s hs => ?_
    rw [cell_fst _ hs,cell_map _ (measurable_fst hs),cell_fst _ hs]
    rfl
  have b : (p.map f mf).snd = (y.lcyl X)⁻¹ := by
    rw [← r]
    change _ = p.snd.map _ _
    refine Meter.ext fun s hs => ?_
    rw [cell_snd _ hs,cell_map _ (measurable_snd hs), cell_map _ hs, cell_snd _ (measurable_inv hs)]
    rfl
  have j : (y.cyl X).Joint ((y.lcyl X)⁻¹) := ⟨_,a,b⟩
  have e := ext_prod (j.fst_prod.trans a.symm) (j.snd_prod.trans b.symm)
  intro s hs
  change _ = (((y.cyl X).prod ((y.lcyl X)⁻¹)).map _ measurable_mul).cell s
  rw [e, cell_map _ hs, cell_map _ (measurable_mul hs)]
  rfl

omit [S.Complete] [S.Independent] in
private lemma emb_sup {I : Type*} (f : T.Emb S) (X : C) (z : I → T.pred X)
    (s : Finset I) : f (s.sup z) = s.sup fun i => f (z i) :=
  map_finset_sup (f.rankHom X).toBoundedLatticeHom s z

omit [S.Complete] [S.Independent] in
private lemma emb_inf (f : T.Emb S) {X : C} (x y : T.pred X) :
    f (x ⊓ y) = f x ⊓ f y := map_inf (f.rankHom X).toBoundedLatticeHom x y

private lemma fixed_sup {A : Type*} [Fintype A] [Group A] {X : C}
    (act : T.RightAct A) (z : A → A → T.pred X)
    (h : ∀ a b g, act.act g (z a b) = z (a*g) (b*g)) (g : A) :
    act.act g (Finset.univ.sup (fun u : A × A => z u.1 u.2)) =
      Finset.univ.sup (fun u : A × A => z u.1 u.2) := by
  rw [emb_sup]
  simp_rw [h]
  apply le_antisymm <;> apply Finset.sup_le
  · exact fun (a,b) _ => Finset.le_sup (f := fun u : A × A => z u.1 u.2) (b := (a*g,b*g)) (Finset.mem_univ _)
  · rintro ⟨a,b⟩ _
    apply le_trans _ (Finset.le_sup (b := (a*g⁻¹,b*g⁻¹)) (Finset.mem_univ _))
    simp

private lemma standard (G : Type*) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] : StandardBorelSpace G := by
  let := TopologicalSpace.metrizableSpaceMetric G
  infer_instance

variable {A : Type*} [Group A] [Finite A]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  {B : Type*} [Group B] [TopologicalSpace B] [IsCompactLie B] [MeasurableSpace B] [BorelSpace B]

section
variable {α : Type*} (L : α → C) {X W : Ctx α} (e : A → X.Emb W)
  (f : T.Emb S) (act : T.RightAct A)
  (t : A → T.pred (W.eval L)) (tag : ∀ a g, act.act g (t a) = t (a*g))
  (y : A → S.Label (X.eval L) B)
  (q : T.Label (X.eval L ⊗ₒ X.eval L) B)
  (edge : ∀ g s, (y g).edge.cell s = f (act.act g (q.cell s)))
  (r : S.Label (W.eval L) (Shuttle A B))
  (slot_eq : ∀ a i s, MeasurableSet s →
     r.cell (slot a i s) = f (t a) ⊓ put S L (e i) ((y (i*a)).cell s))

include tag edge slot_eq

private lemma fan_eq (i : A) {s : A → Set B} (hs : ∀ a, MeasurableSet (s a)) :
    ∃ z, r.edge.cell (fan i s) = f z ∧ ∀ g, act.act g z = z := by
  let := Fintype.ofFinite A
  have := standard B
  have := standard (Shuttle A B)
  let w := W.eval L
  let j a b := i * (a*b⁻¹)
  let emb a b := (e i).pair (e (j a b))
  let z a b : T.pred (w ⊗ₒ w) :=
    (T.ten.cyl w (t a) ⊓ T.ten.lcyl w (t b)) ⊓
      put T L (emb a b) (act.act (i*a) (q.cell (s (a*b⁻¹))))
  have hz (a b g : A) : act.act g (z a b) = z (a*g) (b*g) := by
    have : a * g * (b*g)⁻¹ = a*b⁻¹ := by simp [mul_assoc]
    unfold z emb j
    rw [emb_inf,emb_inf, (act.act _).app_cyl, (act.act _).app_lcyl,
      tag, tag, emb_put, ← act.act_mul_app, this, mul_assoc i a g]
  refine ⟨_, ?_, fixed_sup act z hz⟩
  obtain ⟨R,lR,rR,eR⟩ := edgepair r
  choose p lp rp ep using fun g => edgepair (y g)
  let pair a b : S.Label (w ⊗ₒ w) (B × B) :=
    (p (i*a)).push (put S L (emb a b))
  have hl (a b : A) (v) (hv : MeasurableSet v) :
      R.fst.cell (slot a i v) = S.ten.cyl w (f (t a)) ⊓ (pair a b).fst.cell v := by
    unfold pair emb
    rw [lR, slot_eq _ _ _ hv, S.ten.cyl_inf, fst_push, cell_push, lp, put_pair_left]
  have hr (a b : A) (v) (hv : MeasurableSet v) :
      R.snd.cell (slot b (j a b) v) = S.ten.lcyl w (f (t b)) ⊓ (pair a b).snd.cell v := by
    have : j a b * b = i*a := by simp [j,mul_assoc]
    unfold pair emb
    rw [rR, slot_eq _ _ _ hv, snd_push, cell_push, rp, put_pair_right, this]
    exact map_inf (S.rankLCyl w).toBoundedLatticeHom _ _
  rw [emb_sup, ← eR _ (measurableSet_fan i hs), edge_fan R
    (measurable_fst.mul measurable_snd.inv) _ _ _ pair hl hr hs]
  refine Finset.sup_congr rfl ?_
  intro u _
  unfold pair z
  rw [emb_inf,emb_inf, f.app_cyl, f.app_lcyl, emb_put,
    cell_push, ep _ _ (hs _), edge]

private lemma edge_mem (D : S.Sub) (closed : IsClosed {x : S.pred (W.eval L ⊗ₒ W.eval L) | D.mem x})
    (fix : ∀ z : T.pred (W.eval L ⊗ₒ W.eval L), (∀ g, act.act g z = z) → D.mem (f z)) :
    ∀ v, D.mem (r.edge.cell v) := by
  have h i (s : A → Set B) (hs : ∀ a, MeasurableSet (s a)) : D.mem (r.edge.cell (fan i s)) := by
    obtain ⟨_,he,hz⟩ := fan_eq L e f act t tag y q edge r slot_eq i hs
    exact he.symm ▸ fix _ hz
  apply r.edge.all_cell_of_generateFrom generate_fan _ closed D.bot D.top D.sup D.inf
  rintro _ ⟨i,s,hs,rfl⟩
  exact ⟨h _ _ hs,h i (fun a => (s a)ᶜ) (fun a => (hs a).compl)⟩

end

variable (f : T.Emb S) (act : T.RightAct A)

/-- Given ambient lifts of all translates of a `B`-edge in `T` with `A`-action,
induce up to an ambient shuttle label

* whose edge lives in any closed subsystem containing invariants of `T`;
* which, in any attain-closed subsystem, produces the original lift.

In particular, a theorem realizing scalar-edge lifts at some attained
Lie level transports to realization of any such relative-edge lift.
The finite tag requires a separate regular label in `T`. -/
theorem wreath {X U : C} (x : S.mass X = 1) (u : S.mass U = 1)
    (m : T.Label U A) (tag : ∀ a g, act.act g (m.cell {a}) = m.cell {a*g})
    (y : A → S.Label X B) (q : T.Label (X ⊗ₒ X) B)
    (edge : ∀ g s, (y g).edge.cell s = f (act.act g (q.cell s)))
    (D : S.Sub) (closed : ∀ V, IsClosed {v : S.pred V | D.mem v})
    (fix : ∀ {V} (z : T.pred V), (∀ g, act.act g z = z) → D.mem (f z)) :
    ∃ W, S.mass W = 1 ∧ ∃ r : S.Label W (Shuttle A B),
      (∀ s, D.mem (r.edge.cell s)) ∧
      ∀ J : S.Sub, J.AttainClosed → (∀ s, J.mem (r.cell s)) →
        ∀ s, J.mem ((y 1).cell s) := by
  have := standard B
  let L : Bool → C := fun b => if b then U else X
  have hL : ∀ a, S.mass (L a) = 1 := by rintro (_|_); exact x; exact u
  obtain ⟨V,d,hd⟩ := fresh A false
  let Y a i := (y (i*a)).push (put S L (d i))
  let v := V.eval L
  have comm a i j : (Y a i).Commute (Y a j) := by
    by_cases h : i = j
    · rw [h]; exact commute_self _
    exact put_commute S L _ _ (hd h) _ _
  have go (w : C) := pack (B := B) (f.label m) (S.pair U w)
  obtain ⟨r,hr⟩ := go v Y comm
  refine ⟨U ⊗ₒ v, ?_,r,?_,?_⟩
  · rw [S.mass_tensor,u,mass_ctx S L hL V,one_mul]
  · let e i := (d i).trans (.inr (.leaf true) V)
    let t a := T.ten.cyl v (m.cell {a})
    have ht (a g : A) : act.act g (t a) = t (a*g) := by
      unfold t; rw [(act.act _).app_cyl,tag]
    refine edge_mem L e f act t ht y q edge r ?_ D (closed _) fix
    intro a i s hs
    unfold t e
    rw [hr a i s hs]
    erw [f.app_cyl v (m.cell {a}),put_trans,put_inr]
    rfl
  · intro J hj mem s
    by_cases hs : MeasurableSet s
    · refine unput_tag S L (X := .leaf false) (Z := .leaf true) ((y 1).cell s) hL hj
        (f.label m) (fun a => d a⁻¹) ?_
      intro a
      have h := mem (slot a a⁻¹ s)
      rw [hr _ _ _ hs] at h
      unfold Y at h
      rw [inv_mul_cancel] at h
      exact h
    rw [cell_not_meas _ hs]
    exact J.bot

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
