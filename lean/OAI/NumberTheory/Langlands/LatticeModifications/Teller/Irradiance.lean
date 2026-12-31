module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sunshaft
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Lustre
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Reading the paid scalar relaxation

Explicit natural tightening isomorphism as seen on the seeds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open _root_.CategoryTheory DG

variable {H : Heart} {Y : Mint H} {r : ℝ}

/-- Readings don't lose the maps. -/
theorem faithful_meter (h : Y.Good r) : Y.up.Faithful := by
  have f : Y.lift.Faithful := by
    refine h.exact.faithful_iff.mpr ?_
    intro X e
    have m := Y.metal.price.mass_of_isZero
      ((Limits.IsZero.iff_id_eq_zero _).mpr (congrArg Mor.unheart e))
    exact len_faithful _ X ((mul_eq_zero.mp ((h.mass X).symm.trans m)).resolve_left h.pos.ne')
  exact ⟨fun {_ _ _ _} e => f (Mor.unheart_inj e)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Sunshaft

open PIT DG Wall _root_.CategoryTheory

-- Avoid costly defeq of composites when presentations vary harmlessly
set_option backward.isDefEq.lazyProjDelta false

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ} {M : Machine I}
    {b : Berth M D Q} {d : Q.E} {c : Sun M} (s : b.Sunshaft d c)
    {Y : Mint b.B.reader.heart} {Z : b.B.seeds.Rep (b.B.test.Rep Y.metal.C).Obj}

def tighten {u : b.Exposure Y Z} (w : Shine s.glint u) :
    Z.pre (b.shift d) ≅ Z :=
  w.iso.symm ≪≫ Graph.Rep.isoMk (fun x => {
    hom := atV (s.unit _).hom (Z.obj x)
    inv := atV (s.unit _).inv (Z.obj x)
    hom_inv_id := atV_hom_inv_id _ _
    inv_hom_id := atV_inv_hom_id _ _
  }) (by
    intro i j e
    have z := atV_nat (s.unit _).hom (Z.map e)
    rw [DGCat.eta_h_map] at z
    exact z)

omit [Finite σ] in
lemma tight {u : b.Exposure Y Z} (w : Shine s.glint u) (x) :
    (s.tighten w).hom.app x = w.iso.inv.app x ≫ atV (s.unit _).hom (Z.obj x) := rfl

omit [Finite σ] in
lemma tighten_tug {u : b.Exposure Y Z} (w : Shine s.glint u) (x) :
    Z.map (s.glint.tug x) ≫ (s.tighten w).hom.app x = s.step (Z.obj x) := by
  rw [← w.vertical,Category.assoc,s.tight]
  have i := congrArg (fun z => Graph.Rep.Hom.app z x) w.iso.hom_inv_id
  rw [Graph.Rep.comp_app, Graph.Rep.id_app] at i
  rw [← Category.assoc (w.iso.hom.app x),i,Category.id_comp]

private lemma paste_back {C : Type} [SmallCategory C]
    {X A B N N' P : C} {i : X ⟶ A} {j : A ⟶ X} (e : j ≫ i = 𝟙 _)
    {a : A ⟶ N} {b : B ⟶ P} {x : X ⟶ N'}
    {f : X ⟶ B} {g : N' ⟶ N} {p : N' ⟶ P} {q : N ⟶ P}
    (a1 : i ≫ a = x ≫ g)
    (b1 : f ≫ b = x ≫ p)
    (t : p = g ≫ q) :
    (j ≫ f) ≫ b = a ≫ q := by
  rw [Category.assoc,b1,t,← Category.assoc x,← a1,Category.assoc i,
    ← Category.assoc,e,Category.id_comp]

theorem tighten_reads [CastLaw] {n} (h : b.On n)
    {u : b.Exposure Y Z} (w : Shine s.glint u) (x p)
    (r : b.B.roll.live ((b.shift d).obj x) p)
    (l : b.B.roll.live x p) :
    ((b.observe Y).map ((s.tighten w).hom.app x)).app p ≫ (u.window l).hom =
      (u.window r).hom ≫
        Y.up.map (b.B.reader.map (b.B.plate ((b.shift d).obj x) p.val)
          (b.B.plate x p.val) (c.glimmer _)) := by
  rw [s.tight,(b.observe Y).map_comp,NatTrans.comp_app]
  refine paste_back ?_ (w.glow x p (b.shift_live.mp r)) (s.cross u h l (b.shift_live.mp r)) ?_
  · have i := congrArg (fun z => Graph.Rep.Hom.app z x) w.iso.inv_hom_id
    rw [Graph.Rep.comp_app, Graph.Rep.id_app] at i
    rw [← NatTrans.comp_app, ← (b.observe Y).map_comp, i,
      (b.observe Y).map_id, NatTrans.id_app]
  · erw [← Y.up.map_comp]
    apply congrArg Y.up.map
    have f := Glint.through b.B.reader (b.shift_plate d x p) (Eq.refl (b.B.plate x p.val))
      (f := c.glimmer _) (g := c.glimmer _) HEq.rfl
    rw [eqToHom_refl, Category.comp_id] at f
    exact f

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Sunshaft

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open Supply Emission PIT Wall Lab AG
open scoped NNRat

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F}
    {D : Deposit (m.station U F) (y.wide W m) Q}

private lemma scalar_silver (r : ℚ≥0) :
    Q.Silver (qr (Q.ledger.label 0 (Q.bill (r • Q.costs.scalar)))) := by
  rw [Counter.Silver, Q.width_qr,Q.width_label,map_zero,map_zero]
  have v : Q.fee (qr (Q.ledger.label 0 (Q.bill (r • Q.costs.scalar)))) =
      (r : ℝ) • VDivR.scalar Q.M.param := by
    rw [Q.fee_label]
    change Q.costs.cost (qr ((r : ℚ) • Q.costs.top)) = _
    rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, Q.costs.cost_top]
    simp
  rw [Q.H_apply,Q.width_qr,Q.width_label,map_zero,map_zero,v,map_zero,map_smul,Q.M.cl_scalar,
    smul_zero,sub_zero]
  exact ⟨le_rfl,(VDivR.eff_scalar _).effective.smul (by positivity), Q.M.special.gd.weak.zero_mem⟩

variable [Serre.Available.{0}] {n : ℕ}

local notation "B" => D.berth.B

lemma alive (x : (B).seeds.Obj) (p : (B).edict.Packet) :
    (B).roll.live x p ↔
    Q.ledger.live (((B).grove.grain x.1).width + p.val.tag.width) (x.2 + p.val.tag.yaw) := by
  change Q.ledger.live ((B).plate x p.val).tag.width ((B).plate x p.val).tag.yaw ↔ _
  rw [Playbill.plate_width, Playbill.plate_yaw]
  rfl

lemma alive_of_shift (r : ℚ≥0) {x : (B).seeds.Obj} {p}
    (l : (B).roll.live ((D.berth.shift (r • Q.costs.scalar)).obj x) p) :
    (B).roll.live x p := by
  rw [alive, Q.live_iff] at l ⊢
  have e := l.2.add_silver (scalar_silver r)
  rw [← map_add,← Q.ledger.label_add,add_zero] at e
  change Q.Live (qr (Q.ledger.label _ (x.2 + -Q.bill _ + p.val.tag.yaw + Q.bill _))) at e
  rw [add_right_comm (x.2 + _), add_assoc x.2, neg_add_cancel, add_zero] at e
  exact ⟨l.1,e⟩

omit [Serre.Available] in
lemma alive_of_width (h : Q.Healthy) {u v z : Col → ℚ} {a : Q.Yaw}
    (s : F.supports u) (t : F.supports v) (le : u ≤ v)
    (p : Q.ledger.live (u + z) a) :
    Q.ledger.live (v + z) a := by
  have k : Q.Silver (qr (Q.ledger.label (v-u) 0)) := by
    rw [Q.label_zero, ← Q.hor_qr]
    exact h.hor_silver (fun i => Rat.cast_nonneg.mpr (sub_nonneg.mpr (le _)))
  rw [Q.live_iff] at p ⊢
  have e := p.2.add_silver k
  rw [← map_add,← Q.ledger.label_add,add_zero,show u + z + (v - u) = v + z by abel] at e
  refine ⟨fun c hc => ?_, e⟩
  have w := p.1 c hc
  rw [Pi.add_apply, s c hc] at w
  rwa [Pi.add_apply,t c hc]

lemma Served.alive_across (h : D.Served n) {x y : (B).grove.V}
    (f : (B).grove.edge x y) {v p} (l : (B).roll.live (x,v) p) :
    (B).roll.live (y,v) p := by
  rw [alive] at l ⊢
  have g := h.on_.stocked.grown
  exact alive_of_width h.on_.bond.healthy (g x).width.supports (g y).width.supports
    (le_of_tendsto_of_tendsto (g x).width.tendsto (g y).width.tendsto f.legal.width) l

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
